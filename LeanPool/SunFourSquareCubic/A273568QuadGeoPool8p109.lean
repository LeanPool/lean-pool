/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p109 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool109` for the quad geo pool8p109 case. -/
noncomputable abbrev gPool8p109_pool109Part0000 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0001 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0002 : BasePool := (.node gPool8p109_pool109Part0000
    gPool8p109_pool109Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0003 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0004 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0005 : BasePool := (.node gPool8p109_pool109Part0003
    gPool8p109_pool109Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0006 : BasePool := (.node gPool8p109_pool109Part0002
    gPool8p109_pool109Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0007 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0008 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0009 : BasePool := (.node gPool8p109_pool109Part0007
    gPool8p109_pool109Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0010 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0011 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0012 : BasePool := (.node gPool8p109_pool109Part0010
    gPool8p109_pool109Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0013 : BasePool := (.node gPool8p109_pool109Part0009
    gPool8p109_pool109Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0014 : BasePool := (.node gPool8p109_pool109Part0006
    gPool8p109_pool109Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0015 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0016 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0017 : BasePool := (.node gPool8p109_pool109Part0015
    gPool8p109_pool109Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0018 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0019 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0020 : BasePool := (.node gPool8p109_pool109Part0018
    gPool8p109_pool109Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0021 : BasePool := (.node gPool8p109_pool109Part0017
    gPool8p109_pool109Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0022 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0023 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0024 : BasePool := (.node gPool8p109_pool109Part0022
    gPool8p109_pool109Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0025 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0026 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0027 : BasePool := (.node gPool8p109_pool109Part0025
    gPool8p109_pool109Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0028 : BasePool := (.node gPool8p109_pool109Part0024
    gPool8p109_pool109Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0029 : BasePool := (.node gPool8p109_pool109Part0021
    gPool8p109_pool109Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0030 : BasePool := (.node gPool8p109_pool109Part0014
    gPool8p109_pool109Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0031 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0032 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0033 : BasePool := (.node gPool8p109_pool109Part0031
    gPool8p109_pool109Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0034 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0035 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0036 : BasePool := (.node gPool8p109_pool109Part0034
    gPool8p109_pool109Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0037 : BasePool := (.node gPool8p109_pool109Part0033
    gPool8p109_pool109Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0038 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0039 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0040 : BasePool := (.node gPool8p109_pool109Part0038
    gPool8p109_pool109Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0041 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0042 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0043 : BasePool := (.node gPool8p109_pool109Part0041
    gPool8p109_pool109Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0044 : BasePool := (.node gPool8p109_pool109Part0040
    gPool8p109_pool109Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0045 : BasePool := (.node gPool8p109_pool109Part0037
    gPool8p109_pool109Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0046 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0047 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0048 : BasePool := (.node gPool8p109_pool109Part0046
    gPool8p109_pool109Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0049 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0050 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0051 : BasePool := (.node gPool8p109_pool109Part0049
    gPool8p109_pool109Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0052 : BasePool := (.node gPool8p109_pool109Part0048
    gPool8p109_pool109Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0053 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0054 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0055 : BasePool := (.node gPool8p109_pool109Part0053
    gPool8p109_pool109Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0056 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0057 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0058 : BasePool := (.node gPool8p109_pool109Part0056
    gPool8p109_pool109Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0059 : BasePool := (.node gPool8p109_pool109Part0055
    gPool8p109_pool109Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0060 : BasePool := (.node gPool8p109_pool109Part0052
    gPool8p109_pool109Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0061 : BasePool := (.node gPool8p109_pool109Part0045
    gPool8p109_pool109Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0062 : BasePool := (.node gPool8p109_pool109Part0030
    gPool8p109_pool109Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0063 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0064 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0065 : BasePool := (.node gPool8p109_pool109Part0063
    gPool8p109_pool109Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0066 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0067 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0068 : BasePool := (.node gPool8p109_pool109Part0066
    gPool8p109_pool109Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0069 : BasePool := (.node gPool8p109_pool109Part0065
    gPool8p109_pool109Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0070 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0071 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0072 : BasePool := (.node gPool8p109_pool109Part0070
    gPool8p109_pool109Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0073 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0074 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0075 : BasePool := (.node gPool8p109_pool109Part0073
    gPool8p109_pool109Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0076 : BasePool := (.node gPool8p109_pool109Part0072
    gPool8p109_pool109Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0077 : BasePool := (.node gPool8p109_pool109Part0069
    gPool8p109_pool109Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0078 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0079 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0080 : BasePool := (.node gPool8p109_pool109Part0078
    gPool8p109_pool109Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0081 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0082 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0083 : BasePool := (.node gPool8p109_pool109Part0081
    gPool8p109_pool109Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0084 : BasePool := (.node gPool8p109_pool109Part0080
    gPool8p109_pool109Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0085 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0086 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0087 : BasePool := (.node gPool8p109_pool109Part0085
    gPool8p109_pool109Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0088 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0089 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0090 : BasePool := (.node gPool8p109_pool109Part0088
    gPool8p109_pool109Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0091 : BasePool := (.node gPool8p109_pool109Part0087
    gPool8p109_pool109Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0092 : BasePool := (.node gPool8p109_pool109Part0084
    gPool8p109_pool109Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0093 : BasePool := (.node gPool8p109_pool109Part0077
    gPool8p109_pool109Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0094 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0095 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0096 : BasePool := (.node gPool8p109_pool109Part0094
    gPool8p109_pool109Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0097 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0098 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0099 : BasePool := (.node gPool8p109_pool109Part0097
    gPool8p109_pool109Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0100 : BasePool := (.node gPool8p109_pool109Part0096
    gPool8p109_pool109Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0101 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0102 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0103 : BasePool := (.node gPool8p109_pool109Part0101
    gPool8p109_pool109Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0104 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0105 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0106 : BasePool := (.node gPool8p109_pool109Part0104
    gPool8p109_pool109Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0107 : BasePool := (.node gPool8p109_pool109Part0103
    gPool8p109_pool109Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0108 : BasePool := (.node gPool8p109_pool109Part0100
    gPool8p109_pool109Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0109 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0110 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0111 : BasePool := (.node gPool8p109_pool109Part0109
    gPool8p109_pool109Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0112 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0113 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0114 : BasePool := (.node gPool8p109_pool109Part0112
    gPool8p109_pool109Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0115 : BasePool := (.node gPool8p109_pool109Part0111
    gPool8p109_pool109Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0116 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0117 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0118 : BasePool := (.node gPool8p109_pool109Part0116
    gPool8p109_pool109Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0119 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0120 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0121 : BasePool := (.node gPool8p109_pool109Part0119
    gPool8p109_pool109Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0122 : BasePool := (.node gPool8p109_pool109Part0118
    gPool8p109_pool109Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0123 : BasePool := (.node gPool8p109_pool109Part0115
    gPool8p109_pool109Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0124 : BasePool := (.node gPool8p109_pool109Part0108
    gPool8p109_pool109Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0125 : BasePool := (.node gPool8p109_pool109Part0093
    gPool8p109_pool109Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0126 : BasePool := (.node gPool8p109_pool109Part0062
    gPool8p109_pool109Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0127 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0128 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0129 : BasePool := (.node gPool8p109_pool109Part0127
    gPool8p109_pool109Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0130 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0131 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0132 : BasePool := (.node gPool8p109_pool109Part0130
    gPool8p109_pool109Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0133 : BasePool := (.node gPool8p109_pool109Part0129
    gPool8p109_pool109Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0134 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0135 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0136 : BasePool := (.node gPool8p109_pool109Part0134
    gPool8p109_pool109Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0137 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0138 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0139 : BasePool := (.node gPool8p109_pool109Part0137
    gPool8p109_pool109Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0140 : BasePool := (.node gPool8p109_pool109Part0136
    gPool8p109_pool109Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0141 : BasePool := (.node gPool8p109_pool109Part0133
    gPool8p109_pool109Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0142 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0143 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0144 : BasePool := (.node gPool8p109_pool109Part0142
    gPool8p109_pool109Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0145 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0146 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0147 : BasePool := (.node gPool8p109_pool109Part0145
    gPool8p109_pool109Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0148 : BasePool := (.node gPool8p109_pool109Part0144
    gPool8p109_pool109Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0149 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0150 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0151 : BasePool := (.node gPool8p109_pool109Part0149
    gPool8p109_pool109Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0152 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0153 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0154 : BasePool := (.node gPool8p109_pool109Part0152
    gPool8p109_pool109Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0155 : BasePool := (.node gPool8p109_pool109Part0151
    gPool8p109_pool109Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0156 : BasePool := (.node gPool8p109_pool109Part0148
    gPool8p109_pool109Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0157 : BasePool := (.node gPool8p109_pool109Part0141
    gPool8p109_pool109Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0158 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0159 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0160 : BasePool := (.node gPool8p109_pool109Part0158
    gPool8p109_pool109Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0161 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0162 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0163 : BasePool := (.node gPool8p109_pool109Part0161
    gPool8p109_pool109Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0164 : BasePool := (.node gPool8p109_pool109Part0160
    gPool8p109_pool109Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0165 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0166 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0167 : BasePool := (.node gPool8p109_pool109Part0165
    gPool8p109_pool109Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0168 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0169 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0170 : BasePool := (.node gPool8p109_pool109Part0168
    gPool8p109_pool109Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0171 : BasePool := (.node gPool8p109_pool109Part0167
    gPool8p109_pool109Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0172 : BasePool := (.node gPool8p109_pool109Part0164
    gPool8p109_pool109Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0173 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0174 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0175 : BasePool := (.node gPool8p109_pool109Part0173
    gPool8p109_pool109Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0176 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0177 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0178 : BasePool := (.node gPool8p109_pool109Part0176
    gPool8p109_pool109Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0179 : BasePool := (.node gPool8p109_pool109Part0175
    gPool8p109_pool109Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0180 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0181 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0182 : BasePool := (.node gPool8p109_pool109Part0180
    gPool8p109_pool109Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0183 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0184 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0185 : BasePool := (.node gPool8p109_pool109Part0183
    gPool8p109_pool109Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0186 : BasePool := (.node gPool8p109_pool109Part0182
    gPool8p109_pool109Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0187 : BasePool := (.node gPool8p109_pool109Part0179
    gPool8p109_pool109Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0188 : BasePool := (.node gPool8p109_pool109Part0172
    gPool8p109_pool109Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0189 : BasePool := (.node gPool8p109_pool109Part0157
    gPool8p109_pool109Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0190 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0191 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0192 : BasePool := (.node gPool8p109_pool109Part0190
    gPool8p109_pool109Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0193 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0194 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0195 : BasePool := (.node gPool8p109_pool109Part0193
    gPool8p109_pool109Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0196 : BasePool := (.node gPool8p109_pool109Part0192
    gPool8p109_pool109Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0197 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0198 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0199 : BasePool := (.node gPool8p109_pool109Part0197
    gPool8p109_pool109Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0200 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0201 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0202 : BasePool := (.node gPool8p109_pool109Part0200
    gPool8p109_pool109Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0203 : BasePool := (.node gPool8p109_pool109Part0199
    gPool8p109_pool109Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0204 : BasePool := (.node gPool8p109_pool109Part0196
    gPool8p109_pool109Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0205 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0206 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0207 : BasePool := (.node gPool8p109_pool109Part0205
    gPool8p109_pool109Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0208 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0209 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0210 : BasePool := (.node gPool8p109_pool109Part0208
    gPool8p109_pool109Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0211 : BasePool := (.node gPool8p109_pool109Part0207
    gPool8p109_pool109Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0212 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0213 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0214 : BasePool := (.node gPool8p109_pool109Part0212
    gPool8p109_pool109Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0215 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0216 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0217 : BasePool := (.node gPool8p109_pool109Part0215
    gPool8p109_pool109Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0218 : BasePool := (.node gPool8p109_pool109Part0214
    gPool8p109_pool109Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0219 : BasePool := (.node gPool8p109_pool109Part0211
    gPool8p109_pool109Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0220 : BasePool := (.node gPool8p109_pool109Part0204
    gPool8p109_pool109Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0221 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0222 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0223 : BasePool := (.node gPool8p109_pool109Part0221
    gPool8p109_pool109Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0224 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0225 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0226 : BasePool := (.node gPool8p109_pool109Part0224
    gPool8p109_pool109Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0227 : BasePool := (.node gPool8p109_pool109Part0223
    gPool8p109_pool109Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0228 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0229 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0230 : BasePool := (.node gPool8p109_pool109Part0228
    gPool8p109_pool109Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0231 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0232 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0233 : BasePool := (.node gPool8p109_pool109Part0231
    gPool8p109_pool109Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0234 : BasePool := (.node gPool8p109_pool109Part0230
    gPool8p109_pool109Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0235 : BasePool := (.node gPool8p109_pool109Part0227
    gPool8p109_pool109Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0236 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0237 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0238 : BasePool := (.node gPool8p109_pool109Part0236
    gPool8p109_pool109Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0239 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0240 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0241 : BasePool := (.node gPool8p109_pool109Part0239
    gPool8p109_pool109Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0242 : BasePool := (.node gPool8p109_pool109Part0238
    gPool8p109_pool109Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0243 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0244 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0245 : BasePool := (.node gPool8p109_pool109Part0243
    gPool8p109_pool109Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0246 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0247 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0248 : BasePool := (.node gPool8p109_pool109Part0246
    gPool8p109_pool109Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0249 : BasePool := (.node gPool8p109_pool109Part0245
    gPool8p109_pool109Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0250 : BasePool := (.node gPool8p109_pool109Part0242
    gPool8p109_pool109Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0251 : BasePool := (.node gPool8p109_pool109Part0235
    gPool8p109_pool109Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0252 : BasePool := (.node gPool8p109_pool109Part0220
    gPool8p109_pool109Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0253 : BasePool := (.node gPool8p109_pool109Part0189
    gPool8p109_pool109Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0254 : BasePool := (.node gPool8p109_pool109Part0126
    gPool8p109_pool109Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0255 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0256 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0257 : BasePool := (.node gPool8p109_pool109Part0255
    gPool8p109_pool109Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0258 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0259 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0260 : BasePool := (.node gPool8p109_pool109Part0258
    gPool8p109_pool109Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0261 : BasePool := (.node gPool8p109_pool109Part0257
    gPool8p109_pool109Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0262 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0263 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0264 : BasePool := (.node gPool8p109_pool109Part0262
    gPool8p109_pool109Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0265 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0266 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0267 : BasePool := (.node gPool8p109_pool109Part0265
    gPool8p109_pool109Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0268 : BasePool := (.node gPool8p109_pool109Part0264
    gPool8p109_pool109Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0269 : BasePool := (.node gPool8p109_pool109Part0261
    gPool8p109_pool109Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0270 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0271 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0272 : BasePool := (.node gPool8p109_pool109Part0270
    gPool8p109_pool109Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0273 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0274 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0275 : BasePool := (.node gPool8p109_pool109Part0273
    gPool8p109_pool109Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0276 : BasePool := (.node gPool8p109_pool109Part0272
    gPool8p109_pool109Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0277 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0278 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0279 : BasePool := (.node gPool8p109_pool109Part0277
    gPool8p109_pool109Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0280 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0281 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0282 : BasePool := (.node gPool8p109_pool109Part0280
    gPool8p109_pool109Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0283 : BasePool := (.node gPool8p109_pool109Part0279
    gPool8p109_pool109Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0284 : BasePool := (.node gPool8p109_pool109Part0276
    gPool8p109_pool109Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0285 : BasePool := (.node gPool8p109_pool109Part0269
    gPool8p109_pool109Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0286 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0287 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0288 : BasePool := (.node gPool8p109_pool109Part0286
    gPool8p109_pool109Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0289 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0290 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0291 : BasePool := (.node gPool8p109_pool109Part0289
    gPool8p109_pool109Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0292 : BasePool := (.node gPool8p109_pool109Part0288
    gPool8p109_pool109Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0293 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0294 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0295 : BasePool := (.node gPool8p109_pool109Part0293
    gPool8p109_pool109Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0296 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0297 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0298 : BasePool := (.node gPool8p109_pool109Part0296
    gPool8p109_pool109Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0299 : BasePool := (.node gPool8p109_pool109Part0295
    gPool8p109_pool109Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0300 : BasePool := (.node gPool8p109_pool109Part0292
    gPool8p109_pool109Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0301 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0302 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0303 : BasePool := (.node gPool8p109_pool109Part0301
    gPool8p109_pool109Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0304 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670),
    (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0305 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670),
    (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0306 : BasePool := (.node gPool8p109_pool109Part0304
    gPool8p109_pool109Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0307 : BasePool := (.node gPool8p109_pool109Part0303
    gPool8p109_pool109Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0308 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0309 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0310 : BasePool := (.node gPool8p109_pool109Part0308
    gPool8p109_pool109Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0311 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0312 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0313 : BasePool := (.node gPool8p109_pool109Part0311
    gPool8p109_pool109Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0314 : BasePool := (.node gPool8p109_pool109Part0310
    gPool8p109_pool109Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0315 : BasePool := (.node gPool8p109_pool109Part0307
    gPool8p109_pool109Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0316 : BasePool := (.node gPool8p109_pool109Part0300
    gPool8p109_pool109Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0317 : BasePool := (.node gPool8p109_pool109Part0285
    gPool8p109_pool109Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0318 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0319 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0320 : BasePool := (.node gPool8p109_pool109Part0318
    gPool8p109_pool109Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0321 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0322 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0323 : BasePool := (.node gPool8p109_pool109Part0321
    gPool8p109_pool109Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0324 : BasePool := (.node gPool8p109_pool109Part0320
    gPool8p109_pool109Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0325 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0326 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0327 : BasePool := (.node gPool8p109_pool109Part0325
    gPool8p109_pool109Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0328 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0329 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0330 : BasePool := (.node gPool8p109_pool109Part0328
    gPool8p109_pool109Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0331 : BasePool := (.node gPool8p109_pool109Part0327
    gPool8p109_pool109Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0332 : BasePool := (.node gPool8p109_pool109Part0324
    gPool8p109_pool109Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0333 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0334 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0335 : BasePool := (.node gPool8p109_pool109Part0333
    gPool8p109_pool109Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0336 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0337 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0338 : BasePool := (.node gPool8p109_pool109Part0336
    gPool8p109_pool109Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0339 : BasePool := (.node gPool8p109_pool109Part0335
    gPool8p109_pool109Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0340 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0341 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0342 : BasePool := (.node gPool8p109_pool109Part0340
    gPool8p109_pool109Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0343 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0344 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0345 : BasePool := (.node gPool8p109_pool109Part0343
    gPool8p109_pool109Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0346 : BasePool := (.node gPool8p109_pool109Part0342
    gPool8p109_pool109Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0347 : BasePool := (.node gPool8p109_pool109Part0339
    gPool8p109_pool109Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0348 : BasePool := (.node gPool8p109_pool109Part0332
    gPool8p109_pool109Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0349 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0350 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0351 : BasePool := (.node gPool8p109_pool109Part0349
    gPool8p109_pool109Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0352 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0353 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0354 : BasePool := (.node gPool8p109_pool109Part0352
    gPool8p109_pool109Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0355 : BasePool := (.node gPool8p109_pool109Part0351
    gPool8p109_pool109Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0356 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0357 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0358 : BasePool := (.node gPool8p109_pool109Part0356
    gPool8p109_pool109Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0359 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0360 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0361 : BasePool := (.node gPool8p109_pool109Part0359
    gPool8p109_pool109Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0362 : BasePool := (.node gPool8p109_pool109Part0358
    gPool8p109_pool109Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0363 : BasePool := (.node gPool8p109_pool109Part0355
    gPool8p109_pool109Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0364 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0365 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0366 : BasePool := (.node gPool8p109_pool109Part0364
    gPool8p109_pool109Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0367 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0368 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0369 : BasePool := (.node gPool8p109_pool109Part0367
    gPool8p109_pool109Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0370 : BasePool := (.node gPool8p109_pool109Part0366
    gPool8p109_pool109Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0371 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0372 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0373 : BasePool := (.node gPool8p109_pool109Part0371
    gPool8p109_pool109Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0374 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0375 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0376 : BasePool := (.node gPool8p109_pool109Part0374
    gPool8p109_pool109Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0377 : BasePool := (.node gPool8p109_pool109Part0373
    gPool8p109_pool109Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0378 : BasePool := (.node gPool8p109_pool109Part0370
    gPool8p109_pool109Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0379 : BasePool := (.node gPool8p109_pool109Part0363
    gPool8p109_pool109Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0380 : BasePool := (.node gPool8p109_pool109Part0348
    gPool8p109_pool109Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0381 : BasePool := (.node gPool8p109_pool109Part0317
    gPool8p109_pool109Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0382 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0383 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0384 : BasePool := (.node gPool8p109_pool109Part0382
    gPool8p109_pool109Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0385 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0386 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0387 : BasePool := (.node gPool8p109_pool109Part0385
    gPool8p109_pool109Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0388 : BasePool := (.node gPool8p109_pool109Part0384
    gPool8p109_pool109Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0389 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0390 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0391 : BasePool := (.node gPool8p109_pool109Part0389
    gPool8p109_pool109Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0392 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0393 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0394 : BasePool := (.node gPool8p109_pool109Part0392
    gPool8p109_pool109Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0395 : BasePool := (.node gPool8p109_pool109Part0391
    gPool8p109_pool109Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0396 : BasePool := (.node gPool8p109_pool109Part0388
    gPool8p109_pool109Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0397 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0398 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0399 : BasePool := (.node gPool8p109_pool109Part0397
    gPool8p109_pool109Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0400 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0401 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0402 : BasePool := (.node gPool8p109_pool109Part0400
    gPool8p109_pool109Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0403 : BasePool := (.node gPool8p109_pool109Part0399
    gPool8p109_pool109Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0404 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0405 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0406 : BasePool := (.node gPool8p109_pool109Part0404
    gPool8p109_pool109Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0407 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0408 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0409 : BasePool := (.node gPool8p109_pool109Part0407
    gPool8p109_pool109Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0410 : BasePool := (.node gPool8p109_pool109Part0406
    gPool8p109_pool109Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0411 : BasePool := (.node gPool8p109_pool109Part0403
    gPool8p109_pool109Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0412 : BasePool := (.node gPool8p109_pool109Part0396
    gPool8p109_pool109Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0413 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0414 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0415 : BasePool := (.node gPool8p109_pool109Part0413
    gPool8p109_pool109Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0416 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0417 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0418 : BasePool := (.node gPool8p109_pool109Part0416
    gPool8p109_pool109Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0419 : BasePool := (.node gPool8p109_pool109Part0415
    gPool8p109_pool109Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0420 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0421 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0422 : BasePool := (.node gPool8p109_pool109Part0420
    gPool8p109_pool109Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0423 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0424 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0425 : BasePool := (.node gPool8p109_pool109Part0423
    gPool8p109_pool109Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0426 : BasePool := (.node gPool8p109_pool109Part0422
    gPool8p109_pool109Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0427 : BasePool := (.node gPool8p109_pool109Part0419
    gPool8p109_pool109Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0428 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0429 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0430 : BasePool := (.node gPool8p109_pool109Part0428
    gPool8p109_pool109Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0431 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0432 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0433 : BasePool := (.node gPool8p109_pool109Part0431
    gPool8p109_pool109Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0434 : BasePool := (.node gPool8p109_pool109Part0430
    gPool8p109_pool109Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0435 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0436 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0437 : BasePool := (.node gPool8p109_pool109Part0435
    gPool8p109_pool109Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0438 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0439 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0440 : BasePool := (.node gPool8p109_pool109Part0438
    gPool8p109_pool109Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0441 : BasePool := (.node gPool8p109_pool109Part0437
    gPool8p109_pool109Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0442 : BasePool := (.node gPool8p109_pool109Part0434
    gPool8p109_pool109Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0443 : BasePool := (.node gPool8p109_pool109Part0427
    gPool8p109_pool109Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0444 : BasePool := (.node gPool8p109_pool109Part0412
    gPool8p109_pool109Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0445 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0446 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0447 : BasePool := (.node gPool8p109_pool109Part0445
    gPool8p109_pool109Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0448 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0449 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0450 : BasePool := (.node gPool8p109_pool109Part0448
    gPool8p109_pool109Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0451 : BasePool := (.node gPool8p109_pool109Part0447
    gPool8p109_pool109Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0452 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0453 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0454 : BasePool := (.node gPool8p109_pool109Part0452
    gPool8p109_pool109Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0455 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0456 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0457 : BasePool := (.node gPool8p109_pool109Part0455
    gPool8p109_pool109Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0458 : BasePool := (.node gPool8p109_pool109Part0454
    gPool8p109_pool109Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0459 : BasePool := (.node gPool8p109_pool109Part0451
    gPool8p109_pool109Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0460 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0461 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0462 : BasePool := (.node gPool8p109_pool109Part0460
    gPool8p109_pool109Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0463 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0464 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0465 : BasePool := (.node gPool8p109_pool109Part0463
    gPool8p109_pool109Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0466 : BasePool := (.node gPool8p109_pool109Part0462
    gPool8p109_pool109Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0467 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0468 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0469 : BasePool := (.node gPool8p109_pool109Part0467
    gPool8p109_pool109Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0470 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0471 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0472 : BasePool := (.node gPool8p109_pool109Part0470
    gPool8p109_pool109Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0473 : BasePool := (.node gPool8p109_pool109Part0469
    gPool8p109_pool109Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0474 : BasePool := (.node gPool8p109_pool109Part0466
    gPool8p109_pool109Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0475 : BasePool := (.node gPool8p109_pool109Part0459
    gPool8p109_pool109Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0476 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0477 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0478 : BasePool := (.node gPool8p109_pool109Part0476
    gPool8p109_pool109Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0479 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0480 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0481 : BasePool := (.node gPool8p109_pool109Part0479
    gPool8p109_pool109Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0482 : BasePool := (.node gPool8p109_pool109Part0478
    gPool8p109_pool109Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0483 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0484 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0485 : BasePool := (.node gPool8p109_pool109Part0483
    gPool8p109_pool109Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0486 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0487 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0488 : BasePool := (.node gPool8p109_pool109Part0486
    gPool8p109_pool109Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0489 : BasePool := (.node gPool8p109_pool109Part0485
    gPool8p109_pool109Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0490 : BasePool := (.node gPool8p109_pool109Part0482
    gPool8p109_pool109Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0491 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0492 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0493 : BasePool := (.node gPool8p109_pool109Part0491
    gPool8p109_pool109Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0494 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0495 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0496 : BasePool := (.node gPool8p109_pool109Part0494
    gPool8p109_pool109Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0497 : BasePool := (.node gPool8p109_pool109Part0493
    gPool8p109_pool109Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0498 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0499 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0500 : BasePool := (.node gPool8p109_pool109Part0498
    gPool8p109_pool109Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0501 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0502 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0503 : BasePool := (.node gPool8p109_pool109Part0501
    gPool8p109_pool109Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0504 : BasePool := (.node gPool8p109_pool109Part0500
    gPool8p109_pool109Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0505 : BasePool := (.node gPool8p109_pool109Part0497
    gPool8p109_pool109Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0506 : BasePool := (.node gPool8p109_pool109Part0490
    gPool8p109_pool109Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0507 : BasePool := (.node gPool8p109_pool109Part0475
    gPool8p109_pool109Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0508 : BasePool := (.node gPool8p109_pool109Part0444
    gPool8p109_pool109Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0509 : BasePool := (.node gPool8p109_pool109Part0381
    gPool8p109_pool109Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p109_pool109Part0510 : BasePool := (.node gPool8p109_pool109Part0254
    gPool8p109_pool109Part0509)

/-- Generated certificate root. -/
noncomputable def pool109 : BasePool := gPool8p109_pool109Part0510

theorem pool109_ok : poolValid 23 29 dirs23 dirs29 pool109 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
