/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p59 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool59` for the quad geo pool1p59 case. -/
noncomputable abbrev gPool1p59_pool59Part0000 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0001 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0002 : BasePool := (.node gPool1p59_pool59Part0000
    gPool1p59_pool59Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0003 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0004 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0005 : BasePool := (.node gPool1p59_pool59Part0003
    gPool1p59_pool59Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0006 : BasePool := (.node gPool1p59_pool59Part0002
    gPool1p59_pool59Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0007 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0008 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0009 : BasePool := (.node gPool1p59_pool59Part0007
    gPool1p59_pool59Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0010 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0011 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0012 : BasePool := (.node gPool1p59_pool59Part0010
    gPool1p59_pool59Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0013 : BasePool := (.node gPool1p59_pool59Part0009
    gPool1p59_pool59Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0014 : BasePool := (.node gPool1p59_pool59Part0006
    gPool1p59_pool59Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0015 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0016 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0017 : BasePool := (.node gPool1p59_pool59Part0015
    gPool1p59_pool59Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0018 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0019 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0020 : BasePool := (.node gPool1p59_pool59Part0018
    gPool1p59_pool59Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0021 : BasePool := (.node gPool1p59_pool59Part0017
    gPool1p59_pool59Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0022 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0023 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0024 : BasePool := (.node gPool1p59_pool59Part0022
    gPool1p59_pool59Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0025 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0026 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0027 : BasePool := (.node gPool1p59_pool59Part0025
    gPool1p59_pool59Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0028 : BasePool := (.node gPool1p59_pool59Part0024
    gPool1p59_pool59Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0029 : BasePool := (.node gPool1p59_pool59Part0021
    gPool1p59_pool59Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0030 : BasePool := (.node gPool1p59_pool59Part0014
    gPool1p59_pool59Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0031 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0032 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0033 : BasePool := (.node gPool1p59_pool59Part0031
    gPool1p59_pool59Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0034 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0035 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0036 : BasePool := (.node gPool1p59_pool59Part0034
    gPool1p59_pool59Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0037 : BasePool := (.node gPool1p59_pool59Part0033
    gPool1p59_pool59Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0038 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0039 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0040 : BasePool := (.node gPool1p59_pool59Part0038
    gPool1p59_pool59Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0041 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0042 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0043 : BasePool := (.node gPool1p59_pool59Part0041
    gPool1p59_pool59Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0044 : BasePool := (.node gPool1p59_pool59Part0040
    gPool1p59_pool59Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0045 : BasePool := (.node gPool1p59_pool59Part0037
    gPool1p59_pool59Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0046 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0047 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0048 : BasePool := (.node gPool1p59_pool59Part0046
    gPool1p59_pool59Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0049 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0050 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0051 : BasePool := (.node gPool1p59_pool59Part0049
    gPool1p59_pool59Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0052 : BasePool := (.node gPool1p59_pool59Part0048
    gPool1p59_pool59Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0053 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0054 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0055 : BasePool := (.node gPool1p59_pool59Part0053
    gPool1p59_pool59Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0056 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0057 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0058 : BasePool := (.node gPool1p59_pool59Part0056
    gPool1p59_pool59Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0059 : BasePool := (.node gPool1p59_pool59Part0055
    gPool1p59_pool59Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0060 : BasePool := (.node gPool1p59_pool59Part0052
    gPool1p59_pool59Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0061 : BasePool := (.node gPool1p59_pool59Part0045
    gPool1p59_pool59Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0062 : BasePool := (.node gPool1p59_pool59Part0030
    gPool1p59_pool59Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0063 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0064 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0065 : BasePool := (.node gPool1p59_pool59Part0063
    gPool1p59_pool59Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0066 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0067 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0068 : BasePool := (.node gPool1p59_pool59Part0066
    gPool1p59_pool59Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0069 : BasePool := (.node gPool1p59_pool59Part0065
    gPool1p59_pool59Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0070 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0071 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0072 : BasePool := (.node gPool1p59_pool59Part0070
    gPool1p59_pool59Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0073 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0074 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0075 : BasePool := (.node gPool1p59_pool59Part0073
    gPool1p59_pool59Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0076 : BasePool := (.node gPool1p59_pool59Part0072
    gPool1p59_pool59Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0077 : BasePool := (.node gPool1p59_pool59Part0069
    gPool1p59_pool59Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0078 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0079 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0080 : BasePool := (.node gPool1p59_pool59Part0078
    gPool1p59_pool59Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0081 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0082 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0083 : BasePool := (.node gPool1p59_pool59Part0081
    gPool1p59_pool59Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0084 : BasePool := (.node gPool1p59_pool59Part0080
    gPool1p59_pool59Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0085 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0086 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0087 : BasePool := (.node gPool1p59_pool59Part0085
    gPool1p59_pool59Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0088 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0089 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0090 : BasePool := (.node gPool1p59_pool59Part0088
    gPool1p59_pool59Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0091 : BasePool := (.node gPool1p59_pool59Part0087
    gPool1p59_pool59Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0092 : BasePool := (.node gPool1p59_pool59Part0084
    gPool1p59_pool59Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0093 : BasePool := (.node gPool1p59_pool59Part0077
    gPool1p59_pool59Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0094 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0095 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0096 : BasePool := (.node gPool1p59_pool59Part0094
    gPool1p59_pool59Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0097 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0098 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0099 : BasePool := (.node gPool1p59_pool59Part0097
    gPool1p59_pool59Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0100 : BasePool := (.node gPool1p59_pool59Part0096
    gPool1p59_pool59Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0101 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0102 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0103 : BasePool := (.node gPool1p59_pool59Part0101
    gPool1p59_pool59Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0104 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0105 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0106 : BasePool := (.node gPool1p59_pool59Part0104
    gPool1p59_pool59Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0107 : BasePool := (.node gPool1p59_pool59Part0103
    gPool1p59_pool59Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0108 : BasePool := (.node gPool1p59_pool59Part0100
    gPool1p59_pool59Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0109 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0110 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0111 : BasePool := (.node gPool1p59_pool59Part0109
    gPool1p59_pool59Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0112 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0113 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0114 : BasePool := (.node gPool1p59_pool59Part0112
    gPool1p59_pool59Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0115 : BasePool := (.node gPool1p59_pool59Part0111
    gPool1p59_pool59Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0116 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0117 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0118 : BasePool := (.node gPool1p59_pool59Part0116
    gPool1p59_pool59Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0119 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0120 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0121 : BasePool := (.node gPool1p59_pool59Part0119
    gPool1p59_pool59Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0122 : BasePool := (.node gPool1p59_pool59Part0118
    gPool1p59_pool59Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0123 : BasePool := (.node gPool1p59_pool59Part0115
    gPool1p59_pool59Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0124 : BasePool := (.node gPool1p59_pool59Part0108
    gPool1p59_pool59Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0125 : BasePool := (.node gPool1p59_pool59Part0093
    gPool1p59_pool59Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0126 : BasePool := (.node gPool1p59_pool59Part0062
    gPool1p59_pool59Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0127 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0128 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0129 : BasePool := (.node gPool1p59_pool59Part0127
    gPool1p59_pool59Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0130 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0131 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0132 : BasePool := (.node gPool1p59_pool59Part0130
    gPool1p59_pool59Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0133 : BasePool := (.node gPool1p59_pool59Part0129
    gPool1p59_pool59Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0134 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0135 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0136 : BasePool := (.node gPool1p59_pool59Part0134
    gPool1p59_pool59Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0137 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0138 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0139 : BasePool := (.node gPool1p59_pool59Part0137
    gPool1p59_pool59Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0140 : BasePool := (.node gPool1p59_pool59Part0136
    gPool1p59_pool59Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0141 : BasePool := (.node gPool1p59_pool59Part0133
    gPool1p59_pool59Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0142 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0143 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0144 : BasePool := (.node gPool1p59_pool59Part0142
    gPool1p59_pool59Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0145 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0146 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0147 : BasePool := (.node gPool1p59_pool59Part0145
    gPool1p59_pool59Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0148 : BasePool := (.node gPool1p59_pool59Part0144
    gPool1p59_pool59Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0149 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0150 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0151 : BasePool := (.node gPool1p59_pool59Part0149
    gPool1p59_pool59Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0152 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0153 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0154 : BasePool := (.node gPool1p59_pool59Part0152
    gPool1p59_pool59Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0155 : BasePool := (.node gPool1p59_pool59Part0151
    gPool1p59_pool59Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0156 : BasePool := (.node gPool1p59_pool59Part0148
    gPool1p59_pool59Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0157 : BasePool := (.node gPool1p59_pool59Part0141
    gPool1p59_pool59Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0158 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0159 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0160 : BasePool := (.node gPool1p59_pool59Part0158
    gPool1p59_pool59Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0161 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0162 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0163 : BasePool := (.node gPool1p59_pool59Part0161
    gPool1p59_pool59Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0164 : BasePool := (.node gPool1p59_pool59Part0160
    gPool1p59_pool59Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0165 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0166 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0167 : BasePool := (.node gPool1p59_pool59Part0165
    gPool1p59_pool59Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0168 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0169 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0170 : BasePool := (.node gPool1p59_pool59Part0168
    gPool1p59_pool59Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0171 : BasePool := (.node gPool1p59_pool59Part0167
    gPool1p59_pool59Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0172 : BasePool := (.node gPool1p59_pool59Part0164
    gPool1p59_pool59Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0173 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0174 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0175 : BasePool := (.node gPool1p59_pool59Part0173
    gPool1p59_pool59Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0176 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0177 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0178 : BasePool := (.node gPool1p59_pool59Part0176
    gPool1p59_pool59Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0179 : BasePool := (.node gPool1p59_pool59Part0175
    gPool1p59_pool59Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0180 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0181 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0182 : BasePool := (.node gPool1p59_pool59Part0180
    gPool1p59_pool59Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0183 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0184 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0185 : BasePool := (.node gPool1p59_pool59Part0183
    gPool1p59_pool59Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0186 : BasePool := (.node gPool1p59_pool59Part0182
    gPool1p59_pool59Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0187 : BasePool := (.node gPool1p59_pool59Part0179
    gPool1p59_pool59Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0188 : BasePool := (.node gPool1p59_pool59Part0172
    gPool1p59_pool59Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0189 : BasePool := (.node gPool1p59_pool59Part0157
    gPool1p59_pool59Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0190 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0191 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0192 : BasePool := (.node gPool1p59_pool59Part0190
    gPool1p59_pool59Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0193 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0194 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0195 : BasePool := (.node gPool1p59_pool59Part0193
    gPool1p59_pool59Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0196 : BasePool := (.node gPool1p59_pool59Part0192
    gPool1p59_pool59Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0197 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0198 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0199 : BasePool := (.node gPool1p59_pool59Part0197
    gPool1p59_pool59Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0200 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0201 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0202 : BasePool := (.node gPool1p59_pool59Part0200
    gPool1p59_pool59Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0203 : BasePool := (.node gPool1p59_pool59Part0199
    gPool1p59_pool59Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0204 : BasePool := (.node gPool1p59_pool59Part0196
    gPool1p59_pool59Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0205 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0206 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0207 : BasePool := (.node gPool1p59_pool59Part0205
    gPool1p59_pool59Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0208 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0209 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0210 : BasePool := (.node gPool1p59_pool59Part0208
    gPool1p59_pool59Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0211 : BasePool := (.node gPool1p59_pool59Part0207
    gPool1p59_pool59Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0212 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0213 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0214 : BasePool := (.node gPool1p59_pool59Part0212
    gPool1p59_pool59Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0215 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0216 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0217 : BasePool := (.node gPool1p59_pool59Part0215
    gPool1p59_pool59Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0218 : BasePool := (.node gPool1p59_pool59Part0214
    gPool1p59_pool59Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0219 : BasePool := (.node gPool1p59_pool59Part0211
    gPool1p59_pool59Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0220 : BasePool := (.node gPool1p59_pool59Part0204
    gPool1p59_pool59Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0221 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0222 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0223 : BasePool := (.node gPool1p59_pool59Part0221
    gPool1p59_pool59Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0224 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0225 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0226 : BasePool := (.node gPool1p59_pool59Part0224
    gPool1p59_pool59Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0227 : BasePool := (.node gPool1p59_pool59Part0223
    gPool1p59_pool59Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0228 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0229 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0230 : BasePool := (.node gPool1p59_pool59Part0228
    gPool1p59_pool59Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0231 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0232 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0233 : BasePool := (.node gPool1p59_pool59Part0231
    gPool1p59_pool59Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0234 : BasePool := (.node gPool1p59_pool59Part0230
    gPool1p59_pool59Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0235 : BasePool := (.node gPool1p59_pool59Part0227
    gPool1p59_pool59Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0236 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0237 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0238 : BasePool := (.node gPool1p59_pool59Part0236
    gPool1p59_pool59Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0239 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0240 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0241 : BasePool := (.node gPool1p59_pool59Part0239
    gPool1p59_pool59Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0242 : BasePool := (.node gPool1p59_pool59Part0238
    gPool1p59_pool59Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0243 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0244 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0245 : BasePool := (.node gPool1p59_pool59Part0243
    gPool1p59_pool59Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0246 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0247 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0248 : BasePool := (.node gPool1p59_pool59Part0246
    gPool1p59_pool59Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0249 : BasePool := (.node gPool1p59_pool59Part0245
    gPool1p59_pool59Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0250 : BasePool := (.node gPool1p59_pool59Part0242
    gPool1p59_pool59Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0251 : BasePool := (.node gPool1p59_pool59Part0235
    gPool1p59_pool59Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0252 : BasePool := (.node gPool1p59_pool59Part0220
    gPool1p59_pool59Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0253 : BasePool := (.node gPool1p59_pool59Part0189
    gPool1p59_pool59Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0254 : BasePool := (.node gPool1p59_pool59Part0126
    gPool1p59_pool59Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0255 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0256 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0257 : BasePool := (.node gPool1p59_pool59Part0255
    gPool1p59_pool59Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0258 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0259 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0260 : BasePool := (.node gPool1p59_pool59Part0258
    gPool1p59_pool59Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0261 : BasePool := (.node gPool1p59_pool59Part0257
    gPool1p59_pool59Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0262 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0263 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0264 : BasePool := (.node gPool1p59_pool59Part0262
    gPool1p59_pool59Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0265 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0266 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0267 : BasePool := (.node gPool1p59_pool59Part0265
    gPool1p59_pool59Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0268 : BasePool := (.node gPool1p59_pool59Part0264
    gPool1p59_pool59Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0269 : BasePool := (.node gPool1p59_pool59Part0261
    gPool1p59_pool59Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0270 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0271 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0272 : BasePool := (.node gPool1p59_pool59Part0270
    gPool1p59_pool59Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0273 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0274 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0275 : BasePool := (.node gPool1p59_pool59Part0273
    gPool1p59_pool59Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0276 : BasePool := (.node gPool1p59_pool59Part0272
    gPool1p59_pool59Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0277 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0278 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0279 : BasePool := (.node gPool1p59_pool59Part0277
    gPool1p59_pool59Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0280 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0281 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0282 : BasePool := (.node gPool1p59_pool59Part0280
    gPool1p59_pool59Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0283 : BasePool := (.node gPool1p59_pool59Part0279
    gPool1p59_pool59Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0284 : BasePool := (.node gPool1p59_pool59Part0276
    gPool1p59_pool59Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0285 : BasePool := (.node gPool1p59_pool59Part0269
    gPool1p59_pool59Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0286 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0287 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0288 : BasePool := (.node gPool1p59_pool59Part0286
    gPool1p59_pool59Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0289 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0290 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0291 : BasePool := (.node gPool1p59_pool59Part0289
    gPool1p59_pool59Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0292 : BasePool := (.node gPool1p59_pool59Part0288
    gPool1p59_pool59Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0293 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0294 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0295 : BasePool := (.node gPool1p59_pool59Part0293
    gPool1p59_pool59Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0296 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0297 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0298 : BasePool := (.node gPool1p59_pool59Part0296
    gPool1p59_pool59Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0299 : BasePool := (.node gPool1p59_pool59Part0295
    gPool1p59_pool59Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0300 : BasePool := (.node gPool1p59_pool59Part0292
    gPool1p59_pool59Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0301 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0302 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0303 : BasePool := (.node gPool1p59_pool59Part0301
    gPool1p59_pool59Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0304 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0305 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0306 : BasePool := (.node gPool1p59_pool59Part0304
    gPool1p59_pool59Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0307 : BasePool := (.node gPool1p59_pool59Part0303
    gPool1p59_pool59Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0308 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0309 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0310 : BasePool := (.node gPool1p59_pool59Part0308
    gPool1p59_pool59Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0311 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0312 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0313 : BasePool := (.node gPool1p59_pool59Part0311
    gPool1p59_pool59Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0314 : BasePool := (.node gPool1p59_pool59Part0310
    gPool1p59_pool59Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0315 : BasePool := (.node gPool1p59_pool59Part0307
    gPool1p59_pool59Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0316 : BasePool := (.node gPool1p59_pool59Part0300
    gPool1p59_pool59Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0317 : BasePool := (.node gPool1p59_pool59Part0285
    gPool1p59_pool59Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0318 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0319 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0320 : BasePool := (.node gPool1p59_pool59Part0318
    gPool1p59_pool59Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0321 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0322 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0323 : BasePool := (.node gPool1p59_pool59Part0321
    gPool1p59_pool59Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0324 : BasePool := (.node gPool1p59_pool59Part0320
    gPool1p59_pool59Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0325 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0326 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0327 : BasePool := (.node gPool1p59_pool59Part0325
    gPool1p59_pool59Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0328 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0329 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0330 : BasePool := (.node gPool1p59_pool59Part0328
    gPool1p59_pool59Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0331 : BasePool := (.node gPool1p59_pool59Part0327
    gPool1p59_pool59Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0332 : BasePool := (.node gPool1p59_pool59Part0324
    gPool1p59_pool59Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0333 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0334 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0335 : BasePool := (.node gPool1p59_pool59Part0333
    gPool1p59_pool59Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0336 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0337 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0338 : BasePool := (.node gPool1p59_pool59Part0336
    gPool1p59_pool59Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0339 : BasePool := (.node gPool1p59_pool59Part0335
    gPool1p59_pool59Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0340 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0341 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0342 : BasePool := (.node gPool1p59_pool59Part0340
    gPool1p59_pool59Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0343 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0344 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0345 : BasePool := (.node gPool1p59_pool59Part0343
    gPool1p59_pool59Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0346 : BasePool := (.node gPool1p59_pool59Part0342
    gPool1p59_pool59Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0347 : BasePool := (.node gPool1p59_pool59Part0339
    gPool1p59_pool59Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0348 : BasePool := (.node gPool1p59_pool59Part0332
    gPool1p59_pool59Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0349 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0350 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0351 : BasePool := (.node gPool1p59_pool59Part0349
    gPool1p59_pool59Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0352 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0353 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0354 : BasePool := (.node gPool1p59_pool59Part0352
    gPool1p59_pool59Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0355 : BasePool := (.node gPool1p59_pool59Part0351
    gPool1p59_pool59Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0356 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0357 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0358 : BasePool := (.node gPool1p59_pool59Part0356
    gPool1p59_pool59Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0359 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0360 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0361 : BasePool := (.node gPool1p59_pool59Part0359
    gPool1p59_pool59Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0362 : BasePool := (.node gPool1p59_pool59Part0358
    gPool1p59_pool59Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0363 : BasePool := (.node gPool1p59_pool59Part0355
    gPool1p59_pool59Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0364 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0365 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0366 : BasePool := (.node gPool1p59_pool59Part0364
    gPool1p59_pool59Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0367 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0368 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0369 : BasePool := (.node gPool1p59_pool59Part0367
    gPool1p59_pool59Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0370 : BasePool := (.node gPool1p59_pool59Part0366
    gPool1p59_pool59Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0371 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0372 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0373 : BasePool := (.node gPool1p59_pool59Part0371
    gPool1p59_pool59Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0374 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0375 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0376 : BasePool := (.node gPool1p59_pool59Part0374
    gPool1p59_pool59Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0377 : BasePool := (.node gPool1p59_pool59Part0373
    gPool1p59_pool59Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0378 : BasePool := (.node gPool1p59_pool59Part0370
    gPool1p59_pool59Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0379 : BasePool := (.node gPool1p59_pool59Part0363
    gPool1p59_pool59Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0380 : BasePool := (.node gPool1p59_pool59Part0348
    gPool1p59_pool59Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0381 : BasePool := (.node gPool1p59_pool59Part0317
    gPool1p59_pool59Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0382 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0383 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0384 : BasePool := (.node gPool1p59_pool59Part0382
    gPool1p59_pool59Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0385 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0386 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0387 : BasePool := (.node gPool1p59_pool59Part0385
    gPool1p59_pool59Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0388 : BasePool := (.node gPool1p59_pool59Part0384
    gPool1p59_pool59Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0389 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0390 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0391 : BasePool := (.node gPool1p59_pool59Part0389
    gPool1p59_pool59Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0392 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0393 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0394 : BasePool := (.node gPool1p59_pool59Part0392
    gPool1p59_pool59Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0395 : BasePool := (.node gPool1p59_pool59Part0391
    gPool1p59_pool59Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0396 : BasePool := (.node gPool1p59_pool59Part0388
    gPool1p59_pool59Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0397 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0398 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0399 : BasePool := (.node gPool1p59_pool59Part0397
    gPool1p59_pool59Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0400 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0401 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0402 : BasePool := (.node gPool1p59_pool59Part0400
    gPool1p59_pool59Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0403 : BasePool := (.node gPool1p59_pool59Part0399
    gPool1p59_pool59Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0404 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0405 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0406 : BasePool := (.node gPool1p59_pool59Part0404
    gPool1p59_pool59Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0407 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0408 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0409 : BasePool := (.node gPool1p59_pool59Part0407
    gPool1p59_pool59Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0410 : BasePool := (.node gPool1p59_pool59Part0406
    gPool1p59_pool59Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0411 : BasePool := (.node gPool1p59_pool59Part0403
    gPool1p59_pool59Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0412 : BasePool := (.node gPool1p59_pool59Part0396
    gPool1p59_pool59Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0413 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0414 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0415 : BasePool := (.node gPool1p59_pool59Part0413
    gPool1p59_pool59Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0416 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0417 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0418 : BasePool := (.node gPool1p59_pool59Part0416
    gPool1p59_pool59Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0419 : BasePool := (.node gPool1p59_pool59Part0415
    gPool1p59_pool59Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0420 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0421 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0422 : BasePool := (.node gPool1p59_pool59Part0420
    gPool1p59_pool59Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0423 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0424 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0425 : BasePool := (.node gPool1p59_pool59Part0423
    gPool1p59_pool59Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0426 : BasePool := (.node gPool1p59_pool59Part0422
    gPool1p59_pool59Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0427 : BasePool := (.node gPool1p59_pool59Part0419
    gPool1p59_pool59Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0428 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0429 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0430 : BasePool := (.node gPool1p59_pool59Part0428
    gPool1p59_pool59Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0431 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0432 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0433 : BasePool := (.node gPool1p59_pool59Part0431
    gPool1p59_pool59Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0434 : BasePool := (.node gPool1p59_pool59Part0430
    gPool1p59_pool59Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0435 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0436 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0437 : BasePool := (.node gPool1p59_pool59Part0435
    gPool1p59_pool59Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0438 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0439 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0440 : BasePool := (.node gPool1p59_pool59Part0438
    gPool1p59_pool59Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0441 : BasePool := (.node gPool1p59_pool59Part0437
    gPool1p59_pool59Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0442 : BasePool := (.node gPool1p59_pool59Part0434
    gPool1p59_pool59Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0443 : BasePool := (.node gPool1p59_pool59Part0427
    gPool1p59_pool59Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0444 : BasePool := (.node gPool1p59_pool59Part0412
    gPool1p59_pool59Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0445 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0446 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0447 : BasePool := (.node gPool1p59_pool59Part0445
    gPool1p59_pool59Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0448 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0449 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0450 : BasePool := (.node gPool1p59_pool59Part0448
    gPool1p59_pool59Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0451 : BasePool := (.node gPool1p59_pool59Part0447
    gPool1p59_pool59Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0452 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0453 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0454 : BasePool := (.node gPool1p59_pool59Part0452
    gPool1p59_pool59Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0455 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0456 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0457 : BasePool := (.node gPool1p59_pool59Part0455
    gPool1p59_pool59Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0458 : BasePool := (.node gPool1p59_pool59Part0454
    gPool1p59_pool59Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0459 : BasePool := (.node gPool1p59_pool59Part0451
    gPool1p59_pool59Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0460 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0461 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0462 : BasePool := (.node gPool1p59_pool59Part0460
    gPool1p59_pool59Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0463 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0464 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0465 : BasePool := (.node gPool1p59_pool59Part0463
    gPool1p59_pool59Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0466 : BasePool := (.node gPool1p59_pool59Part0462
    gPool1p59_pool59Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0467 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0468 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0469 : BasePool := (.node gPool1p59_pool59Part0467
    gPool1p59_pool59Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0470 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0471 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0472 : BasePool := (.node gPool1p59_pool59Part0470
    gPool1p59_pool59Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0473 : BasePool := (.node gPool1p59_pool59Part0469
    gPool1p59_pool59Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0474 : BasePool := (.node gPool1p59_pool59Part0466
    gPool1p59_pool59Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0475 : BasePool := (.node gPool1p59_pool59Part0459
    gPool1p59_pool59Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0476 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0477 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0478 : BasePool := (.node gPool1p59_pool59Part0476
    gPool1p59_pool59Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0479 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0480 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0481 : BasePool := (.node gPool1p59_pool59Part0479
    gPool1p59_pool59Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0482 : BasePool := (.node gPool1p59_pool59Part0478
    gPool1p59_pool59Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0483 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0484 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0485 : BasePool := (.node gPool1p59_pool59Part0483
    gPool1p59_pool59Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0486 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0487 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0488 : BasePool := (.node gPool1p59_pool59Part0486
    gPool1p59_pool59Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0489 : BasePool := (.node gPool1p59_pool59Part0485
    gPool1p59_pool59Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0490 : BasePool := (.node gPool1p59_pool59Part0482
    gPool1p59_pool59Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0491 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0492 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0493 : BasePool := (.node gPool1p59_pool59Part0491
    gPool1p59_pool59Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0494 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0495 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0496 : BasePool := (.node gPool1p59_pool59Part0494
    gPool1p59_pool59Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0497 : BasePool := (.node gPool1p59_pool59Part0493
    gPool1p59_pool59Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0498 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0499 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0500 : BasePool := (.node gPool1p59_pool59Part0498
    gPool1p59_pool59Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0501 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0502 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0503 : BasePool := (.node gPool1p59_pool59Part0501
    gPool1p59_pool59Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0504 : BasePool := (.node gPool1p59_pool59Part0500
    gPool1p59_pool59Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0505 : BasePool := (.node gPool1p59_pool59Part0497
    gPool1p59_pool59Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0506 : BasePool := (.node gPool1p59_pool59Part0490
    gPool1p59_pool59Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0507 : BasePool := (.node gPool1p59_pool59Part0475
    gPool1p59_pool59Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0508 : BasePool := (.node gPool1p59_pool59Part0444
    gPool1p59_pool59Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0509 : BasePool := (.node gPool1p59_pool59Part0381
    gPool1p59_pool59Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p59_pool59Part0510 : BasePool := (.node gPool1p59_pool59Part0254
    gPool1p59_pool59Part0509)

/-- Generated certificate root. -/
noncomputable def pool59 : BasePool := gPool1p59_pool59Part0510

theorem pool59_ok : poolValid 17 19 dirs17 dirs19 pool59 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
