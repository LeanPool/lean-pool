/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p61 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool61` for the quad geo pool1p61 case. -/
noncomputable abbrev gPool1p61_pool61Part0000 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0001 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0002 : BasePool := (.node gPool1p61_pool61Part0000
    gPool1p61_pool61Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0003 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0004 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0005 : BasePool := (.node gPool1p61_pool61Part0003
    gPool1p61_pool61Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0006 : BasePool := (.node gPool1p61_pool61Part0002
    gPool1p61_pool61Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0007 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0008 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0009 : BasePool := (.node gPool1p61_pool61Part0007
    gPool1p61_pool61Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0010 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0011 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0012 : BasePool := (.node gPool1p61_pool61Part0010
    gPool1p61_pool61Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0013 : BasePool := (.node gPool1p61_pool61Part0009
    gPool1p61_pool61Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0014 : BasePool := (.node gPool1p61_pool61Part0006
    gPool1p61_pool61Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0015 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0016 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0017 : BasePool := (.node gPool1p61_pool61Part0015
    gPool1p61_pool61Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0018 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0019 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0020 : BasePool := (.node gPool1p61_pool61Part0018
    gPool1p61_pool61Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0021 : BasePool := (.node gPool1p61_pool61Part0017
    gPool1p61_pool61Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0022 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0023 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0024 : BasePool := (.node gPool1p61_pool61Part0022
    gPool1p61_pool61Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0025 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0026 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0027 : BasePool := (.node gPool1p61_pool61Part0025
    gPool1p61_pool61Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0028 : BasePool := (.node gPool1p61_pool61Part0024
    gPool1p61_pool61Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0029 : BasePool := (.node gPool1p61_pool61Part0021
    gPool1p61_pool61Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0030 : BasePool := (.node gPool1p61_pool61Part0014
    gPool1p61_pool61Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0031 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0032 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0033 : BasePool := (.node gPool1p61_pool61Part0031
    gPool1p61_pool61Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0034 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0035 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0036 : BasePool := (.node gPool1p61_pool61Part0034
    gPool1p61_pool61Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0037 : BasePool := (.node gPool1p61_pool61Part0033
    gPool1p61_pool61Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0038 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0039 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0040 : BasePool := (.node gPool1p61_pool61Part0038
    gPool1p61_pool61Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0041 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0042 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0043 : BasePool := (.node gPool1p61_pool61Part0041
    gPool1p61_pool61Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0044 : BasePool := (.node gPool1p61_pool61Part0040
    gPool1p61_pool61Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0045 : BasePool := (.node gPool1p61_pool61Part0037
    gPool1p61_pool61Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0046 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0047 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0048 : BasePool := (.node gPool1p61_pool61Part0046
    gPool1p61_pool61Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0049 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0050 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0051 : BasePool := (.node gPool1p61_pool61Part0049
    gPool1p61_pool61Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0052 : BasePool := (.node gPool1p61_pool61Part0048
    gPool1p61_pool61Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0053 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0054 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0055 : BasePool := (.node gPool1p61_pool61Part0053
    gPool1p61_pool61Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0056 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0057 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0058 : BasePool := (.node gPool1p61_pool61Part0056
    gPool1p61_pool61Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0059 : BasePool := (.node gPool1p61_pool61Part0055
    gPool1p61_pool61Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0060 : BasePool := (.node gPool1p61_pool61Part0052
    gPool1p61_pool61Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0061 : BasePool := (.node gPool1p61_pool61Part0045
    gPool1p61_pool61Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0062 : BasePool := (.node gPool1p61_pool61Part0030
    gPool1p61_pool61Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0063 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0064 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0065 : BasePool := (.node gPool1p61_pool61Part0063
    gPool1p61_pool61Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0066 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0067 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0068 : BasePool := (.node gPool1p61_pool61Part0066
    gPool1p61_pool61Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0069 : BasePool := (.node gPool1p61_pool61Part0065
    gPool1p61_pool61Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0070 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0071 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0072 : BasePool := (.node gPool1p61_pool61Part0070
    gPool1p61_pool61Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0073 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0074 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0075 : BasePool := (.node gPool1p61_pool61Part0073
    gPool1p61_pool61Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0076 : BasePool := (.node gPool1p61_pool61Part0072
    gPool1p61_pool61Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0077 : BasePool := (.node gPool1p61_pool61Part0069
    gPool1p61_pool61Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0078 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0079 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0080 : BasePool := (.node gPool1p61_pool61Part0078
    gPool1p61_pool61Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0081 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0082 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0083 : BasePool := (.node gPool1p61_pool61Part0081
    gPool1p61_pool61Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0084 : BasePool := (.node gPool1p61_pool61Part0080
    gPool1p61_pool61Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0085 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0086 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0087 : BasePool := (.node gPool1p61_pool61Part0085
    gPool1p61_pool61Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0088 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0089 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0090 : BasePool := (.node gPool1p61_pool61Part0088
    gPool1p61_pool61Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0091 : BasePool := (.node gPool1p61_pool61Part0087
    gPool1p61_pool61Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0092 : BasePool := (.node gPool1p61_pool61Part0084
    gPool1p61_pool61Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0093 : BasePool := (.node gPool1p61_pool61Part0077
    gPool1p61_pool61Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0094 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0095 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0096 : BasePool := (.node gPool1p61_pool61Part0094
    gPool1p61_pool61Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0097 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0098 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0099 : BasePool := (.node gPool1p61_pool61Part0097
    gPool1p61_pool61Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0100 : BasePool := (.node gPool1p61_pool61Part0096
    gPool1p61_pool61Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0101 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0102 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0103 : BasePool := (.node gPool1p61_pool61Part0101
    gPool1p61_pool61Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0104 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0105 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0106 : BasePool := (.node gPool1p61_pool61Part0104
    gPool1p61_pool61Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0107 : BasePool := (.node gPool1p61_pool61Part0103
    gPool1p61_pool61Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0108 : BasePool := (.node gPool1p61_pool61Part0100
    gPool1p61_pool61Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0109 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0110 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0111 : BasePool := (.node gPool1p61_pool61Part0109
    gPool1p61_pool61Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0112 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0113 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0114 : BasePool := (.node gPool1p61_pool61Part0112
    gPool1p61_pool61Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0115 : BasePool := (.node gPool1p61_pool61Part0111
    gPool1p61_pool61Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0116 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0117 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0118 : BasePool := (.node gPool1p61_pool61Part0116
    gPool1p61_pool61Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0119 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0120 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0121 : BasePool := (.node gPool1p61_pool61Part0119
    gPool1p61_pool61Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0122 : BasePool := (.node gPool1p61_pool61Part0118
    gPool1p61_pool61Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0123 : BasePool := (.node gPool1p61_pool61Part0115
    gPool1p61_pool61Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0124 : BasePool := (.node gPool1p61_pool61Part0108
    gPool1p61_pool61Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0125 : BasePool := (.node gPool1p61_pool61Part0093
    gPool1p61_pool61Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0126 : BasePool := (.node gPool1p61_pool61Part0062
    gPool1p61_pool61Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0127 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0128 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0129 : BasePool := (.node gPool1p61_pool61Part0127
    gPool1p61_pool61Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0130 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0131 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0132 : BasePool := (.node gPool1p61_pool61Part0130
    gPool1p61_pool61Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0133 : BasePool := (.node gPool1p61_pool61Part0129
    gPool1p61_pool61Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0134 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0135 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0136 : BasePool := (.node gPool1p61_pool61Part0134
    gPool1p61_pool61Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0137 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0138 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0139 : BasePool := (.node gPool1p61_pool61Part0137
    gPool1p61_pool61Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0140 : BasePool := (.node gPool1p61_pool61Part0136
    gPool1p61_pool61Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0141 : BasePool := (.node gPool1p61_pool61Part0133
    gPool1p61_pool61Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0142 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0143 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0144 : BasePool := (.node gPool1p61_pool61Part0142
    gPool1p61_pool61Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0145 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0146 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0147 : BasePool := (.node gPool1p61_pool61Part0145
    gPool1p61_pool61Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0148 : BasePool := (.node gPool1p61_pool61Part0144
    gPool1p61_pool61Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0149 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0150 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0151 : BasePool := (.node gPool1p61_pool61Part0149
    gPool1p61_pool61Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0152 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0153 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0154 : BasePool := (.node gPool1p61_pool61Part0152
    gPool1p61_pool61Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0155 : BasePool := (.node gPool1p61_pool61Part0151
    gPool1p61_pool61Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0156 : BasePool := (.node gPool1p61_pool61Part0148
    gPool1p61_pool61Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0157 : BasePool := (.node gPool1p61_pool61Part0141
    gPool1p61_pool61Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0158 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0159 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0160 : BasePool := (.node gPool1p61_pool61Part0158
    gPool1p61_pool61Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0161 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0162 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0163 : BasePool := (.node gPool1p61_pool61Part0161
    gPool1p61_pool61Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0164 : BasePool := (.node gPool1p61_pool61Part0160
    gPool1p61_pool61Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0165 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0166 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0167 : BasePool := (.node gPool1p61_pool61Part0165
    gPool1p61_pool61Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0168 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0169 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0170 : BasePool := (.node gPool1p61_pool61Part0168
    gPool1p61_pool61Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0171 : BasePool := (.node gPool1p61_pool61Part0167
    gPool1p61_pool61Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0172 : BasePool := (.node gPool1p61_pool61Part0164
    gPool1p61_pool61Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0173 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0174 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0175 : BasePool := (.node gPool1p61_pool61Part0173
    gPool1p61_pool61Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0176 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0177 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0178 : BasePool := (.node gPool1p61_pool61Part0176
    gPool1p61_pool61Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0179 : BasePool := (.node gPool1p61_pool61Part0175
    gPool1p61_pool61Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0180 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0181 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0182 : BasePool := (.node gPool1p61_pool61Part0180
    gPool1p61_pool61Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0183 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0184 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0185 : BasePool := (.node gPool1p61_pool61Part0183
    gPool1p61_pool61Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0186 : BasePool := (.node gPool1p61_pool61Part0182
    gPool1p61_pool61Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0187 : BasePool := (.node gPool1p61_pool61Part0179
    gPool1p61_pool61Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0188 : BasePool := (.node gPool1p61_pool61Part0172
    gPool1p61_pool61Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0189 : BasePool := (.node gPool1p61_pool61Part0157
    gPool1p61_pool61Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0190 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0191 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0192 : BasePool := (.node gPool1p61_pool61Part0190
    gPool1p61_pool61Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0193 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0194 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0195 : BasePool := (.node gPool1p61_pool61Part0193
    gPool1p61_pool61Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0196 : BasePool := (.node gPool1p61_pool61Part0192
    gPool1p61_pool61Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0197 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0198 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0199 : BasePool := (.node gPool1p61_pool61Part0197
    gPool1p61_pool61Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0200 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0201 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0202 : BasePool := (.node gPool1p61_pool61Part0200
    gPool1p61_pool61Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0203 : BasePool := (.node gPool1p61_pool61Part0199
    gPool1p61_pool61Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0204 : BasePool := (.node gPool1p61_pool61Part0196
    gPool1p61_pool61Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0205 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0206 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0207 : BasePool := (.node gPool1p61_pool61Part0205
    gPool1p61_pool61Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0208 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0209 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0210 : BasePool := (.node gPool1p61_pool61Part0208
    gPool1p61_pool61Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0211 : BasePool := (.node gPool1p61_pool61Part0207
    gPool1p61_pool61Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0212 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0213 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0214 : BasePool := (.node gPool1p61_pool61Part0212
    gPool1p61_pool61Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0215 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0216 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0217 : BasePool := (.node gPool1p61_pool61Part0215
    gPool1p61_pool61Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0218 : BasePool := (.node gPool1p61_pool61Part0214
    gPool1p61_pool61Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0219 : BasePool := (.node gPool1p61_pool61Part0211
    gPool1p61_pool61Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0220 : BasePool := (.node gPool1p61_pool61Part0204
    gPool1p61_pool61Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0221 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0222 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0223 : BasePool := (.node gPool1p61_pool61Part0221
    gPool1p61_pool61Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0224 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0225 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0226 : BasePool := (.node gPool1p61_pool61Part0224
    gPool1p61_pool61Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0227 : BasePool := (.node gPool1p61_pool61Part0223
    gPool1p61_pool61Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0228 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0229 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0230 : BasePool := (.node gPool1p61_pool61Part0228
    gPool1p61_pool61Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0231 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0232 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0233 : BasePool := (.node gPool1p61_pool61Part0231
    gPool1p61_pool61Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0234 : BasePool := (.node gPool1p61_pool61Part0230
    gPool1p61_pool61Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0235 : BasePool := (.node gPool1p61_pool61Part0227
    gPool1p61_pool61Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0236 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0237 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0238 : BasePool := (.node gPool1p61_pool61Part0236
    gPool1p61_pool61Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0239 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0240 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0241 : BasePool := (.node gPool1p61_pool61Part0239
    gPool1p61_pool61Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0242 : BasePool := (.node gPool1p61_pool61Part0238
    gPool1p61_pool61Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0243 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0244 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0245 : BasePool := (.node gPool1p61_pool61Part0243
    gPool1p61_pool61Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0246 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0247 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0248 : BasePool := (.node gPool1p61_pool61Part0246
    gPool1p61_pool61Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0249 : BasePool := (.node gPool1p61_pool61Part0245
    gPool1p61_pool61Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0250 : BasePool := (.node gPool1p61_pool61Part0242
    gPool1p61_pool61Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0251 : BasePool := (.node gPool1p61_pool61Part0235
    gPool1p61_pool61Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0252 : BasePool := (.node gPool1p61_pool61Part0220
    gPool1p61_pool61Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0253 : BasePool := (.node gPool1p61_pool61Part0189
    gPool1p61_pool61Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0254 : BasePool := (.node gPool1p61_pool61Part0126
    gPool1p61_pool61Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0255 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0256 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0257 : BasePool := (.node gPool1p61_pool61Part0255
    gPool1p61_pool61Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0258 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0259 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0260 : BasePool := (.node gPool1p61_pool61Part0258
    gPool1p61_pool61Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0261 : BasePool := (.node gPool1p61_pool61Part0257
    gPool1p61_pool61Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0262 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0263 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0264 : BasePool := (.node gPool1p61_pool61Part0262
    gPool1p61_pool61Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0265 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0266 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0267 : BasePool := (.node gPool1p61_pool61Part0265
    gPool1p61_pool61Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0268 : BasePool := (.node gPool1p61_pool61Part0264
    gPool1p61_pool61Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0269 : BasePool := (.node gPool1p61_pool61Part0261
    gPool1p61_pool61Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0270 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0271 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0272 : BasePool := (.node gPool1p61_pool61Part0270
    gPool1p61_pool61Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0273 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0274 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0275 : BasePool := (.node gPool1p61_pool61Part0273
    gPool1p61_pool61Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0276 : BasePool := (.node gPool1p61_pool61Part0272
    gPool1p61_pool61Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0277 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0278 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0279 : BasePool := (.node gPool1p61_pool61Part0277
    gPool1p61_pool61Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0280 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0281 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0282 : BasePool := (.node gPool1p61_pool61Part0280
    gPool1p61_pool61Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0283 : BasePool := (.node gPool1p61_pool61Part0279
    gPool1p61_pool61Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0284 : BasePool := (.node gPool1p61_pool61Part0276
    gPool1p61_pool61Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0285 : BasePool := (.node gPool1p61_pool61Part0269
    gPool1p61_pool61Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0286 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0287 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0288 : BasePool := (.node gPool1p61_pool61Part0286
    gPool1p61_pool61Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0289 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0290 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0291 : BasePool := (.node gPool1p61_pool61Part0289
    gPool1p61_pool61Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0292 : BasePool := (.node gPool1p61_pool61Part0288
    gPool1p61_pool61Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0293 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0294 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0295 : BasePool := (.node gPool1p61_pool61Part0293
    gPool1p61_pool61Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0296 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0297 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0298 : BasePool := (.node gPool1p61_pool61Part0296
    gPool1p61_pool61Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0299 : BasePool := (.node gPool1p61_pool61Part0295
    gPool1p61_pool61Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0300 : BasePool := (.node gPool1p61_pool61Part0292
    gPool1p61_pool61Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0301 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0302 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0303 : BasePool := (.node gPool1p61_pool61Part0301
    gPool1p61_pool61Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0304 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0305 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0306 : BasePool := (.node gPool1p61_pool61Part0304
    gPool1p61_pool61Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0307 : BasePool := (.node gPool1p61_pool61Part0303
    gPool1p61_pool61Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0308 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0309 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0310 : BasePool := (.node gPool1p61_pool61Part0308
    gPool1p61_pool61Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0311 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0312 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0313 : BasePool := (.node gPool1p61_pool61Part0311
    gPool1p61_pool61Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0314 : BasePool := (.node gPool1p61_pool61Part0310
    gPool1p61_pool61Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0315 : BasePool := (.node gPool1p61_pool61Part0307
    gPool1p61_pool61Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0316 : BasePool := (.node gPool1p61_pool61Part0300
    gPool1p61_pool61Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0317 : BasePool := (.node gPool1p61_pool61Part0285
    gPool1p61_pool61Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0318 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0319 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0320 : BasePool := (.node gPool1p61_pool61Part0318
    gPool1p61_pool61Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0321 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0322 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0323 : BasePool := (.node gPool1p61_pool61Part0321
    gPool1p61_pool61Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0324 : BasePool := (.node gPool1p61_pool61Part0320
    gPool1p61_pool61Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0325 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0326 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0327 : BasePool := (.node gPool1p61_pool61Part0325
    gPool1p61_pool61Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0328 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0329 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0330 : BasePool := (.node gPool1p61_pool61Part0328
    gPool1p61_pool61Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0331 : BasePool := (.node gPool1p61_pool61Part0327
    gPool1p61_pool61Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0332 : BasePool := (.node gPool1p61_pool61Part0324
    gPool1p61_pool61Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0333 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0334 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0335 : BasePool := (.node gPool1p61_pool61Part0333
    gPool1p61_pool61Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0336 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0337 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0338 : BasePool := (.node gPool1p61_pool61Part0336
    gPool1p61_pool61Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0339 : BasePool := (.node gPool1p61_pool61Part0335
    gPool1p61_pool61Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0340 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0341 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0342 : BasePool := (.node gPool1p61_pool61Part0340
    gPool1p61_pool61Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0343 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0344 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0345 : BasePool := (.node gPool1p61_pool61Part0343
    gPool1p61_pool61Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0346 : BasePool := (.node gPool1p61_pool61Part0342
    gPool1p61_pool61Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0347 : BasePool := (.node gPool1p61_pool61Part0339
    gPool1p61_pool61Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0348 : BasePool := (.node gPool1p61_pool61Part0332
    gPool1p61_pool61Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0349 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0350 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0351 : BasePool := (.node gPool1p61_pool61Part0349
    gPool1p61_pool61Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0352 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0353 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0354 : BasePool := (.node gPool1p61_pool61Part0352
    gPool1p61_pool61Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0355 : BasePool := (.node gPool1p61_pool61Part0351
    gPool1p61_pool61Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0356 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0357 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0358 : BasePool := (.node gPool1p61_pool61Part0356
    gPool1p61_pool61Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0359 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0360 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0361 : BasePool := (.node gPool1p61_pool61Part0359
    gPool1p61_pool61Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0362 : BasePool := (.node gPool1p61_pool61Part0358
    gPool1p61_pool61Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0363 : BasePool := (.node gPool1p61_pool61Part0355
    gPool1p61_pool61Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0364 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0365 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0366 : BasePool := (.node gPool1p61_pool61Part0364
    gPool1p61_pool61Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0367 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0368 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0369 : BasePool := (.node gPool1p61_pool61Part0367
    gPool1p61_pool61Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0370 : BasePool := (.node gPool1p61_pool61Part0366
    gPool1p61_pool61Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0371 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0372 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0373 : BasePool := (.node gPool1p61_pool61Part0371
    gPool1p61_pool61Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0374 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0375 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0376 : BasePool := (.node gPool1p61_pool61Part0374
    gPool1p61_pool61Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0377 : BasePool := (.node gPool1p61_pool61Part0373
    gPool1p61_pool61Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0378 : BasePool := (.node gPool1p61_pool61Part0370
    gPool1p61_pool61Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0379 : BasePool := (.node gPool1p61_pool61Part0363
    gPool1p61_pool61Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0380 : BasePool := (.node gPool1p61_pool61Part0348
    gPool1p61_pool61Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0381 : BasePool := (.node gPool1p61_pool61Part0317
    gPool1p61_pool61Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0382 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0383 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0384 : BasePool := (.node gPool1p61_pool61Part0382
    gPool1p61_pool61Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0385 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0386 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0387 : BasePool := (.node gPool1p61_pool61Part0385
    gPool1p61_pool61Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0388 : BasePool := (.node gPool1p61_pool61Part0384
    gPool1p61_pool61Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0389 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0390 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0391 : BasePool := (.node gPool1p61_pool61Part0389
    gPool1p61_pool61Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0392 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0393 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0394 : BasePool := (.node gPool1p61_pool61Part0392
    gPool1p61_pool61Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0395 : BasePool := (.node gPool1p61_pool61Part0391
    gPool1p61_pool61Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0396 : BasePool := (.node gPool1p61_pool61Part0388
    gPool1p61_pool61Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0397 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0398 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0399 : BasePool := (.node gPool1p61_pool61Part0397
    gPool1p61_pool61Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0400 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0401 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0402 : BasePool := (.node gPool1p61_pool61Part0400
    gPool1p61_pool61Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0403 : BasePool := (.node gPool1p61_pool61Part0399
    gPool1p61_pool61Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0404 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0405 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0406 : BasePool := (.node gPool1p61_pool61Part0404
    gPool1p61_pool61Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0407 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0408 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0409 : BasePool := (.node gPool1p61_pool61Part0407
    gPool1p61_pool61Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0410 : BasePool := (.node gPool1p61_pool61Part0406
    gPool1p61_pool61Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0411 : BasePool := (.node gPool1p61_pool61Part0403
    gPool1p61_pool61Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0412 : BasePool := (.node gPool1p61_pool61Part0396
    gPool1p61_pool61Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0413 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0414 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0415 : BasePool := (.node gPool1p61_pool61Part0413
    gPool1p61_pool61Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0416 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0417 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0418 : BasePool := (.node gPool1p61_pool61Part0416
    gPool1p61_pool61Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0419 : BasePool := (.node gPool1p61_pool61Part0415
    gPool1p61_pool61Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0420 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0421 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0422 : BasePool := (.node gPool1p61_pool61Part0420
    gPool1p61_pool61Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0423 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0424 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0425 : BasePool := (.node gPool1p61_pool61Part0423
    gPool1p61_pool61Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0426 : BasePool := (.node gPool1p61_pool61Part0422
    gPool1p61_pool61Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0427 : BasePool := (.node gPool1p61_pool61Part0419
    gPool1p61_pool61Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0428 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0429 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0430 : BasePool := (.node gPool1p61_pool61Part0428
    gPool1p61_pool61Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0431 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0432 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0433 : BasePool := (.node gPool1p61_pool61Part0431
    gPool1p61_pool61Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0434 : BasePool := (.node gPool1p61_pool61Part0430
    gPool1p61_pool61Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0435 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0436 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0437 : BasePool := (.node gPool1p61_pool61Part0435
    gPool1p61_pool61Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0438 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0439 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0440 : BasePool := (.node gPool1p61_pool61Part0438
    gPool1p61_pool61Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0441 : BasePool := (.node gPool1p61_pool61Part0437
    gPool1p61_pool61Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0442 : BasePool := (.node gPool1p61_pool61Part0434
    gPool1p61_pool61Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0443 : BasePool := (.node gPool1p61_pool61Part0427
    gPool1p61_pool61Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0444 : BasePool := (.node gPool1p61_pool61Part0412
    gPool1p61_pool61Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0445 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0446 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0447 : BasePool := (.node gPool1p61_pool61Part0445
    gPool1p61_pool61Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0448 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0449 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0450 : BasePool := (.node gPool1p61_pool61Part0448
    gPool1p61_pool61Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0451 : BasePool := (.node gPool1p61_pool61Part0447
    gPool1p61_pool61Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0452 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0453 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0454 : BasePool := (.node gPool1p61_pool61Part0452
    gPool1p61_pool61Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0455 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0456 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0457 : BasePool := (.node gPool1p61_pool61Part0455
    gPool1p61_pool61Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0458 : BasePool := (.node gPool1p61_pool61Part0454
    gPool1p61_pool61Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0459 : BasePool := (.node gPool1p61_pool61Part0451
    gPool1p61_pool61Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0460 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0461 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0462 : BasePool := (.node gPool1p61_pool61Part0460
    gPool1p61_pool61Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0463 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0464 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0465 : BasePool := (.node gPool1p61_pool61Part0463
    gPool1p61_pool61Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0466 : BasePool := (.node gPool1p61_pool61Part0462
    gPool1p61_pool61Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0467 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0468 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0469 : BasePool := (.node gPool1p61_pool61Part0467
    gPool1p61_pool61Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0470 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0471 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0472 : BasePool := (.node gPool1p61_pool61Part0470
    gPool1p61_pool61Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0473 : BasePool := (.node gPool1p61_pool61Part0469
    gPool1p61_pool61Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0474 : BasePool := (.node gPool1p61_pool61Part0466
    gPool1p61_pool61Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0475 : BasePool := (.node gPool1p61_pool61Part0459
    gPool1p61_pool61Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0476 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0477 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0478 : BasePool := (.node gPool1p61_pool61Part0476
    gPool1p61_pool61Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0479 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0480 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0481 : BasePool := (.node gPool1p61_pool61Part0479
    gPool1p61_pool61Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0482 : BasePool := (.node gPool1p61_pool61Part0478
    gPool1p61_pool61Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0483 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0484 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0485 : BasePool := (.node gPool1p61_pool61Part0483
    gPool1p61_pool61Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0486 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0487 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0488 : BasePool := (.node gPool1p61_pool61Part0486
    gPool1p61_pool61Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0489 : BasePool := (.node gPool1p61_pool61Part0485
    gPool1p61_pool61Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0490 : BasePool := (.node gPool1p61_pool61Part0482
    gPool1p61_pool61Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0491 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0492 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0493 : BasePool := (.node gPool1p61_pool61Part0491
    gPool1p61_pool61Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0494 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0495 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0496 : BasePool := (.node gPool1p61_pool61Part0494
    gPool1p61_pool61Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0497 : BasePool := (.node gPool1p61_pool61Part0493
    gPool1p61_pool61Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0498 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0499 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0500 : BasePool := (.node gPool1p61_pool61Part0498
    gPool1p61_pool61Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0501 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0502 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0503 : BasePool := (.node gPool1p61_pool61Part0501
    gPool1p61_pool61Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0504 : BasePool := (.node gPool1p61_pool61Part0500
    gPool1p61_pool61Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0505 : BasePool := (.node gPool1p61_pool61Part0497
    gPool1p61_pool61Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0506 : BasePool := (.node gPool1p61_pool61Part0490
    gPool1p61_pool61Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0507 : BasePool := (.node gPool1p61_pool61Part0475
    gPool1p61_pool61Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0508 : BasePool := (.node gPool1p61_pool61Part0444
    gPool1p61_pool61Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0509 : BasePool := (.node gPool1p61_pool61Part0381
    gPool1p61_pool61Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p61_pool61Part0510 : BasePool := (.node gPool1p61_pool61Part0254
    gPool1p61_pool61Part0509)

/-- Generated certificate root. -/
noncomputable def pool61 : BasePool := gPool1p61_pool61Part0510

theorem pool61_ok : poolValid 17 19 dirs17 dirs19 pool61 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
