/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable1

/-! # Quad Geo Pool1p60 -/

@[expose] public section

namespace Sun273568.Quad.Geo1
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool60` for the quad geo pool1p60 case. -/
noncomputable abbrev gPool1p60_pool60Part0000 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0001 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0002 : BasePool := (.node gPool1p60_pool60Part0000
    gPool1p60_pool60Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0003 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0004 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0005 : BasePool := (.node gPool1p60_pool60Part0003
    gPool1p60_pool60Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0006 : BasePool := (.node gPool1p60_pool60Part0002
    gPool1p60_pool60Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0007 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0008 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0009 : BasePool := (.node gPool1p60_pool60Part0007
    gPool1p60_pool60Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0010 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0011 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0012 : BasePool := (.node gPool1p60_pool60Part0010
    gPool1p60_pool60Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0013 : BasePool := (.node gPool1p60_pool60Part0009
    gPool1p60_pool60Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0014 : BasePool := (.node gPool1p60_pool60Part0006
    gPool1p60_pool60Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0015 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0016 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0017 : BasePool := (.node gPool1p60_pool60Part0015
    gPool1p60_pool60Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0018 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0019 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0020 : BasePool := (.node gPool1p60_pool60Part0018
    gPool1p60_pool60Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0021 : BasePool := (.node gPool1p60_pool60Part0017
    gPool1p60_pool60Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0022 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0023 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0024 : BasePool := (.node gPool1p60_pool60Part0022
    gPool1p60_pool60Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0025 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0026 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0027 : BasePool := (.node gPool1p60_pool60Part0025
    gPool1p60_pool60Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0028 : BasePool := (.node gPool1p60_pool60Part0024
    gPool1p60_pool60Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0029 : BasePool := (.node gPool1p60_pool60Part0021
    gPool1p60_pool60Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0030 : BasePool := (.node gPool1p60_pool60Part0014
    gPool1p60_pool60Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0031 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0032 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0033 : BasePool := (.node gPool1p60_pool60Part0031
    gPool1p60_pool60Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0034 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0035 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0036 : BasePool := (.node gPool1p60_pool60Part0034
    gPool1p60_pool60Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0037 : BasePool := (.node gPool1p60_pool60Part0033
    gPool1p60_pool60Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0038 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0039 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0040 : BasePool := (.node gPool1p60_pool60Part0038
    gPool1p60_pool60Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0041 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0042 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0043 : BasePool := (.node gPool1p60_pool60Part0041
    gPool1p60_pool60Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0044 : BasePool := (.node gPool1p60_pool60Part0040
    gPool1p60_pool60Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0045 : BasePool := (.node gPool1p60_pool60Part0037
    gPool1p60_pool60Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0046 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0047 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0048 : BasePool := (.node gPool1p60_pool60Part0046
    gPool1p60_pool60Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0049 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0050 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0051 : BasePool := (.node gPool1p60_pool60Part0049
    gPool1p60_pool60Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0052 : BasePool := (.node gPool1p60_pool60Part0048
    gPool1p60_pool60Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0053 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0054 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0055 : BasePool := (.node gPool1p60_pool60Part0053
    gPool1p60_pool60Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0056 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0057 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0058 : BasePool := (.node gPool1p60_pool60Part0056
    gPool1p60_pool60Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0059 : BasePool := (.node gPool1p60_pool60Part0055
    gPool1p60_pool60Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0060 : BasePool := (.node gPool1p60_pool60Part0052
    gPool1p60_pool60Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0061 : BasePool := (.node gPool1p60_pool60Part0045
    gPool1p60_pool60Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0062 : BasePool := (.node gPool1p60_pool60Part0030
    gPool1p60_pool60Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0063 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0064 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0065 : BasePool := (.node gPool1p60_pool60Part0063
    gPool1p60_pool60Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0066 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0067 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0068 : BasePool := (.node gPool1p60_pool60Part0066
    gPool1p60_pool60Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0069 : BasePool := (.node gPool1p60_pool60Part0065
    gPool1p60_pool60Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0070 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0071 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0072 : BasePool := (.node gPool1p60_pool60Part0070
    gPool1p60_pool60Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0073 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0074 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0075 : BasePool := (.node gPool1p60_pool60Part0073
    gPool1p60_pool60Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0076 : BasePool := (.node gPool1p60_pool60Part0072
    gPool1p60_pool60Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0077 : BasePool := (.node gPool1p60_pool60Part0069
    gPool1p60_pool60Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0078 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0079 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0080 : BasePool := (.node gPool1p60_pool60Part0078
    gPool1p60_pool60Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0081 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0082 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0083 : BasePool := (.node gPool1p60_pool60Part0081
    gPool1p60_pool60Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0084 : BasePool := (.node gPool1p60_pool60Part0080
    gPool1p60_pool60Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0085 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0086 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0087 : BasePool := (.node gPool1p60_pool60Part0085
    gPool1p60_pool60Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0088 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0089 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0090 : BasePool := (.node gPool1p60_pool60Part0088
    gPool1p60_pool60Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0091 : BasePool := (.node gPool1p60_pool60Part0087
    gPool1p60_pool60Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0092 : BasePool := (.node gPool1p60_pool60Part0084
    gPool1p60_pool60Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0093 : BasePool := (.node gPool1p60_pool60Part0077
    gPool1p60_pool60Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0094 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0095 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0096 : BasePool := (.node gPool1p60_pool60Part0094
    gPool1p60_pool60Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0097 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0098 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0099 : BasePool := (.node gPool1p60_pool60Part0097
    gPool1p60_pool60Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0100 : BasePool := (.node gPool1p60_pool60Part0096
    gPool1p60_pool60Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0101 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0102 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0103 : BasePool := (.node gPool1p60_pool60Part0101
    gPool1p60_pool60Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0104 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0105 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0106 : BasePool := (.node gPool1p60_pool60Part0104
    gPool1p60_pool60Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0107 : BasePool := (.node gPool1p60_pool60Part0103
    gPool1p60_pool60Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0108 : BasePool := (.node gPool1p60_pool60Part0100
    gPool1p60_pool60Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0109 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0110 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0111 : BasePool := (.node gPool1p60_pool60Part0109
    gPool1p60_pool60Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0112 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0113 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0114 : BasePool := (.node gPool1p60_pool60Part0112
    gPool1p60_pool60Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0115 : BasePool := (.node gPool1p60_pool60Part0111
    gPool1p60_pool60Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0116 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0117 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0118 : BasePool := (.node gPool1p60_pool60Part0116
    gPool1p60_pool60Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0119 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0120 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0121 : BasePool := (.node gPool1p60_pool60Part0119
    gPool1p60_pool60Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0122 : BasePool := (.node gPool1p60_pool60Part0118
    gPool1p60_pool60Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0123 : BasePool := (.node gPool1p60_pool60Part0115
    gPool1p60_pool60Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0124 : BasePool := (.node gPool1p60_pool60Part0108
    gPool1p60_pool60Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0125 : BasePool := (.node gPool1p60_pool60Part0093
    gPool1p60_pool60Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0126 : BasePool := (.node gPool1p60_pool60Part0062
    gPool1p60_pool60Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0127 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0128 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0129 : BasePool := (.node gPool1p60_pool60Part0127
    gPool1p60_pool60Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0130 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0131 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0132 : BasePool := (.node gPool1p60_pool60Part0130
    gPool1p60_pool60Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0133 : BasePool := (.node gPool1p60_pool60Part0129
    gPool1p60_pool60Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0134 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0135 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0136 : BasePool := (.node gPool1p60_pool60Part0134
    gPool1p60_pool60Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0137 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0138 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0139 : BasePool := (.node gPool1p60_pool60Part0137
    gPool1p60_pool60Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0140 : BasePool := (.node gPool1p60_pool60Part0136
    gPool1p60_pool60Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0141 : BasePool := (.node gPool1p60_pool60Part0133
    gPool1p60_pool60Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0142 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0143 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0144 : BasePool := (.node gPool1p60_pool60Part0142
    gPool1p60_pool60Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0145 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0146 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0147 : BasePool := (.node gPool1p60_pool60Part0145
    gPool1p60_pool60Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0148 : BasePool := (.node gPool1p60_pool60Part0144
    gPool1p60_pool60Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0149 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0150 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0151 : BasePool := (.node gPool1p60_pool60Part0149
    gPool1p60_pool60Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0152 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0153 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0154 : BasePool := (.node gPool1p60_pool60Part0152
    gPool1p60_pool60Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0155 : BasePool := (.node gPool1p60_pool60Part0151
    gPool1p60_pool60Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0156 : BasePool := (.node gPool1p60_pool60Part0148
    gPool1p60_pool60Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0157 : BasePool := (.node gPool1p60_pool60Part0141
    gPool1p60_pool60Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0158 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0159 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0160 : BasePool := (.node gPool1p60_pool60Part0158
    gPool1p60_pool60Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0161 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0162 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0163 : BasePool := (.node gPool1p60_pool60Part0161
    gPool1p60_pool60Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0164 : BasePool := (.node gPool1p60_pool60Part0160
    gPool1p60_pool60Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0165 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0166 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0167 : BasePool := (.node gPool1p60_pool60Part0165
    gPool1p60_pool60Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0168 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0169 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0170 : BasePool := (.node gPool1p60_pool60Part0168
    gPool1p60_pool60Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0171 : BasePool := (.node gPool1p60_pool60Part0167
    gPool1p60_pool60Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0172 : BasePool := (.node gPool1p60_pool60Part0164
    gPool1p60_pool60Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0173 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0174 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0175 : BasePool := (.node gPool1p60_pool60Part0173
    gPool1p60_pool60Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0176 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0177 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0178 : BasePool := (.node gPool1p60_pool60Part0176
    gPool1p60_pool60Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0179 : BasePool := (.node gPool1p60_pool60Part0175
    gPool1p60_pool60Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0180 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0181 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0182 : BasePool := (.node gPool1p60_pool60Part0180
    gPool1p60_pool60Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0183 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0184 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0185 : BasePool := (.node gPool1p60_pool60Part0183
    gPool1p60_pool60Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0186 : BasePool := (.node gPool1p60_pool60Part0182
    gPool1p60_pool60Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0187 : BasePool := (.node gPool1p60_pool60Part0179
    gPool1p60_pool60Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0188 : BasePool := (.node gPool1p60_pool60Part0172
    gPool1p60_pool60Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0189 : BasePool := (.node gPool1p60_pool60Part0157
    gPool1p60_pool60Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0190 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0191 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0192 : BasePool := (.node gPool1p60_pool60Part0190
    gPool1p60_pool60Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0193 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0194 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0195 : BasePool := (.node gPool1p60_pool60Part0193
    gPool1p60_pool60Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0196 : BasePool := (.node gPool1p60_pool60Part0192
    gPool1p60_pool60Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0197 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0198 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0199 : BasePool := (.node gPool1p60_pool60Part0197
    gPool1p60_pool60Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0200 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0201 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0202 : BasePool := (.node gPool1p60_pool60Part0200
    gPool1p60_pool60Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0203 : BasePool := (.node gPool1p60_pool60Part0199
    gPool1p60_pool60Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0204 : BasePool := (.node gPool1p60_pool60Part0196
    gPool1p60_pool60Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0205 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0206 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0207 : BasePool := (.node gPool1p60_pool60Part0205
    gPool1p60_pool60Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0208 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0209 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0210 : BasePool := (.node gPool1p60_pool60Part0208
    gPool1p60_pool60Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0211 : BasePool := (.node gPool1p60_pool60Part0207
    gPool1p60_pool60Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0212 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0213 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0214 : BasePool := (.node gPool1p60_pool60Part0212
    gPool1p60_pool60Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0215 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0216 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0217 : BasePool := (.node gPool1p60_pool60Part0215
    gPool1p60_pool60Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0218 : BasePool := (.node gPool1p60_pool60Part0214
    gPool1p60_pool60Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0219 : BasePool := (.node gPool1p60_pool60Part0211
    gPool1p60_pool60Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0220 : BasePool := (.node gPool1p60_pool60Part0204
    gPool1p60_pool60Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0221 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0222 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0223 : BasePool := (.node gPool1p60_pool60Part0221
    gPool1p60_pool60Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0224 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0225 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0226 : BasePool := (.node gPool1p60_pool60Part0224
    gPool1p60_pool60Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0227 : BasePool := (.node gPool1p60_pool60Part0223
    gPool1p60_pool60Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0228 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0229 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0230 : BasePool := (.node gPool1p60_pool60Part0228
    gPool1p60_pool60Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0231 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0232 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0233 : BasePool := (.node gPool1p60_pool60Part0231
    gPool1p60_pool60Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0234 : BasePool := (.node gPool1p60_pool60Part0230
    gPool1p60_pool60Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0235 : BasePool := (.node gPool1p60_pool60Part0227
    gPool1p60_pool60Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0236 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0237 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0238 : BasePool := (.node gPool1p60_pool60Part0236
    gPool1p60_pool60Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0239 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0240 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0241 : BasePool := (.node gPool1p60_pool60Part0239
    gPool1p60_pool60Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0242 : BasePool := (.node gPool1p60_pool60Part0238
    gPool1p60_pool60Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0243 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0244 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0245 : BasePool := (.node gPool1p60_pool60Part0243
    gPool1p60_pool60Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0246 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0247 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0248 : BasePool := (.node gPool1p60_pool60Part0246
    gPool1p60_pool60Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0249 : BasePool := (.node gPool1p60_pool60Part0245
    gPool1p60_pool60Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0250 : BasePool := (.node gPool1p60_pool60Part0242
    gPool1p60_pool60Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0251 : BasePool := (.node gPool1p60_pool60Part0235
    gPool1p60_pool60Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0252 : BasePool := (.node gPool1p60_pool60Part0220
    gPool1p60_pool60Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0253 : BasePool := (.node gPool1p60_pool60Part0189
    gPool1p60_pool60Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0254 : BasePool := (.node gPool1p60_pool60Part0126
    gPool1p60_pool60Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0255 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0256 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0257 : BasePool := (.node gPool1p60_pool60Part0255
    gPool1p60_pool60Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0258 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0259 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0260 : BasePool := (.node gPool1p60_pool60Part0258
    gPool1p60_pool60Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0261 : BasePool := (.node gPool1p60_pool60Part0257
    gPool1p60_pool60Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0262 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0263 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0264 : BasePool := (.node gPool1p60_pool60Part0262
    gPool1p60_pool60Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0265 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0266 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0267 : BasePool := (.node gPool1p60_pool60Part0265
    gPool1p60_pool60Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0268 : BasePool := (.node gPool1p60_pool60Part0264
    gPool1p60_pool60Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0269 : BasePool := (.node gPool1p60_pool60Part0261
    gPool1p60_pool60Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0270 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0271 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0272 : BasePool := (.node gPool1p60_pool60Part0270
    gPool1p60_pool60Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0273 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0274 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0275 : BasePool := (.node gPool1p60_pool60Part0273
    gPool1p60_pool60Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0276 : BasePool := (.node gPool1p60_pool60Part0272
    gPool1p60_pool60Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0277 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0278 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0279 : BasePool := (.node gPool1p60_pool60Part0277
    gPool1p60_pool60Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0280 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0281 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0282 : BasePool := (.node gPool1p60_pool60Part0280
    gPool1p60_pool60Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0283 : BasePool := (.node gPool1p60_pool60Part0279
    gPool1p60_pool60Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0284 : BasePool := (.node gPool1p60_pool60Part0276
    gPool1p60_pool60Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0285 : BasePool := (.node gPool1p60_pool60Part0269
    gPool1p60_pool60Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0286 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0287 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0288 : BasePool := (.node gPool1p60_pool60Part0286
    gPool1p60_pool60Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0289 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0290 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0291 : BasePool := (.node gPool1p60_pool60Part0289
    gPool1p60_pool60Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0292 : BasePool := (.node gPool1p60_pool60Part0288
    gPool1p60_pool60Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0293 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0294 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0295 : BasePool := (.node gPool1p60_pool60Part0293
    gPool1p60_pool60Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0296 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0297 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0298 : BasePool := (.node gPool1p60_pool60Part0296
    gPool1p60_pool60Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0299 : BasePool := (.node gPool1p60_pool60Part0295
    gPool1p60_pool60Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0300 : BasePool := (.node gPool1p60_pool60Part0292
    gPool1p60_pool60Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0301 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0302 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0303 : BasePool := (.node gPool1p60_pool60Part0301
    gPool1p60_pool60Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0304 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0305 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230),
    (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0306 : BasePool := (.node gPool1p60_pool60Part0304
    gPool1p60_pool60Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0307 : BasePool := (.node gPool1p60_pool60Part0303
    gPool1p60_pool60Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0308 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0309 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0310 : BasePool := (.node gPool1p60_pool60Part0308
    gPool1p60_pool60Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0311 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0312 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0313 : BasePool := (.node gPool1p60_pool60Part0311
    gPool1p60_pool60Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0314 : BasePool := (.node gPool1p60_pool60Part0310
    gPool1p60_pool60Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0315 : BasePool := (.node gPool1p60_pool60Part0307
    gPool1p60_pool60Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0316 : BasePool := (.node gPool1p60_pool60Part0300
    gPool1p60_pool60Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0317 : BasePool := (.node gPool1p60_pool60Part0285
    gPool1p60_pool60Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0318 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0319 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0320 : BasePool := (.node gPool1p60_pool60Part0318
    gPool1p60_pool60Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0321 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0322 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0323 : BasePool := (.node gPool1p60_pool60Part0321
    gPool1p60_pool60Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0324 : BasePool := (.node gPool1p60_pool60Part0320
    gPool1p60_pool60Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0325 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0326 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0327 : BasePool := (.node gPool1p60_pool60Part0325
    gPool1p60_pool60Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0328 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0329 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0330 : BasePool := (.node gPool1p60_pool60Part0328
    gPool1p60_pool60Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0331 : BasePool := (.node gPool1p60_pool60Part0327
    gPool1p60_pool60Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0332 : BasePool := (.node gPool1p60_pool60Part0324
    gPool1p60_pool60Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0333 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0334 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0335 : BasePool := (.node gPool1p60_pool60Part0333
    gPool1p60_pool60Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0336 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0337 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0338 : BasePool := (.node gPool1p60_pool60Part0336
    gPool1p60_pool60Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0339 : BasePool := (.node gPool1p60_pool60Part0335
    gPool1p60_pool60Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0340 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0341 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0342 : BasePool := (.node gPool1p60_pool60Part0340
    gPool1p60_pool60Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0343 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0344 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0345 : BasePool := (.node gPool1p60_pool60Part0343
    gPool1p60_pool60Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0346 : BasePool := (.node gPool1p60_pool60Part0342
    gPool1p60_pool60Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0347 : BasePool := (.node gPool1p60_pool60Part0339
    gPool1p60_pool60Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0348 : BasePool := (.node gPool1p60_pool60Part0332
    gPool1p60_pool60Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0349 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0350 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0351 : BasePool := (.node gPool1p60_pool60Part0349
    gPool1p60_pool60Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0352 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0353 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0354 : BasePool := (.node gPool1p60_pool60Part0352
    gPool1p60_pool60Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0355 : BasePool := (.node gPool1p60_pool60Part0351
    gPool1p60_pool60Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0356 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0357 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0358 : BasePool := (.node gPool1p60_pool60Part0356
    gPool1p60_pool60Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0359 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0360 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0361 : BasePool := (.node gPool1p60_pool60Part0359
    gPool1p60_pool60Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0362 : BasePool := (.node gPool1p60_pool60Part0358
    gPool1p60_pool60Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0363 : BasePool := (.node gPool1p60_pool60Part0355
    gPool1p60_pool60Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0364 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0365 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0366 : BasePool := (.node gPool1p60_pool60Part0364
    gPool1p60_pool60Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0367 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0368 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0369 : BasePool := (.node gPool1p60_pool60Part0367
    gPool1p60_pool60Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0370 : BasePool := (.node gPool1p60_pool60Part0366
    gPool1p60_pool60Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0371 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0372 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0373 : BasePool := (.node gPool1p60_pool60Part0371
    gPool1p60_pool60Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0374 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0375 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0376 : BasePool := (.node gPool1p60_pool60Part0374
    gPool1p60_pool60Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0377 : BasePool := (.node gPool1p60_pool60Part0373
    gPool1p60_pool60Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0378 : BasePool := (.node gPool1p60_pool60Part0370
    gPool1p60_pool60Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0379 : BasePool := (.node gPool1p60_pool60Part0363
    gPool1p60_pool60Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0380 : BasePool := (.node gPool1p60_pool60Part0348
    gPool1p60_pool60Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0381 : BasePool := (.node gPool1p60_pool60Part0317
    gPool1p60_pool60Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0382 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0383 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0384 : BasePool := (.node gPool1p60_pool60Part0382
    gPool1p60_pool60Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0385 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0386 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0387 : BasePool := (.node gPool1p60_pool60Part0385
    gPool1p60_pool60Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0388 : BasePool := (.node gPool1p60_pool60Part0384
    gPool1p60_pool60Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0389 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0390 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0391 : BasePool := (.node gPool1p60_pool60Part0389
    gPool1p60_pool60Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0392 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0393 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0394 : BasePool := (.node gPool1p60_pool60Part0392
    gPool1p60_pool60Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0395 : BasePool := (.node gPool1p60_pool60Part0391
    gPool1p60_pool60Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0396 : BasePool := (.node gPool1p60_pool60Part0388
    gPool1p60_pool60Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0397 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0398 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0399 : BasePool := (.node gPool1p60_pool60Part0397
    gPool1p60_pool60Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0400 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0401 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0402 : BasePool := (.node gPool1p60_pool60Part0400
    gPool1p60_pool60Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0403 : BasePool := (.node gPool1p60_pool60Part0399
    gPool1p60_pool60Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0404 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0405 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0406 : BasePool := (.node gPool1p60_pool60Part0404
    gPool1p60_pool60Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0407 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0408 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0409 : BasePool := (.node gPool1p60_pool60Part0407
    gPool1p60_pool60Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0410 : BasePool := (.node gPool1p60_pool60Part0406
    gPool1p60_pool60Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0411 : BasePool := (.node gPool1p60_pool60Part0403
    gPool1p60_pool60Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0412 : BasePool := (.node gPool1p60_pool60Part0396
    gPool1p60_pool60Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0413 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0414 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0415 : BasePool := (.node gPool1p60_pool60Part0413
    gPool1p60_pool60Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0416 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0417 : BasePool := (.leaf ⟨((-1615, -3230,
    -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0418 : BasePool := (.node gPool1p60_pool60Part0416
    gPool1p60_pool60Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0419 : BasePool := (.node gPool1p60_pool60Part0415
    gPool1p60_pool60Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0420 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0421 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0422 : BasePool := (.node gPool1p60_pool60Part0420
    gPool1p60_pool60Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0423 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0424 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0425 : BasePool := (.node gPool1p60_pool60Part0423
    gPool1p60_pool60Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0426 : BasePool := (.node gPool1p60_pool60Part0422
    gPool1p60_pool60Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0427 : BasePool := (.node gPool1p60_pool60Part0419
    gPool1p60_pool60Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0428 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0429 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0430 : BasePool := (.node gPool1p60_pool60Part0428
    gPool1p60_pool60Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0431 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0432 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0433 : BasePool := (.node gPool1p60_pool60Part0431
    gPool1p60_pool60Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0434 : BasePool := (.node gPool1p60_pool60Part0430
    gPool1p60_pool60Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0435 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0436 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0437 : BasePool := (.node gPool1p60_pool60Part0435
    gPool1p60_pool60Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0438 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0439 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0440 : BasePool := (.node gPool1p60_pool60Part0438
    gPool1p60_pool60Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0441 : BasePool := (.node gPool1p60_pool60Part0437
    gPool1p60_pool60Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0442 : BasePool := (.node gPool1p60_pool60Part0434
    gPool1p60_pool60Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0443 : BasePool := (.node gPool1p60_pool60Part0427
    gPool1p60_pool60Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0444 : BasePool := (.node gPool1p60_pool60Part0412
    gPool1p60_pool60Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0445 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0446 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0447 : BasePool := (.node gPool1p60_pool60Part0445
    gPool1p60_pool60Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0448 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0449 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0450 : BasePool := (.node gPool1p60_pool60Part0448
    gPool1p60_pool60Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0451 : BasePool := (.node gPool1p60_pool60Part0447
    gPool1p60_pool60Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0452 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0453 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0454 : BasePool := (.node gPool1p60_pool60Part0452
    gPool1p60_pool60Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0455 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0456 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0457 : BasePool := (.node gPool1p60_pool60Part0455
    gPool1p60_pool60Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0458 : BasePool := (.node gPool1p60_pool60Part0454
    gPool1p60_pool60Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0459 : BasePool := (.node gPool1p60_pool60Part0451
    gPool1p60_pool60Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0460 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0461 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0462 : BasePool := (.node gPool1p60_pool60Part0460
    gPool1p60_pool60Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0463 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0464 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0465 : BasePool := (.node gPool1p60_pool60Part0463
    gPool1p60_pool60Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0466 : BasePool := (.node gPool1p60_pool60Part0462
    gPool1p60_pool60Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0467 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0468 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0469 : BasePool := (.node gPool1p60_pool60Part0467
    gPool1p60_pool60Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0470 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0471 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0472 : BasePool := (.node gPool1p60_pool60Part0470
    gPool1p60_pool60Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0473 : BasePool := (.node gPool1p60_pool60Part0469
    gPool1p60_pool60Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0474 : BasePool := (.node gPool1p60_pool60Part0466
    gPool1p60_pool60Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0475 : BasePool := (.node gPool1p60_pool60Part0459
    gPool1p60_pool60Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0476 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0477 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230,
    -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0478 : BasePool := (.node gPool1p60_pool60Part0476
    gPool1p60_pool60Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0479 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0480 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230,
    3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0481 : BasePool := (.node gPool1p60_pool60Part0479
    gPool1p60_pool60Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0482 : BasePool := (.node gPool1p60_pool60Part0478
    gPool1p60_pool60Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0483 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0484 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615,
    3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0485 : BasePool := (.node gPool1p60_pool60Part0483
    gPool1p60_pool60Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0486 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0487 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0488 : BasePool := (.node gPool1p60_pool60Part0486
    gPool1p60_pool60Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0489 : BasePool := (.node gPool1p60_pool60Part0485
    gPool1p60_pool60Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0490 : BasePool := (.node gPool1p60_pool60Part0482
    gPool1p60_pool60Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0491 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0492 : BasePool := (.leaf ⟨((-1615,
    -3230, -3230), (-3230, -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0493 : BasePool := (.node gPool1p60_pool60Part0491
    gPool1p60_pool60Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0494 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0495 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0496 : BasePool := (.node gPool1p60_pool60Part0494
    gPool1p60_pool60Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0497 : BasePool := (.node gPool1p60_pool60Part0493
    gPool1p60_pool60Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0498 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0499 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0500 : BasePool := (.node gPool1p60_pool60Part0498
    gPool1p60_pool60Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0501 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0502 : BasePool := (.leaf ⟨((-1615, -3230, -3230),
    (-3230,
    -1615, 3230), (-3230, 3230, -1615)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0503 : BasePool := (.node gPool1p60_pool60Part0501
    gPool1p60_pool60Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0504 : BasePool := (.node gPool1p60_pool60Part0500
    gPool1p60_pool60Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0505 : BasePool := (.node gPool1p60_pool60Part0497
    gPool1p60_pool60Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0506 : BasePool := (.node gPool1p60_pool60Part0490
    gPool1p60_pool60Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0507 : BasePool := (.node gPool1p60_pool60Part0475
    gPool1p60_pool60Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0508 : BasePool := (.node gPool1p60_pool60Part0444
    gPool1p60_pool60Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0509 : BasePool := (.node gPool1p60_pool60Part0381
    gPool1p60_pool60Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool1p60_pool60Part0510 : BasePool := (.node gPool1p60_pool60Part0254
    gPool1p60_pool60Part0509)

/-- Generated certificate root. -/
noncomputable def pool60 : BasePool := gPool1p60_pool60Part0510

theorem pool60_ok : poolValid 17 19 dirs17 dirs19 pool60 = true := by
  decide +kernel

end Sun273568.Quad.Geo1
