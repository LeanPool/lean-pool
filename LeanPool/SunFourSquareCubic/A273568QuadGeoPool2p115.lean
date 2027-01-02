/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p115 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool115` for the quad geo pool2p115 case. -/
noncomputable abbrev gPool2p115_pool115Part0000 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0001 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0002 : BasePool := (.node gPool2p115_pool115Part0000
    gPool2p115_pool115Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0003 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0004 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0005 : BasePool := (.node gPool2p115_pool115Part0003
    gPool2p115_pool115Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0006 : BasePool := (.node gPool2p115_pool115Part0002
    gPool2p115_pool115Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0007 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0008 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0009 : BasePool := (.node gPool2p115_pool115Part0007
    gPool2p115_pool115Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0010 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0011 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0012 : BasePool := (.node gPool2p115_pool115Part0010
    gPool2p115_pool115Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0013 : BasePool := (.node gPool2p115_pool115Part0009
    gPool2p115_pool115Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0014 : BasePool := (.node gPool2p115_pool115Part0006
    gPool2p115_pool115Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0015 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0016 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0017 : BasePool := (.node gPool2p115_pool115Part0015
    gPool2p115_pool115Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0018 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0019 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0020 : BasePool := (.node gPool2p115_pool115Part0018
    gPool2p115_pool115Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0021 : BasePool := (.node gPool2p115_pool115Part0017
    gPool2p115_pool115Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0022 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0023 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0024 : BasePool := (.node gPool2p115_pool115Part0022
    gPool2p115_pool115Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0025 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0026 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0027 : BasePool := (.node gPool2p115_pool115Part0025
    gPool2p115_pool115Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0028 : BasePool := (.node gPool2p115_pool115Part0024
    gPool2p115_pool115Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0029 : BasePool := (.node gPool2p115_pool115Part0021
    gPool2p115_pool115Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0030 : BasePool := (.node gPool2p115_pool115Part0014
    gPool2p115_pool115Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0031 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0032 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0033 : BasePool := (.node gPool2p115_pool115Part0031
    gPool2p115_pool115Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0034 : BasePool := (.leaf ⟨((-1955, -3910,
    -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0035 : BasePool := (.leaf ⟨((-1955, -3910,
    -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0036 : BasePool := (.node gPool2p115_pool115Part0034
    gPool2p115_pool115Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0037 : BasePool := (.node gPool2p115_pool115Part0033
    gPool2p115_pool115Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0038 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0039 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0040 : BasePool := (.node gPool2p115_pool115Part0038
    gPool2p115_pool115Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0041 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0042 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0043 : BasePool := (.node gPool2p115_pool115Part0041
    gPool2p115_pool115Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0044 : BasePool := (.node gPool2p115_pool115Part0040
    gPool2p115_pool115Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0045 : BasePool := (.node gPool2p115_pool115Part0037
    gPool2p115_pool115Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0046 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0047 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0048 : BasePool := (.node gPool2p115_pool115Part0046
    gPool2p115_pool115Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0049 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0050 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0051 : BasePool := (.node gPool2p115_pool115Part0049
    gPool2p115_pool115Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0052 : BasePool := (.node gPool2p115_pool115Part0048
    gPool2p115_pool115Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0053 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0054 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0055 : BasePool := (.node gPool2p115_pool115Part0053
    gPool2p115_pool115Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0056 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0057 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0058 : BasePool := (.node gPool2p115_pool115Part0056
    gPool2p115_pool115Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0059 : BasePool := (.node gPool2p115_pool115Part0055
    gPool2p115_pool115Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0060 : BasePool := (.node gPool2p115_pool115Part0052
    gPool2p115_pool115Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0061 : BasePool := (.node gPool2p115_pool115Part0045
    gPool2p115_pool115Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0062 : BasePool := (.node gPool2p115_pool115Part0030
    gPool2p115_pool115Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0063 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0064 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0065 : BasePool := (.node gPool2p115_pool115Part0063
    gPool2p115_pool115Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0066 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0067 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0068 : BasePool := (.node gPool2p115_pool115Part0066
    gPool2p115_pool115Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0069 : BasePool := (.node gPool2p115_pool115Part0065
    gPool2p115_pool115Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0070 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0071 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0072 : BasePool := (.node gPool2p115_pool115Part0070
    gPool2p115_pool115Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0073 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0074 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0075 : BasePool := (.node gPool2p115_pool115Part0073
    gPool2p115_pool115Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0076 : BasePool := (.node gPool2p115_pool115Part0072
    gPool2p115_pool115Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0077 : BasePool := (.node gPool2p115_pool115Part0069
    gPool2p115_pool115Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0078 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0079 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0080 : BasePool := (.node gPool2p115_pool115Part0078
    gPool2p115_pool115Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0081 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0082 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0083 : BasePool := (.node gPool2p115_pool115Part0081
    gPool2p115_pool115Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0084 : BasePool := (.node gPool2p115_pool115Part0080
    gPool2p115_pool115Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0085 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0086 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0087 : BasePool := (.node gPool2p115_pool115Part0085
    gPool2p115_pool115Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0088 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0089 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0090 : BasePool := (.node gPool2p115_pool115Part0088
    gPool2p115_pool115Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0091 : BasePool := (.node gPool2p115_pool115Part0087
    gPool2p115_pool115Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0092 : BasePool := (.node gPool2p115_pool115Part0084
    gPool2p115_pool115Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0093 : BasePool := (.node gPool2p115_pool115Part0077
    gPool2p115_pool115Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0094 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0095 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0096 : BasePool := (.node gPool2p115_pool115Part0094
    gPool2p115_pool115Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0097 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0098 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0099 : BasePool := (.node gPool2p115_pool115Part0097
    gPool2p115_pool115Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0100 : BasePool := (.node gPool2p115_pool115Part0096
    gPool2p115_pool115Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0101 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0102 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0103 : BasePool := (.node gPool2p115_pool115Part0101
    gPool2p115_pool115Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0104 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0105 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0106 : BasePool := (.node gPool2p115_pool115Part0104
    gPool2p115_pool115Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0107 : BasePool := (.node gPool2p115_pool115Part0103
    gPool2p115_pool115Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0108 : BasePool := (.node gPool2p115_pool115Part0100
    gPool2p115_pool115Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0109 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0110 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0111 : BasePool := (.node gPool2p115_pool115Part0109
    gPool2p115_pool115Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0112 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0113 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0114 : BasePool := (.node gPool2p115_pool115Part0112
    gPool2p115_pool115Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0115 : BasePool := (.node gPool2p115_pool115Part0111
    gPool2p115_pool115Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0116 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0117 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0118 : BasePool := (.node gPool2p115_pool115Part0116
    gPool2p115_pool115Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0119 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0120 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0121 : BasePool := (.node gPool2p115_pool115Part0119
    gPool2p115_pool115Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0122 : BasePool := (.node gPool2p115_pool115Part0118
    gPool2p115_pool115Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0123 : BasePool := (.node gPool2p115_pool115Part0115
    gPool2p115_pool115Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0124 : BasePool := (.node gPool2p115_pool115Part0108
    gPool2p115_pool115Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0125 : BasePool := (.node gPool2p115_pool115Part0093
    gPool2p115_pool115Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0126 : BasePool := (.node gPool2p115_pool115Part0062
    gPool2p115_pool115Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0127 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0128 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0129 : BasePool := (.node gPool2p115_pool115Part0127
    gPool2p115_pool115Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0130 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0131 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0132 : BasePool := (.node gPool2p115_pool115Part0130
    gPool2p115_pool115Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0133 : BasePool := (.node gPool2p115_pool115Part0129
    gPool2p115_pool115Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0134 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0135 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0136 : BasePool := (.node gPool2p115_pool115Part0134
    gPool2p115_pool115Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0137 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0138 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0139 : BasePool := (.node gPool2p115_pool115Part0137
    gPool2p115_pool115Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0140 : BasePool := (.node gPool2p115_pool115Part0136
    gPool2p115_pool115Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0141 : BasePool := (.node gPool2p115_pool115Part0133
    gPool2p115_pool115Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0142 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0143 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0144 : BasePool := (.node gPool2p115_pool115Part0142
    gPool2p115_pool115Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0145 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0146 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0147 : BasePool := (.node gPool2p115_pool115Part0145
    gPool2p115_pool115Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0148 : BasePool := (.node gPool2p115_pool115Part0144
    gPool2p115_pool115Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0149 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0150 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0151 : BasePool := (.node gPool2p115_pool115Part0149
    gPool2p115_pool115Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0152 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0153 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0154 : BasePool := (.node gPool2p115_pool115Part0152
    gPool2p115_pool115Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0155 : BasePool := (.node gPool2p115_pool115Part0151
    gPool2p115_pool115Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0156 : BasePool := (.node gPool2p115_pool115Part0148
    gPool2p115_pool115Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0157 : BasePool := (.node gPool2p115_pool115Part0141
    gPool2p115_pool115Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0158 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0159 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0160 : BasePool := (.node gPool2p115_pool115Part0158
    gPool2p115_pool115Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0161 : BasePool := (.leaf ⟨((-1955, -3910,
    -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0162 : BasePool := (.leaf ⟨((-1955, -3910,
    -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0163 : BasePool := (.node gPool2p115_pool115Part0161
    gPool2p115_pool115Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0164 : BasePool := (.node gPool2p115_pool115Part0160
    gPool2p115_pool115Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0165 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0166 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0167 : BasePool := (.node gPool2p115_pool115Part0165
    gPool2p115_pool115Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0168 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0169 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0170 : BasePool := (.node gPool2p115_pool115Part0168
    gPool2p115_pool115Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0171 : BasePool := (.node gPool2p115_pool115Part0167
    gPool2p115_pool115Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0172 : BasePool := (.node gPool2p115_pool115Part0164
    gPool2p115_pool115Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0173 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0174 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0175 : BasePool := (.node gPool2p115_pool115Part0173
    gPool2p115_pool115Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0176 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0177 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0178 : BasePool := (.node gPool2p115_pool115Part0176
    gPool2p115_pool115Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0179 : BasePool := (.node gPool2p115_pool115Part0175
    gPool2p115_pool115Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0180 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0181 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0182 : BasePool := (.node gPool2p115_pool115Part0180
    gPool2p115_pool115Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0183 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0184 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0185 : BasePool := (.node gPool2p115_pool115Part0183
    gPool2p115_pool115Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0186 : BasePool := (.node gPool2p115_pool115Part0182
    gPool2p115_pool115Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0187 : BasePool := (.node gPool2p115_pool115Part0179
    gPool2p115_pool115Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0188 : BasePool := (.node gPool2p115_pool115Part0172
    gPool2p115_pool115Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0189 : BasePool := (.node gPool2p115_pool115Part0157
    gPool2p115_pool115Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0190 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0191 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0192 : BasePool := (.node gPool2p115_pool115Part0190
    gPool2p115_pool115Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0193 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0194 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0195 : BasePool := (.node gPool2p115_pool115Part0193
    gPool2p115_pool115Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0196 : BasePool := (.node gPool2p115_pool115Part0192
    gPool2p115_pool115Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0197 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0198 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0199 : BasePool := (.node gPool2p115_pool115Part0197
    gPool2p115_pool115Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0200 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0201 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0202 : BasePool := (.node gPool2p115_pool115Part0200
    gPool2p115_pool115Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0203 : BasePool := (.node gPool2p115_pool115Part0199
    gPool2p115_pool115Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0204 : BasePool := (.node gPool2p115_pool115Part0196
    gPool2p115_pool115Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0205 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0206 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0207 : BasePool := (.node gPool2p115_pool115Part0205
    gPool2p115_pool115Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0208 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0209 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0210 : BasePool := (.node gPool2p115_pool115Part0208
    gPool2p115_pool115Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0211 : BasePool := (.node gPool2p115_pool115Part0207
    gPool2p115_pool115Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0212 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0213 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0214 : BasePool := (.node gPool2p115_pool115Part0212
    gPool2p115_pool115Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0215 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0216 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0217 : BasePool := (.node gPool2p115_pool115Part0215
    gPool2p115_pool115Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0218 : BasePool := (.node gPool2p115_pool115Part0214
    gPool2p115_pool115Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0219 : BasePool := (.node gPool2p115_pool115Part0211
    gPool2p115_pool115Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0220 : BasePool := (.node gPool2p115_pool115Part0204
    gPool2p115_pool115Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0221 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0222 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0223 : BasePool := (.node gPool2p115_pool115Part0221
    gPool2p115_pool115Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0224 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0225 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0226 : BasePool := (.node gPool2p115_pool115Part0224
    gPool2p115_pool115Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0227 : BasePool := (.node gPool2p115_pool115Part0223
    gPool2p115_pool115Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0228 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0229 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0230 : BasePool := (.node gPool2p115_pool115Part0228
    gPool2p115_pool115Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0231 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0232 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0233 : BasePool := (.node gPool2p115_pool115Part0231
    gPool2p115_pool115Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0234 : BasePool := (.node gPool2p115_pool115Part0230
    gPool2p115_pool115Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0235 : BasePool := (.node gPool2p115_pool115Part0227
    gPool2p115_pool115Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0236 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0237 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0238 : BasePool := (.node gPool2p115_pool115Part0236
    gPool2p115_pool115Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0239 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0240 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0241 : BasePool := (.node gPool2p115_pool115Part0239
    gPool2p115_pool115Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0242 : BasePool := (.node gPool2p115_pool115Part0238
    gPool2p115_pool115Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0243 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0244 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0245 : BasePool := (.node gPool2p115_pool115Part0243
    gPool2p115_pool115Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0246 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0247 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0248 : BasePool := (.node gPool2p115_pool115Part0246
    gPool2p115_pool115Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0249 : BasePool := (.node gPool2p115_pool115Part0245
    gPool2p115_pool115Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0250 : BasePool := (.node gPool2p115_pool115Part0242
    gPool2p115_pool115Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0251 : BasePool := (.node gPool2p115_pool115Part0235
    gPool2p115_pool115Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0252 : BasePool := (.node gPool2p115_pool115Part0220
    gPool2p115_pool115Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0253 : BasePool := (.node gPool2p115_pool115Part0189
    gPool2p115_pool115Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0254 : BasePool := (.node gPool2p115_pool115Part0126
    gPool2p115_pool115Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0255 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0256 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0257 : BasePool := (.node gPool2p115_pool115Part0255
    gPool2p115_pool115Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0258 : BasePool := (.leaf ⟨((-1955, -3910,
    -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0259 : BasePool := (.leaf ⟨((-1955, -3910,
    -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0260 : BasePool := (.node gPool2p115_pool115Part0258
    gPool2p115_pool115Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0261 : BasePool := (.node gPool2p115_pool115Part0257
    gPool2p115_pool115Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0262 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0263 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0264 : BasePool := (.node gPool2p115_pool115Part0262
    gPool2p115_pool115Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0265 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0266 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0267 : BasePool := (.node gPool2p115_pool115Part0265
    gPool2p115_pool115Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0268 : BasePool := (.node gPool2p115_pool115Part0264
    gPool2p115_pool115Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0269 : BasePool := (.node gPool2p115_pool115Part0261
    gPool2p115_pool115Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0270 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0271 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0272 : BasePool := (.node gPool2p115_pool115Part0270
    gPool2p115_pool115Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0273 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0274 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0275 : BasePool := (.node gPool2p115_pool115Part0273
    gPool2p115_pool115Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0276 : BasePool := (.node gPool2p115_pool115Part0272
    gPool2p115_pool115Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0277 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0278 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0279 : BasePool := (.node gPool2p115_pool115Part0277
    gPool2p115_pool115Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0280 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0281 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0282 : BasePool := (.node gPool2p115_pool115Part0280
    gPool2p115_pool115Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0283 : BasePool := (.node gPool2p115_pool115Part0279
    gPool2p115_pool115Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0284 : BasePool := (.node gPool2p115_pool115Part0276
    gPool2p115_pool115Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0285 : BasePool := (.node gPool2p115_pool115Part0269
    gPool2p115_pool115Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0286 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0287 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0288 : BasePool := (.node gPool2p115_pool115Part0286
    gPool2p115_pool115Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0289 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0290 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0291 : BasePool := (.node gPool2p115_pool115Part0289
    gPool2p115_pool115Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0292 : BasePool := (.node gPool2p115_pool115Part0288
    gPool2p115_pool115Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0293 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0294 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0295 : BasePool := (.node gPool2p115_pool115Part0293
    gPool2p115_pool115Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0296 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0297 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0298 : BasePool := (.node gPool2p115_pool115Part0296
    gPool2p115_pool115Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0299 : BasePool := (.node gPool2p115_pool115Part0295
    gPool2p115_pool115Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0300 : BasePool := (.node gPool2p115_pool115Part0292
    gPool2p115_pool115Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0301 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0302 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0303 : BasePool := (.node gPool2p115_pool115Part0301
    gPool2p115_pool115Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0304 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910),
    (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0305 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910),
    (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0306 : BasePool := (.node gPool2p115_pool115Part0304
    gPool2p115_pool115Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0307 : BasePool := (.node gPool2p115_pool115Part0303
    gPool2p115_pool115Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0308 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0309 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0310 : BasePool := (.node gPool2p115_pool115Part0308
    gPool2p115_pool115Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0311 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0312 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0313 : BasePool := (.node gPool2p115_pool115Part0311
    gPool2p115_pool115Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0314 : BasePool := (.node gPool2p115_pool115Part0310
    gPool2p115_pool115Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0315 : BasePool := (.node gPool2p115_pool115Part0307
    gPool2p115_pool115Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0316 : BasePool := (.node gPool2p115_pool115Part0300
    gPool2p115_pool115Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0317 : BasePool := (.node gPool2p115_pool115Part0285
    gPool2p115_pool115Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0318 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0319 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0320 : BasePool := (.node gPool2p115_pool115Part0318
    gPool2p115_pool115Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0321 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0322 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0323 : BasePool := (.node gPool2p115_pool115Part0321
    gPool2p115_pool115Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0324 : BasePool := (.node gPool2p115_pool115Part0320
    gPool2p115_pool115Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0325 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0326 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0327 : BasePool := (.node gPool2p115_pool115Part0325
    gPool2p115_pool115Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0328 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0329 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0330 : BasePool := (.node gPool2p115_pool115Part0328
    gPool2p115_pool115Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0331 : BasePool := (.node gPool2p115_pool115Part0327
    gPool2p115_pool115Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0332 : BasePool := (.node gPool2p115_pool115Part0324
    gPool2p115_pool115Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0333 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0334 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0335 : BasePool := (.node gPool2p115_pool115Part0333
    gPool2p115_pool115Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0336 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0337 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0338 : BasePool := (.node gPool2p115_pool115Part0336
    gPool2p115_pool115Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0339 : BasePool := (.node gPool2p115_pool115Part0335
    gPool2p115_pool115Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0340 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0341 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0342 : BasePool := (.node gPool2p115_pool115Part0340
    gPool2p115_pool115Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0343 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0344 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0345 : BasePool := (.node gPool2p115_pool115Part0343
    gPool2p115_pool115Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0346 : BasePool := (.node gPool2p115_pool115Part0342
    gPool2p115_pool115Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0347 : BasePool := (.node gPool2p115_pool115Part0339
    gPool2p115_pool115Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0348 : BasePool := (.node gPool2p115_pool115Part0332
    gPool2p115_pool115Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0349 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0350 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0351 : BasePool := (.node gPool2p115_pool115Part0349
    gPool2p115_pool115Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0352 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0353 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0354 : BasePool := (.node gPool2p115_pool115Part0352
    gPool2p115_pool115Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0355 : BasePool := (.node gPool2p115_pool115Part0351
    gPool2p115_pool115Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0356 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0357 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0358 : BasePool := (.node gPool2p115_pool115Part0356
    gPool2p115_pool115Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0359 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0360 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0361 : BasePool := (.node gPool2p115_pool115Part0359
    gPool2p115_pool115Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0362 : BasePool := (.node gPool2p115_pool115Part0358
    gPool2p115_pool115Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0363 : BasePool := (.node gPool2p115_pool115Part0355
    gPool2p115_pool115Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0364 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0365 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0366 : BasePool := (.node gPool2p115_pool115Part0364
    gPool2p115_pool115Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0367 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0368 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0369 : BasePool := (.node gPool2p115_pool115Part0367
    gPool2p115_pool115Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0370 : BasePool := (.node gPool2p115_pool115Part0366
    gPool2p115_pool115Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0371 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0372 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0373 : BasePool := (.node gPool2p115_pool115Part0371
    gPool2p115_pool115Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0374 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0375 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0376 : BasePool := (.node gPool2p115_pool115Part0374
    gPool2p115_pool115Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0377 : BasePool := (.node gPool2p115_pool115Part0373
    gPool2p115_pool115Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0378 : BasePool := (.node gPool2p115_pool115Part0370
    gPool2p115_pool115Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0379 : BasePool := (.node gPool2p115_pool115Part0363
    gPool2p115_pool115Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0380 : BasePool := (.node gPool2p115_pool115Part0348
    gPool2p115_pool115Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0381 : BasePool := (.node gPool2p115_pool115Part0317
    gPool2p115_pool115Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0382 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0383 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0384 : BasePool := (.node gPool2p115_pool115Part0382
    gPool2p115_pool115Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0385 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0386 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0387 : BasePool := (.node gPool2p115_pool115Part0385
    gPool2p115_pool115Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0388 : BasePool := (.node gPool2p115_pool115Part0384
    gPool2p115_pool115Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0389 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0390 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0391 : BasePool := (.node gPool2p115_pool115Part0389
    gPool2p115_pool115Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0392 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0393 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0394 : BasePool := (.node gPool2p115_pool115Part0392
    gPool2p115_pool115Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0395 : BasePool := (.node gPool2p115_pool115Part0391
    gPool2p115_pool115Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0396 : BasePool := (.node gPool2p115_pool115Part0388
    gPool2p115_pool115Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0397 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0398 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0399 : BasePool := (.node gPool2p115_pool115Part0397
    gPool2p115_pool115Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0400 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0401 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0402 : BasePool := (.node gPool2p115_pool115Part0400
    gPool2p115_pool115Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0403 : BasePool := (.node gPool2p115_pool115Part0399
    gPool2p115_pool115Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0404 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0405 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0406 : BasePool := (.node gPool2p115_pool115Part0404
    gPool2p115_pool115Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0407 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0408 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0409 : BasePool := (.node gPool2p115_pool115Part0407
    gPool2p115_pool115Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0410 : BasePool := (.node gPool2p115_pool115Part0406
    gPool2p115_pool115Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0411 : BasePool := (.node gPool2p115_pool115Part0403
    gPool2p115_pool115Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0412 : BasePool := (.node gPool2p115_pool115Part0396
    gPool2p115_pool115Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0413 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0414 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0415 : BasePool := (.node gPool2p115_pool115Part0413
    gPool2p115_pool115Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0416 : BasePool := (.leaf ⟨((-1955, -3910,
    -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0417 : BasePool := (.leaf ⟨((-1955, -3910,
    -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0418 : BasePool := (.node gPool2p115_pool115Part0416
    gPool2p115_pool115Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0419 : BasePool := (.node gPool2p115_pool115Part0415
    gPool2p115_pool115Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0420 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0421 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0422 : BasePool := (.node gPool2p115_pool115Part0420
    gPool2p115_pool115Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0423 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0424 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0425 : BasePool := (.node gPool2p115_pool115Part0423
    gPool2p115_pool115Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0426 : BasePool := (.node gPool2p115_pool115Part0422
    gPool2p115_pool115Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0427 : BasePool := (.node gPool2p115_pool115Part0419
    gPool2p115_pool115Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0428 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0429 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0430 : BasePool := (.node gPool2p115_pool115Part0428
    gPool2p115_pool115Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0431 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0432 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0433 : BasePool := (.node gPool2p115_pool115Part0431
    gPool2p115_pool115Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0434 : BasePool := (.node gPool2p115_pool115Part0430
    gPool2p115_pool115Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0435 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0436 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0437 : BasePool := (.node gPool2p115_pool115Part0435
    gPool2p115_pool115Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0438 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0439 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0440 : BasePool := (.node gPool2p115_pool115Part0438
    gPool2p115_pool115Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0441 : BasePool := (.node gPool2p115_pool115Part0437
    gPool2p115_pool115Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0442 : BasePool := (.node gPool2p115_pool115Part0434
    gPool2p115_pool115Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0443 : BasePool := (.node gPool2p115_pool115Part0427
    gPool2p115_pool115Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0444 : BasePool := (.node gPool2p115_pool115Part0412
    gPool2p115_pool115Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0445 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0446 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0447 : BasePool := (.node gPool2p115_pool115Part0445
    gPool2p115_pool115Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0448 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0449 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0450 : BasePool := (.node gPool2p115_pool115Part0448
    gPool2p115_pool115Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0451 : BasePool := (.node gPool2p115_pool115Part0447
    gPool2p115_pool115Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0452 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0453 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0454 : BasePool := (.node gPool2p115_pool115Part0452
    gPool2p115_pool115Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0455 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0456 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0457 : BasePool := (.node gPool2p115_pool115Part0455
    gPool2p115_pool115Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0458 : BasePool := (.node gPool2p115_pool115Part0454
    gPool2p115_pool115Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0459 : BasePool := (.node gPool2p115_pool115Part0451
    gPool2p115_pool115Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0460 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0461 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0462 : BasePool := (.node gPool2p115_pool115Part0460
    gPool2p115_pool115Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0463 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0464 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0465 : BasePool := (.node gPool2p115_pool115Part0463
    gPool2p115_pool115Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0466 : BasePool := (.node gPool2p115_pool115Part0462
    gPool2p115_pool115Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0467 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0468 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0469 : BasePool := (.node gPool2p115_pool115Part0467
    gPool2p115_pool115Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0470 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0471 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0472 : BasePool := (.node gPool2p115_pool115Part0470
    gPool2p115_pool115Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0473 : BasePool := (.node gPool2p115_pool115Part0469
    gPool2p115_pool115Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0474 : BasePool := (.node gPool2p115_pool115Part0466
    gPool2p115_pool115Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0475 : BasePool := (.node gPool2p115_pool115Part0459
    gPool2p115_pool115Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0476 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0477 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910,
    -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0478 : BasePool := (.node gPool2p115_pool115Part0476
    gPool2p115_pool115Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0479 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0480 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910,
    3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0481 : BasePool := (.node gPool2p115_pool115Part0479
    gPool2p115_pool115Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0482 : BasePool := (.node gPool2p115_pool115Part0478
    gPool2p115_pool115Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0483 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0484 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955,
    3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0485 : BasePool := (.node gPool2p115_pool115Part0483
    gPool2p115_pool115Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0486 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0487 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0488 : BasePool := (.node gPool2p115_pool115Part0486
    gPool2p115_pool115Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0489 : BasePool := (.node gPool2p115_pool115Part0485
    gPool2p115_pool115Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0490 : BasePool := (.node gPool2p115_pool115Part0482
    gPool2p115_pool115Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0491 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0492 : BasePool := (.leaf ⟨((-1955,
    -3910, -3910), (-3910, -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0493 : BasePool := (.node gPool2p115_pool115Part0491
    gPool2p115_pool115Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0494 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0495 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0496 : BasePool := (.node gPool2p115_pool115Part0494
    gPool2p115_pool115Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0497 : BasePool := (.node gPool2p115_pool115Part0493
    gPool2p115_pool115Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0498 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0499 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0500 : BasePool := (.node gPool2p115_pool115Part0498
    gPool2p115_pool115Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0501 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0502 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-3910,
    -1955, 3910), (-3910, 3910, -1955)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0503 : BasePool := (.node gPool2p115_pool115Part0501
    gPool2p115_pool115Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0504 : BasePool := (.node gPool2p115_pool115Part0500
    gPool2p115_pool115Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0505 : BasePool := (.node gPool2p115_pool115Part0497
    gPool2p115_pool115Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0506 : BasePool := (.node gPool2p115_pool115Part0490
    gPool2p115_pool115Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0507 : BasePool := (.node gPool2p115_pool115Part0475
    gPool2p115_pool115Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0508 : BasePool := (.node gPool2p115_pool115Part0444
    gPool2p115_pool115Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0509 : BasePool := (.node gPool2p115_pool115Part0381
    gPool2p115_pool115Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p115_pool115Part0510 : BasePool := (.node gPool2p115_pool115Part0254
    gPool2p115_pool115Part0509)

/-- Generated certificate root. -/
noncomputable def pool115 : BasePool := gPool2p115_pool115Part0510

theorem pool115_ok : poolValid 17 23 dirs17 dirs23 pool115 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
