/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers6 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite


/-- Four-prime pruning layer `L4` for the quad layers6layer4 case. -/
noncomputable def layer6_4_part_0000 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0001 : QuadLayer := (.leaf (sunMask%
    ["1z592/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0002 : QuadLayer := (.node layer6_4_part_0000 layer6_4_part_0001)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0003 : QuadLayer := (.leaf (sunMask% ["4z1441/2z9315/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0004 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0005 : QuadLayer := (.node layer6_4_part_0003 layer6_4_part_0004)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0006 : QuadLayer := (.node layer6_4_part_0002 layer6_4_part_0005)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0007 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0008 : QuadLayer := (.leaf (sunMask% ["2z2246/1z592/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0009 : QuadLayer := (.node layer6_4_part_0007 layer6_4_part_0008)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0010 : QuadLayer := (.leaf (sunMask% ["1z13876/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0011 : QuadLayer := (.leaf (sunMask% ["1z13876/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0012 : QuadLayer := (.node layer6_4_part_0010 layer6_4_part_0011)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0013 : QuadLayer := (.node layer6_4_part_0009 layer6_4_part_0012)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0014 : QuadLayer := (.node layer6_4_part_0006 layer6_4_part_0013)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0015 : QuadLayer := (.leaf (sunMask% ["4z18667/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0016 : QuadLayer := (.leaf (sunMask% ["4z18667/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0017 : QuadLayer := (.node layer6_4_part_0015 layer6_4_part_0016)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0018 : QuadLayer := (.leaf (sunMask% ["2z1498/4z111/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0019 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0020 : QuadLayer := (.node layer6_4_part_0018 layer6_4_part_0019)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0021 : QuadLayer := (.node layer6_4_part_0017 layer6_4_part_0020)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0022 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0023 : QuadLayer := (.leaf (sunMask% ["8z1376/2z8583/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0024 : QuadLayer := (.node layer6_4_part_0022 layer6_4_part_0023)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0025 : QuadLayer := (.leaf (sunMask%
    ["2z1610/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0026 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0027 : QuadLayer := (.node layer6_4_part_0025 layer6_4_part_0026)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0028 : QuadLayer := (.node layer6_4_part_0024 layer6_4_part_0027)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0029 : QuadLayer := (.node layer6_4_part_0021 layer6_4_part_0028)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0030 : QuadLayer := (.node layer6_4_part_0014 layer6_4_part_0029)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0031 : QuadLayer := (.leaf (sunMask%
    ["4z5942/4z75/1z12648/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0032 : QuadLayer := (.leaf (sunMask% ["4z6018/1z5710/8z6937/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0033 : QuadLayer := (.node layer6_4_part_0031 layer6_4_part_0032)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0034 : QuadLayer := (.leaf (sunMask% ["1z5781/1z1156/8z6937/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0035 : QuadLayer := (.leaf (sunMask% ["1z1151/4z4629/1z8094/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0036 : QuadLayer := (.node layer6_4_part_0034 layer6_4_part_0035)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0037 : QuadLayer := (.node layer6_4_part_0033 layer6_4_part_0036)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0038 : QuadLayer := (.leaf (sunMask% ["8z1810/1z12648/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0039 : QuadLayer := (.leaf (sunMask% ["2z155/1z6558/2z6089/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0040 : QuadLayer := (.node layer6_4_part_0038 layer6_4_part_0039)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0041 : QuadLayer := (.leaf (sunMask% ["2z4709/1z4180/1z3913/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0042 : QuadLayer := (.leaf (sunMask% ["4z12238/1z8094/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0043 : QuadLayer := (.node layer6_4_part_0041 layer6_4_part_0042)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0044 : QuadLayer := (.node layer6_4_part_0040 layer6_4_part_0043)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0045 : QuadLayer := (.node layer6_4_part_0037 layer6_4_part_0044)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0046 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0047 : QuadLayer := (.leaf (sunMask% ["8z7309/4z4551/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0048 : QuadLayer := (.node layer6_4_part_0046 layer6_4_part_0047)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0049 : QuadLayer := (.leaf (sunMask% ["8z5898/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0050 : QuadLayer := (.leaf (sunMask% ["400000002z4266/8z11861/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0051 : QuadLayer := (.node layer6_4_part_0049 layer6_4_part_0050)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0052 : QuadLayer := (.node layer6_4_part_0048 layer6_4_part_0051)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0053 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0054 : QuadLayer := (.leaf (sunMask% ["1z5911/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0055 : QuadLayer := (.node layer6_4_part_0053 layer6_4_part_0054)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0056 : QuadLayer := (.leaf (sunMask% ["4z11016/4z5735/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0057 : QuadLayer := (.leaf (sunMask% ["4z623/az16128/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0058 : QuadLayer := (.node layer6_4_part_0056 layer6_4_part_0057)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0059 : QuadLayer := (.node layer6_4_part_0055 layer6_4_part_0058)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0060 : QuadLayer := (.node layer6_4_part_0052 layer6_4_part_0059)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0061 : QuadLayer := (.node layer6_4_part_0045 layer6_4_part_0060)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0062 : QuadLayer := (.node layer6_4_part_0030 layer6_4_part_0061)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0063 : QuadLayer := (.leaf (sunMask%
    ["1000000008z2846/1z15456/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0064 : QuadLayer := (.leaf (sunMask% ["1z11460/4z3995/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0065 : QuadLayer := (.node layer6_4_part_0063 layer6_4_part_0064)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0066 : QuadLayer := (.leaf (sunMask% ["4z5892/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0067 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0068 : QuadLayer := (.node layer6_4_part_0066 layer6_4_part_0067)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0069 : QuadLayer := (.node layer6_4_part_0065 layer6_4_part_0068)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0070 : QuadLayer := (.leaf (sunMask% ["14z10791/2z7519/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0071 : QuadLayer := (.leaf (sunMask% ["2z5903/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0072 : QuadLayer := (.node layer6_4_part_0070 layer6_4_part_0071)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0073 : QuadLayer := (.leaf (sunMask% ["2z2314/1z5204/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0074 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0075 : QuadLayer := (.node layer6_4_part_0073 layer6_4_part_0074)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0076 : QuadLayer := (.node layer6_4_part_0072 layer6_4_part_0075)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0077 : QuadLayer := (.node layer6_4_part_0069 layer6_4_part_0076)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0078 : QuadLayer := (.leaf (sunMask% ["1z305/2z6527/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0079 : QuadLayer := (.leaf (sunMask%
    ["8z6536/4z5324/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0080 : QuadLayer := (.node layer6_4_part_0078 layer6_4_part_0079)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0081 : QuadLayer := (.leaf (sunMask% ["2z3062/2z4456/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0082 : QuadLayer := (.leaf (sunMask%
    ["8z121/2z10747/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0083 : QuadLayer := (.node layer6_4_part_0081 layer6_4_part_0082)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0084 : QuadLayer := (.node layer6_4_part_0080 layer6_4_part_0083)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0085 : QuadLayer := (.leaf (sunMask% ["4z191/1z13707/8z1748/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0086 : QuadLayer := (.leaf (sunMask% ["1z10354/2z5101/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0087 : QuadLayer := (.node layer6_4_part_0085 layer6_4_part_0086)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0088 : QuadLayer := (.leaf (sunMask% ["4z12086/4z4665/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0089 : QuadLayer := (.leaf (sunMask% ["4z17/2z14985/8z1748/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0090 : QuadLayer := (.node layer6_4_part_0088 layer6_4_part_0089)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0091 : QuadLayer := (.node layer6_4_part_0087 layer6_4_part_0090)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0092 : QuadLayer := (.node layer6_4_part_0084 layer6_4_part_0091)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0093 : QuadLayer := (.node layer6_4_part_0077 layer6_4_part_0092)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0094 : QuadLayer := (.leaf (sunMask%
    ["8z3758/4z14967/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0095 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0096 : QuadLayer := (.node layer6_4_part_0094 layer6_4_part_0095)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0097 : QuadLayer := (.leaf (sunMask%
    ["2z12442/1z759/2z1958/2z63/4z1239/8z1701/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0098 : QuadLayer := (.leaf (sunMask% ["4z6584/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0099 : QuadLayer := (.node layer6_4_part_0097 layer6_4_part_0098)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0100 : QuadLayer := (.node layer6_4_part_0096 layer6_4_part_0099)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0101 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0102 : QuadLayer := (.leaf (sunMask% ["2z4909/4z11254/8z3537/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0103 : QuadLayer := (.node layer6_4_part_0101 layer6_4_part_0102)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0104 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0105 : QuadLayer := (.leaf (sunMask% ["4z1764/2z5381/1z5181/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0106 : QuadLayer := (.node layer6_4_part_0104 layer6_4_part_0105)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0107 : QuadLayer := (.node layer6_4_part_0103 layer6_4_part_0106)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0108 : QuadLayer := (.node layer6_4_part_0100 layer6_4_part_0107)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0109 : QuadLayer := (.leaf (sunMask% ["8z16212/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0110 : QuadLayer := (.leaf (sunMask% ["2z1615/1z9422/8z8663/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0111 : QuadLayer := (.node layer6_4_part_0109 layer6_4_part_0110)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0112 : QuadLayer := (.leaf (sunMask% ["2z18167/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0113 : QuadLayer := (.leaf (sunMask% ["1z624/8z5132/4z12328/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0114 : QuadLayer := (.node layer6_4_part_0112 layer6_4_part_0113)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0115 : QuadLayer := (.node layer6_4_part_0111 layer6_4_part_0114)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0116 : QuadLayer := (.leaf (sunMask%
    ["8z12454/2z544/2z1520/1z1632/4z48/8000000000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0117 : QuadLayer := (.leaf (sunMask% ["4z4312/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0118 : QuadLayer := (.node layer6_4_part_0116 layer6_4_part_0117)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0119 : QuadLayer := (.leaf (sunMask% ["4z1485/4z10738/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0120 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0121 : QuadLayer := (.node layer6_4_part_0119 layer6_4_part_0120)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0122 : QuadLayer := (.node layer6_4_part_0118 layer6_4_part_0121)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0123 : QuadLayer := (.node layer6_4_part_0115 layer6_4_part_0122)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0124 : QuadLayer := (.node layer6_4_part_0108 layer6_4_part_0123)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0125 : QuadLayer := (.node layer6_4_part_0093 layer6_4_part_0124)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0126 : QuadLayer := (.node layer6_4_part_0062 layer6_4_part_0125)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0127 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0128 : QuadLayer := (.leaf (sunMask% ["4z5652/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0129 : QuadLayer := (.node layer6_4_part_0127 layer6_4_part_0128)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0130 : QuadLayer := (.leaf (sunMask%
    ["1z9466/8z5519/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0131 : QuadLayer := (.leaf (sunMask%
    ["1z8158/8z649/2z995/1z5181/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0132 : QuadLayer := (.node layer6_4_part_0130 layer6_4_part_0131)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0133 : QuadLayer := (.node layer6_4_part_0129 layer6_4_part_0132)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0134 : QuadLayer := (.leaf (sunMask% ["2z7298/2z3421/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0135 : QuadLayer := (.leaf (sunMask%
    ["2z5980/1z664/8z536/8z3537/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0136 : QuadLayer := (.node layer6_4_part_0134 layer6_4_part_0135)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0137 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0138 : QuadLayer := (.leaf (sunMask% ["8z3142/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0139 : QuadLayer := (.node layer6_4_part_0137 layer6_4_part_0138)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0140 : QuadLayer := (.node layer6_4_part_0136 layer6_4_part_0139)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0141 : QuadLayer := (.node layer6_4_part_0133 layer6_4_part_0140)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0142 : QuadLayer := (.leaf (sunMask%
    ["1z781/2z3764/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0143 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0144 : QuadLayer := (.node layer6_4_part_0142 layer6_4_part_0143)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0145 : QuadLayer := (.leaf (sunMask% ["8z19149/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0146 : QuadLayer := (.leaf (sunMask%
    ["400000002z2464/2z3764/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0147 : QuadLayer := (.node layer6_4_part_0145 layer6_4_part_0146)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0148 : QuadLayer := (.node layer6_4_part_0144 layer6_4_part_0147)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0149 : QuadLayer := (.leaf (sunMask% ["8z14194/8z847/2z3764/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0150 : QuadLayer := (.leaf (sunMask%
    ["8z14194/8z279/8z2310/2z2021/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0151 : QuadLayer := (.node layer6_4_part_0149 layer6_4_part_0150)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0152 : QuadLayer := (.leaf (sunMask% ["4z1833/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0153 : QuadLayer := (.leaf (sunMask% ["2z3764/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0154 : QuadLayer := (.node layer6_4_part_0152 layer6_4_part_0153)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0155 : QuadLayer := (.node layer6_4_part_0151 layer6_4_part_0154)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0156 : QuadLayer := (.node layer6_4_part_0148 layer6_4_part_0155)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0157 : QuadLayer := (.node layer6_4_part_0141 layer6_4_part_0156)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0158 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0159 : QuadLayer := (.leaf (sunMask%
    ["8z2310/2z2021/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0160 : QuadLayer := (.node layer6_4_part_0158 layer6_4_part_0159)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0161 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0162 : QuadLayer := (.leaf (sunMask% ["2z7906/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0163 : QuadLayer := (.node layer6_4_part_0161 layer6_4_part_0162)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0164 : QuadLayer := (.node layer6_4_part_0160 layer6_4_part_0163)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0165 : QuadLayer := (.leaf (sunMask% ["8z18807/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0166 : QuadLayer := (.leaf (sunMask% ["8z18807/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0167 : QuadLayer := (.node layer6_4_part_0165 layer6_4_part_0166)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0168 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0169 : QuadLayer := (.leaf (sunMask% ["4z6237/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0170 : QuadLayer := (.node layer6_4_part_0168 layer6_4_part_0169)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0171 : QuadLayer := (.node layer6_4_part_0167 layer6_4_part_0170)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0172 : QuadLayer := (.node layer6_4_part_0164 layer6_4_part_0171)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0173 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0174 : QuadLayer := (.leaf (sunMask%
    ["1z6234/4z1090/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0175 : QuadLayer := (.node layer6_4_part_0173 layer6_4_part_0174)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0176 : QuadLayer := (.leaf (sunMask% ["4z7492/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0177 : QuadLayer := (.leaf (sunMask%
    ["1z10176/2z6815/4z1090/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0178 : QuadLayer := (.node layer6_4_part_0176 layer6_4_part_0177)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0179 : QuadLayer := (.node layer6_4_part_0175 layer6_4_part_0178)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0180 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0181 : QuadLayer := (.leaf (sunMask% ["4z8674/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0182 : QuadLayer := (.node layer6_4_part_0180 layer6_4_part_0181)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0183 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0184 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0185 : QuadLayer := (.node layer6_4_part_0183 layer6_4_part_0184)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0186 : QuadLayer := (.node layer6_4_part_0182 layer6_4_part_0185)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0187 : QuadLayer := (.node layer6_4_part_0179 layer6_4_part_0186)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0188 : QuadLayer := (.node layer6_4_part_0172 layer6_4_part_0187)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0189 : QuadLayer := (.node layer6_4_part_0157 layer6_4_part_0188)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0190 : QuadLayer := (.leaf (sunMask%
    ["2z2136/8z6523/8z11314/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0191 : QuadLayer := (.leaf (sunMask% ["1z6682/8z499/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0192 : QuadLayer := (.node layer6_4_part_0190 layer6_4_part_0191)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0193 : QuadLayer := (.leaf (sunMask%
    ["1z15580/8z4995/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0194 : QuadLayer := (.leaf (sunMask% ["8z19757/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0195 : QuadLayer := (.node layer6_4_part_0193 layer6_4_part_0194)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0196 : QuadLayer := (.node layer6_4_part_0192 layer6_4_part_0195)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0197 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0198 : QuadLayer := (.leaf (sunMask% ["2z3113/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0199 : QuadLayer := (.node layer6_4_part_0197 layer6_4_part_0198)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0200 : QuadLayer := (.leaf (sunMask% ["2z3113/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0201 : QuadLayer := (.leaf (sunMask%
    ["2z2523/4z17510/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0202 : QuadLayer := (.node layer6_4_part_0200 layer6_4_part_0201)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0203 : QuadLayer := (.node layer6_4_part_0199 layer6_4_part_0202)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0204 : QuadLayer := (.node layer6_4_part_0196 layer6_4_part_0203)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0205 : QuadLayer := (.leaf (sunMask%
    ["8z1086/2z5408/8z107/1z357/4z5622/1z44/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0206 : QuadLayer := (.leaf (sunMask% ["10002z25/1z6025/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0207 : QuadLayer := (.node layer6_4_part_0205 layer6_4_part_0206)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0208 : QuadLayer := (.leaf (sunMask%
    ["1z7917/8z28/8z1057/4z108/4z5436/1z5980/1z44/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0209 : QuadLayer := (.leaf (sunMask%
    ["1z869/1z89/10002z14/2z217/8z5447/4z3033/2z108/4z216/1z5437/4z216/1z217/4z152/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0210 : QuadLayer := (.node layer6_4_part_0208 layer6_4_part_0209)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0211 : QuadLayer := (.node layer6_4_part_0207 layer6_4_part_0210)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0212 : QuadLayer := (.leaf (sunMask% ["4z5667/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0213 : QuadLayer := (.leaf (sunMask%
    ["1z622/8z9877/1z2346/2z3113/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0214 : QuadLayer := (.node layer6_4_part_0212 layer6_4_part_0213)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0215 : QuadLayer := (.leaf (sunMask%
    ["1z5405/4z5559/8z1881/2z3113/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0216 : QuadLayer := (.leaf (sunMask%
    ["2z12571/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0217 : QuadLayer := (.node layer6_4_part_0215 layer6_4_part_0216)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0218 : QuadLayer := (.node layer6_4_part_0214 layer6_4_part_0217)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0219 : QuadLayer := (.node layer6_4_part_0211 layer6_4_part_0218)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0220 : QuadLayer := (.node layer6_4_part_0204 layer6_4_part_0219)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0221 : QuadLayer := (.leaf (sunMask% ["1z4550/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0222 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0223 : QuadLayer := (.node layer6_4_part_0221 layer6_4_part_0222)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0224 : QuadLayer := (.leaf (sunMask% ["4z10555/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0225 : QuadLayer := (.leaf (sunMask% ["2z10150/8z2420/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0226 : QuadLayer := (.node layer6_4_part_0224 layer6_4_part_0225)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0227 : QuadLayer := (.node layer6_4_part_0223 layer6_4_part_0226)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0228 : QuadLayer := (.leaf (sunMask% ["8z7228/8z6524/8z4924/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0229 : QuadLayer := (.leaf (sunMask% ["8z9877/1z5460/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0230 : QuadLayer := (.node layer6_4_part_0228 layer6_4_part_0229)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0231 : QuadLayer := (.leaf (sunMask% ["8z13753/8z4841/4z82/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0232 : QuadLayer := (.leaf (sunMask% ["2z10648/4z9385/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0233 : QuadLayer := (.node layer6_4_part_0231 layer6_4_part_0232)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0234 : QuadLayer := (.node layer6_4_part_0230 layer6_4_part_0233)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0235 : QuadLayer := (.node layer6_4_part_0227 layer6_4_part_0234)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0236 : QuadLayer := (.leaf (sunMask% ["8z2253/4z3652/8z1965/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0237 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0238 : QuadLayer := (.node layer6_4_part_0236 layer6_4_part_0237)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0239 : QuadLayer := (.leaf (sunMask% ["2z295/8z7872/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0240 : QuadLayer := (.leaf (sunMask% ["2z7332/8z10/1z824/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0241 : QuadLayer := (.node layer6_4_part_0239 layer6_4_part_0240)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0242 : QuadLayer := (.node layer6_4_part_0238 layer6_4_part_0241)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0243 : QuadLayer := (.leaf (sunMask% ["4z10852/8z2331/8z1965/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0244 : QuadLayer := (.leaf (sunMask% ["2z732/4z15150/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0245 : QuadLayer := (.node layer6_4_part_0243 layer6_4_part_0244)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0246 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0247 : QuadLayer := (.leaf (sunMask% ["2z15058/1000008z818/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0248 : QuadLayer := (.node layer6_4_part_0246 layer6_4_part_0247)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0249 : QuadLayer := (.node layer6_4_part_0245 layer6_4_part_0248)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0250 : QuadLayer := (.node layer6_4_part_0242 layer6_4_part_0249)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0251 : QuadLayer := (.node layer6_4_part_0235 layer6_4_part_0250)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0252 : QuadLayer := (.node layer6_4_part_0220 layer6_4_part_0251)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0253 : QuadLayer := (.node layer6_4_part_0189 layer6_4_part_0252)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0254 : QuadLayer := (.node layer6_4_part_0126 layer6_4_part_0253)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0255 : QuadLayer := (.leaf (sunMask% ["2z15456/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0256 : QuadLayer := (.leaf (sunMask% ["2z15883/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0257 : QuadLayer := (.node layer6_4_part_0255 layer6_4_part_0256)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0258 : QuadLayer := (.leaf (sunMask% ["1z4160/2z3986/1z11351/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0259 : QuadLayer := (.leaf (sunMask% ["4z3865/2z544/2z15338/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0260 : QuadLayer := (.node layer6_4_part_0258 layer6_4_part_0259)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0261 : QuadLayer := (.node layer6_4_part_0257 layer6_4_part_0260)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0262 : QuadLayer := (.leaf (sunMask% ["1z7513/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0263 : QuadLayer := (.leaf (sunMask% ["8z9575/1z2847/8z7940/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0264 : QuadLayer := (.node layer6_4_part_0262 layer6_4_part_0263)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0265 : QuadLayer := (.leaf (sunMask% ["2z8168/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0266 : QuadLayer := (.leaf (sunMask% ["1z2789/2z227/8z7940/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0267 : QuadLayer := (.node layer6_4_part_0265 layer6_4_part_0266)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0268 : QuadLayer := (.node layer6_4_part_0264 layer6_4_part_0267)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0269 : QuadLayer := (.node layer6_4_part_0261 layer6_4_part_0268)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0270 : QuadLayer := (.leaf (sunMask% ["4z5618/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0271 : QuadLayer := (.leaf (sunMask% ["2z7957/1z10788/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0272 : QuadLayer := (.node layer6_4_part_0270 layer6_4_part_0271)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0273 : QuadLayer := (.leaf (sunMask% ["1z8715/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0274 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0275 : QuadLayer := (.node layer6_4_part_0273 layer6_4_part_0274)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0276 : QuadLayer := (.node layer6_4_part_0272 layer6_4_part_0275)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0277 : QuadLayer := (.leaf (sunMask% ["8z4297/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0278 : QuadLayer := (.leaf (sunMask% ["1z13061/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0279 : QuadLayer := (.node layer6_4_part_0277 layer6_4_part_0278)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0280 : QuadLayer := (.leaf (sunMask% ["1z9137/1z10361/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0281 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0282 : QuadLayer := (.node layer6_4_part_0280 layer6_4_part_0281)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0283 : QuadLayer := (.node layer6_4_part_0279 layer6_4_part_0282)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0284 : QuadLayer := (.node layer6_4_part_0276 layer6_4_part_0283)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0285 : QuadLayer := (.node layer6_4_part_0269 layer6_4_part_0284)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0286 : QuadLayer := (.leaf (sunMask%
    ["1z2171/8z2156/8z9881/1z554/8z5516/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0287 : QuadLayer := (.leaf (sunMask% ["4z15708/4z3133/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0288 : QuadLayer := (.node layer6_4_part_0286 layer6_4_part_0287)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0289 : QuadLayer := (.leaf (sunMask% ["4z17/8z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0290 : QuadLayer := (.leaf (sunMask% ["2z5191/1z5672/8z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0291 : QuadLayer := (.node layer6_4_part_0289 layer6_4_part_0290)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0292 : QuadLayer := (.node layer6_4_part_0288 layer6_4_part_0291)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0293 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0294 : QuadLayer := (.leaf (sunMask% ["4z4478/4z14363/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0295 : QuadLayer := (.node layer6_4_part_0293 layer6_4_part_0294)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0296 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0297 : QuadLayer := (.leaf (sunMask% ["4z2474/8z11888/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0298 : QuadLayer := (.node layer6_4_part_0296 layer6_4_part_0297)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0299 : QuadLayer := (.node layer6_4_part_0295 layer6_4_part_0298)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0300 : QuadLayer := (.node layer6_4_part_0292 layer6_4_part_0299)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0301 : QuadLayer := (.leaf (sunMask%
    ["2z12484/8z4999/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0302 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0303 : QuadLayer := (.node layer6_4_part_0301 layer6_4_part_0302)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0304 : QuadLayer := (.leaf (sunMask% ["1z1452/8z11918/4z416/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0305 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0306 : QuadLayer := (.node layer6_4_part_0304 layer6_4_part_0305)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0307 : QuadLayer := (.node layer6_4_part_0303 layer6_4_part_0306)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0308 : QuadLayer := (.leaf (sunMask% ["800000004z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0309 : QuadLayer := (.leaf (sunMask%
    ["8z11980/4z2384/8z2236/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0310 : QuadLayer := (.node layer6_4_part_0308 layer6_4_part_0309)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0311 : QuadLayer := (.leaf (sunMask%
    ["8z2193/1z7289/2z6210/4z1182/2z3438/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0312 : QuadLayer := (.leaf (sunMask% ["8z6289/8z5598/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0313 : QuadLayer := (.node layer6_4_part_0311 layer6_4_part_0312)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0314 : QuadLayer := (.node layer6_4_part_0310 layer6_4_part_0313)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0315 : QuadLayer := (.node layer6_4_part_0307 layer6_4_part_0314)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0316 : QuadLayer := (.node layer6_4_part_0300 layer6_4_part_0315)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0317 : QuadLayer := (.node layer6_4_part_0285 layer6_4_part_0316)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0318 : QuadLayer := (.leaf (sunMask% ["1z6071/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0319 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0320 : QuadLayer := (.node layer6_4_part_0318 layer6_4_part_0319)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0321 : QuadLayer := (.leaf (sunMask% ["1z13788/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0322 : QuadLayer := (.leaf (sunMask% ["1z6071/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0323 : QuadLayer := (.node layer6_4_part_0321 layer6_4_part_0322)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0324 : QuadLayer := (.node layer6_4_part_0320 layer6_4_part_0323)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0325 : QuadLayer := (.leaf (sunMask%
    ["8z7228/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0326 : QuadLayer := (.leaf (sunMask% ["4z4621/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0327 : QuadLayer := (.node layer6_4_part_0325 layer6_4_part_0326)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0328 : QuadLayer := (.leaf (sunMask% ["4z4621/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0329 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0330 : QuadLayer := (.node layer6_4_part_0328 layer6_4_part_0329)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0331 : QuadLayer := (.node layer6_4_part_0327 layer6_4_part_0330)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0332 : QuadLayer := (.node layer6_4_part_0324 layer6_4_part_0331)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0333 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0334 : QuadLayer := (.leaf (sunMask% ["4z7381/8z243/8z12649/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0335 : QuadLayer := (.node layer6_4_part_0333 layer6_4_part_0334)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0336 : QuadLayer := (.leaf (sunMask% ["8z6029/4z6619/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0337 : QuadLayer := (.leaf (sunMask% ["4z20/1z4195/4z6619/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0338 : QuadLayer := (.node layer6_4_part_0336 layer6_4_part_0337)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0339 : QuadLayer := (.node layer6_4_part_0335 layer6_4_part_0338)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0340 : QuadLayer := (.leaf (sunMask% ["2z13143/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0341 : QuadLayer := (.leaf (sunMask% ["1z18193/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0342 : QuadLayer := (.node layer6_4_part_0340 layer6_4_part_0341)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0343 : QuadLayer := (.leaf (sunMask%
    ["1z1837/4z585/2z2625/2z2026/1z1075/8z2129/8z923/8z366/4z6619/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0344 : QuadLayer := (.leaf (sunMask%
    ["4z6619/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0345 : QuadLayer := (.node layer6_4_part_0343 layer6_4_part_0344)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0346 : QuadLayer := (.node layer6_4_part_0342 layer6_4_part_0345)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0347 : QuadLayer := (.node layer6_4_part_0339 layer6_4_part_0346)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0348 : QuadLayer := (.node layer6_4_part_0332 layer6_4_part_0347)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0349 : QuadLayer := (.leaf (sunMask% ["4z306/2z15344/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0350 : QuadLayer := (.leaf (sunMask% ["4z20275/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0351 : QuadLayer := (.node layer6_4_part_0349 layer6_4_part_0350)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0352 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0353 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0354 : QuadLayer := (.node layer6_4_part_0352 layer6_4_part_0353)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0355 : QuadLayer := (.node layer6_4_part_0351 layer6_4_part_0354)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0356 : QuadLayer := (.leaf (sunMask%
    ["2z4562/8z9623/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0357 : QuadLayer := (.leaf (sunMask%
    ["8z6248/2z1292/8z9230/4z3662/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0358 : QuadLayer := (.node layer6_4_part_0356 layer6_4_part_0357)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0359 : QuadLayer := (.leaf (sunMask% ["2z6129/2z5917/2z8268/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0360 : QuadLayer := (.leaf (sunMask% ["8z5064/2z12653/1z1532/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0361 : QuadLayer := (.node layer6_4_part_0359 layer6_4_part_0360)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0362 : QuadLayer := (.node layer6_4_part_0358 layer6_4_part_0361)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0363 : QuadLayer := (.node layer6_4_part_0355 layer6_4_part_0362)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0364 : QuadLayer := (.leaf (sunMask% ["4z1235/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0365 : QuadLayer := (.leaf (sunMask% ["8z12770/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0366 : QuadLayer := (.node layer6_4_part_0364 layer6_4_part_0365)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0367 : QuadLayer := (.leaf (sunMask% ["8z5890/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0368 : QuadLayer := (.leaf (sunMask% ["4z10836/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0369 : QuadLayer := (.node layer6_4_part_0367 layer6_4_part_0368)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0370 : QuadLayer := (.node layer6_4_part_0366 layer6_4_part_0369)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0371 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0372 : QuadLayer := (.leaf (sunMask% ["1z18193/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0373 : QuadLayer := (.node layer6_4_part_0371 layer6_4_part_0372)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0374 : QuadLayer := (.leaf (sunMask% ["1z18193/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0375 : QuadLayer := (.leaf (sunMask%
    ["1z1532/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0376 : QuadLayer := (.node layer6_4_part_0374 layer6_4_part_0375)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0377 : QuadLayer := (.node layer6_4_part_0373 layer6_4_part_0376)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0378 : QuadLayer := (.node layer6_4_part_0370 layer6_4_part_0377)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0379 : QuadLayer := (.node layer6_4_part_0363 layer6_4_part_0378)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0380 : QuadLayer := (.node layer6_4_part_0348 layer6_4_part_0379)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0381 : QuadLayer := (.node layer6_4_part_0317 layer6_4_part_0380)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0382 : QuadLayer := (.leaf (sunMask%
    ["4z1994/2z827/1z3360/2z9087/1z1164/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0383 : QuadLayer := (.leaf (sunMask% ["1z6576/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0384 : QuadLayer := (.node layer6_4_part_0382 layer6_4_part_0383)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0385 : QuadLayer := (.leaf (sunMask%
    ["8z482/2z446/2z13276/1z1164/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0386 : QuadLayer := (.leaf (sunMask% ["4z17282/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0387 : QuadLayer := (.node layer6_4_part_0385 layer6_4_part_0386)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0388 : QuadLayer := (.node layer6_4_part_0384 layer6_4_part_0387)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0389 : QuadLayer := (.leaf (sunMask%
    ["4z5894/4z3596/8z50/1z7006/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0390 : QuadLayer := (.leaf (sunMask% ["1z9539/1z6576/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0391 : QuadLayer := (.node layer6_4_part_0389 layer6_4_part_0390)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0392 : QuadLayer := (.leaf (sunMask%
    ["2z3643/8z4177/2z59/1z7006/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0393 : QuadLayer := (.leaf (sunMask%
    ["2z10290/4z4326/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0394 : QuadLayer := (.node layer6_4_part_0392 layer6_4_part_0393)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0395 : QuadLayer := (.node layer6_4_part_0391 layer6_4_part_0394)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0396 : QuadLayer := (.node layer6_4_part_0388 layer6_4_part_0395)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0397 : QuadLayer := (.leaf (sunMask% ["1z11127/4z2485/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0398 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0399 : QuadLayer := (.node layer6_4_part_0397 layer6_4_part_0398)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0400 : QuadLayer := (.leaf (sunMask% ["2z5057/4z2485/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0401 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0402 : QuadLayer := (.node layer6_4_part_0400 layer6_4_part_0401)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0403 : QuadLayer := (.node layer6_4_part_0399 layer6_4_part_0402)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0404 : QuadLayer := (.leaf (sunMask%
    ["2z3786/4z401/2z8229/8z2022/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0405 : QuadLayer := (.leaf (sunMask% ["2z8916/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0406 : QuadLayer := (.node layer6_4_part_0404 layer6_4_part_0405)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0407 : QuadLayer := (.leaf (sunMask%
    ["1z4755/8z929/2z6897/2z5520/8z2022/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0408 : QuadLayer := (.leaf (sunMask% ["4z4326/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0409 : QuadLayer := (.node layer6_4_part_0407 layer6_4_part_0408)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0410 : QuadLayer := (.node layer6_4_part_0406 layer6_4_part_0409)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0411 : QuadLayer := (.node layer6_4_part_0403 layer6_4_part_0410)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0412 : QuadLayer := (.node layer6_4_part_0396 layer6_4_part_0411)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0413 : QuadLayer := (.leaf (sunMask% ["8z16955/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0414 : QuadLayer := (.leaf (sunMask% ["2z8916/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0415 : QuadLayer := (.node layer6_4_part_0413 layer6_4_part_0414)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0416 : QuadLayer := (.leaf (sunMask% ["2z2165/2z6532/8z11293/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0417 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0418 : QuadLayer := (.node layer6_4_part_0416 layer6_4_part_0417)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0419 : QuadLayer := (.node layer6_4_part_0415 layer6_4_part_0418)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0420 : QuadLayer := (.leaf (sunMask%
    ["8z1846/4z5277/1z9460/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0421 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0422 : QuadLayer := (.node layer6_4_part_0420 layer6_4_part_0421)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0423 : QuadLayer := (.leaf (sunMask% ["4z9025/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0424 : QuadLayer := (.leaf (sunMask% ["4z17282/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0425 : QuadLayer := (.node layer6_4_part_0423 layer6_4_part_0424)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0426 : QuadLayer := (.node layer6_4_part_0422 layer6_4_part_0425)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0427 : QuadLayer := (.node layer6_4_part_0419 layer6_4_part_0426)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0428 : QuadLayer := (.leaf (sunMask% ["8z601/2z4100/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0429 : QuadLayer := (.leaf (sunMask% ["2z611/4z17075/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0430 : QuadLayer := (.node layer6_4_part_0428 layer6_4_part_0429)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0431 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0432 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0433 : QuadLayer := (.node layer6_4_part_0431 layer6_4_part_0432)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0434 : QuadLayer := (.node layer6_4_part_0430 layer6_4_part_0433)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0435 : QuadLayer := (.leaf (sunMask% ["8z3194/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0436 : QuadLayer := (.leaf (sunMask% ["2z19078/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0437 : QuadLayer := (.node layer6_4_part_0435 layer6_4_part_0436)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0438 : QuadLayer := (.leaf (sunMask%
    ["8z3194/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0439 : QuadLayer := (.leaf (sunMask% ["2z416/4z17/2z6524/2z675/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0440 : QuadLayer := (.node layer6_4_part_0438 layer6_4_part_0439)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0441 : QuadLayer := (.node layer6_4_part_0437 layer6_4_part_0440)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0442 : QuadLayer := (.node layer6_4_part_0434 layer6_4_part_0441)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0443 : QuadLayer := (.node layer6_4_part_0427 layer6_4_part_0442)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0444 : QuadLayer := (.node layer6_4_part_0412 layer6_4_part_0443)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0445 : QuadLayer := (.leaf (sunMask% ["2z35/4z14745/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0446 : QuadLayer := (.leaf (sunMask% ["2z6454/2z13108/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0447 : QuadLayer := (.node layer6_4_part_0445 layer6_4_part_0446)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0448 : QuadLayer := (.leaf (sunMask% ["4z220/8z14524/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0449 : QuadLayer := (.leaf (sunMask%
    ["1z1086/8z2302/8z11176/1z700/2z2646/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0450 : QuadLayer := (.node layer6_4_part_0448 layer6_4_part_0449)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0451 : QuadLayer := (.node layer6_4_part_0447 layer6_4_part_0450)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0452 : QuadLayer := (.leaf (sunMask%
    ["4z5750/2z10680/2z4100/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0453 : QuadLayer := (.leaf (sunMask% ["4z10082/2z6992/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0454 : QuadLayer := (.node layer6_4_part_0452 layer6_4_part_0453)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0455 : QuadLayer := (.leaf (sunMask%
    ["8z5927/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0456 : QuadLayer := (.leaf (sunMask% ["4z20532/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0457 : QuadLayer := (.node layer6_4_part_0455 layer6_4_part_0456)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0458 : QuadLayer := (.node layer6_4_part_0454 layer6_4_part_0457)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0459 : QuadLayer := (.node layer6_4_part_0451 layer6_4_part_0458)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0460 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0461 : QuadLayer := (.leaf (sunMask% ["2z19563/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0462 : QuadLayer := (.node layer6_4_part_0460 layer6_4_part_0461)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0463 : QuadLayer := (.leaf (sunMask% ["2z976/8z1780/1z4246/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0464 : QuadLayer := (.leaf (sunMask%
    ["8z103/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0465 : QuadLayer := (.node layer6_4_part_0463 layer6_4_part_0464)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0466 : QuadLayer := (.node layer6_4_part_0462 layer6_4_part_0465)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0467 : QuadLayer := (.leaf (sunMask%
    ["1z3439/1z1739/1z10971/8z548/1z2645/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0468 : QuadLayer := (.leaf (sunMask%
    ["2z1237/8z542/1z869/1z2501/8z867/108002z6521/8z5139/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0469 : QuadLayer := (.node layer6_4_part_0467 layer6_4_part_0468)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0470 : QuadLayer := (.leaf (sunMask%
    ["1z3994/1z1381/8z527/1z10801/8z546/4z2647/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0471 : QuadLayer := (.leaf (sunMask%
    ["1z1381/8z3324/4z8509/2z2689/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0472 : QuadLayer := (.node layer6_4_part_0470 layer6_4_part_0471)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0473 : QuadLayer := (.node layer6_4_part_0469 layer6_4_part_0472)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0474 : QuadLayer := (.node layer6_4_part_0466 layer6_4_part_0473)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0475 : QuadLayer := (.node layer6_4_part_0459 layer6_4_part_0474)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0476 : QuadLayer := (.leaf (sunMask%
    ["2z19307/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0477 : QuadLayer := (.leaf (sunMask%
    ["2z305/1z16/8z1588/8z17395/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0478 : QuadLayer := (.node layer6_4_part_0476 layer6_4_part_0477)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0479 : QuadLayer := (.leaf (sunMask%
    ["8z9859/2z7535/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0480 : QuadLayer := (.leaf (sunMask% ["4z3718/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0481 : QuadLayer := (.node layer6_4_part_0479 layer6_4_part_0480)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0482 : QuadLayer := (.node layer6_4_part_0478 layer6_4_part_0481)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0483 : QuadLayer := (.leaf (sunMask%
    ["1z10745/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0484 : QuadLayer := (.leaf (sunMask% ["4z3128/8z10019/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0485 : QuadLayer := (.node layer6_4_part_0483 layer6_4_part_0484)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0486 : QuadLayer := (.leaf (sunMask%
    ["8z5276/8z1394/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0487 : QuadLayer := (.leaf (sunMask% ["4z11170/8z5635/8z1394/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0488 : QuadLayer := (.node layer6_4_part_0486 layer6_4_part_0487)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0489 : QuadLayer := (.node layer6_4_part_0485 layer6_4_part_0488)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0490 : QuadLayer := (.node layer6_4_part_0482 layer6_4_part_0489)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0491 : QuadLayer := (.leaf (sunMask% ["2z19307/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0492 : QuadLayer := (.leaf (sunMask% ["1z726/2z12954/2z6352/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0493 : QuadLayer := (.node layer6_4_part_0491 layer6_4_part_0492)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0494 : QuadLayer := (.leaf (sunMask%
    ["2z468/1z3762/4z9918/2z6352/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0495 : QuadLayer := (.leaf (sunMask% ["2z19861/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0496 : QuadLayer := (.node layer6_4_part_0494 layer6_4_part_0495)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0497 : QuadLayer := (.node layer6_4_part_0493 layer6_4_part_0496)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0498 : QuadLayer := (.leaf (sunMask% ["1z9816/2z1289/8z3477/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0499 : QuadLayer := (.leaf (sunMask% ["8z3477/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0500 : QuadLayer := (.node layer6_4_part_0498 layer6_4_part_0499)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0501 : QuadLayer := (.leaf (sunMask% ["8z645/8z271/8z2777/8z427/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0502 : QuadLayer := (.leaf (sunMask%
    ["4z3196/8z11526/8z3477/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0503 : QuadLayer := (.node layer6_4_part_0501 layer6_4_part_0502)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0504 : QuadLayer := (.node layer6_4_part_0500 layer6_4_part_0503)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0505 : QuadLayer := (.node layer6_4_part_0497 layer6_4_part_0504)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0506 : QuadLayer := (.node layer6_4_part_0490 layer6_4_part_0505)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0507 : QuadLayer := (.node layer6_4_part_0475 layer6_4_part_0506)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0508 : QuadLayer := (.node layer6_4_part_0444 layer6_4_part_0507)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0509 : QuadLayer := (.node layer6_4_part_0381 layer6_4_part_0508)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0510 : QuadLayer := (.node layer6_4_part_0254 layer6_4_part_0509)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0511 : QuadLayer := (.leaf (sunMask% ["2z2264/1z991/2z4767/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0512 : QuadLayer := (.leaf (sunMask% ["2z6352/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0513 : QuadLayer := (.node layer6_4_part_0511 layer6_4_part_0512)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0514 : QuadLayer := (.leaf (sunMask%
    ["4z8246/2z488/2z1182/2z3224/8z3127/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0515 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0516 : QuadLayer := (.node layer6_4_part_0514 layer6_4_part_0515)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0517 : QuadLayer := (.node layer6_4_part_0513 layer6_4_part_0516)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0518 : QuadLayer := (.leaf (sunMask% ["1z5759/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0519 : QuadLayer := (.leaf (sunMask% ["4z13148/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0520 : QuadLayer := (.node layer6_4_part_0518 layer6_4_part_0519)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0521 : QuadLayer := (.leaf (sunMask%
    ["2z6317/1z14185/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0522 : QuadLayer := (.leaf (sunMask%
    ["2001z27/1z729/1z6396/8z1759/8z5270/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0523 : QuadLayer := (.node layer6_4_part_0521 layer6_4_part_0522)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0524 : QuadLayer := (.node layer6_4_part_0520 layer6_4_part_0523)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0525 : QuadLayer := (.node layer6_4_part_0517 layer6_4_part_0524)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0526 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0527 : QuadLayer := (.leaf (sunMask% ["8z2826/2z10117/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0528 : QuadLayer := (.node layer6_4_part_0526 layer6_4_part_0527)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0529 : QuadLayer := (.leaf (sunMask%
    ["4z106/108z5587/2z14681/200000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0530 : QuadLayer := (.leaf (sunMask% ["8z1952/2z6209/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0531 : QuadLayer := (.node layer6_4_part_0529 layer6_4_part_0530)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0532 : QuadLayer := (.node layer6_4_part_0528 layer6_4_part_0531)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0533 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0534 : QuadLayer := (.leaf (sunMask%
    ["24z154/2z6695/2z10486/4z881/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0535 : QuadLayer := (.node layer6_4_part_0533 layer6_4_part_0534)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0536 : QuadLayer := (.leaf (sunMask%
    ["2z1957/8z18604/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0537 : QuadLayer := (.leaf (sunMask% ["8z9893/1z5996/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0538 : QuadLayer := (.node layer6_4_part_0536 layer6_4_part_0537)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0539 : QuadLayer := (.node layer6_4_part_0535 layer6_4_part_0538)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0540 : QuadLayer := (.node layer6_4_part_0532 layer6_4_part_0539)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0541 : QuadLayer := (.node layer6_4_part_0525 layer6_4_part_0540)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0542 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0543 : QuadLayer := (.leaf (sunMask% ["8z3599/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0544 : QuadLayer := (.node layer6_4_part_0542 layer6_4_part_0543)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0545 : QuadLayer := (.leaf (sunMask% ["4z19660/200000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0546 : QuadLayer := (.leaf (sunMask% ["4z18050/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0547 : QuadLayer := (.node layer6_4_part_0545 layer6_4_part_0546)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0548 : QuadLayer := (.node layer6_4_part_0544 layer6_4_part_0547)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0549 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0550 : QuadLayer := (.leaf (sunMask%
    ["2z10181/4z881/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0551 : QuadLayer := (.node layer6_4_part_0549 layer6_4_part_0550)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0552 : QuadLayer := (.leaf (sunMask% ["2z3821/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0553 : QuadLayer := (.leaf (sunMask%
    ["8z16521/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0554 : QuadLayer := (.node layer6_4_part_0552 layer6_4_part_0553)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0555 : QuadLayer := (.node layer6_4_part_0551 layer6_4_part_0554)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0556 : QuadLayer := (.node layer6_4_part_0548 layer6_4_part_0555)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0557 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0558 : QuadLayer := (.leaf (sunMask% ["8z20165/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0559 : QuadLayer := (.node layer6_4_part_0557 layer6_4_part_0558)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0560 : QuadLayer := (.leaf (sunMask%
    ["8z498/4z3889/1z11954/2z3821/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0561 : QuadLayer := (.leaf (sunMask%
    ["8z421/8z322/1z15776/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0562 : QuadLayer := (.node layer6_4_part_0560 layer6_4_part_0561)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0563 : QuadLayer := (.node layer6_4_part_0559 layer6_4_part_0562)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0564 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0565 : QuadLayer := (.leaf (sunMask%
    ["8z9101/2z2795/4z4667/8z3599/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0566 : QuadLayer := (.node layer6_4_part_0564 layer6_4_part_0565)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0567 : QuadLayer := (.leaf (sunMask% ["8z20165/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0568 : QuadLayer := (.leaf (sunMask%
    ["4z1950/8z7831/4z8267/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0569 : QuadLayer := (.node layer6_4_part_0567 layer6_4_part_0568)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0570 : QuadLayer := (.node layer6_4_part_0566 layer6_4_part_0569)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0571 : QuadLayer := (.node layer6_4_part_0563 layer6_4_part_0570)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0572 : QuadLayer := (.node layer6_4_part_0556 layer6_4_part_0571)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0573 : QuadLayer := (.node layer6_4_part_0541 layer6_4_part_0572)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0575 : QuadLayer := (.node layer6_4_part_0573 layer6_4_part_0574)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0577 : QuadLayer := (.node layer6_4_part_0575 layer6_4_part_0576)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0579 : QuadLayer := (.node layer6_4_part_0577 layer6_4_part_0578)
/-- Generated certificate helper. -/
noncomputable def layer6_4_part_0580 : QuadLayer := (.node layer6_4_part_0510 layer6_4_part_0579)

/-- Generated certificate root. -/
noncomputable def L4 : QuadLayer := layer6_4_part_0580

end Sun273568.Quad.Prune6
