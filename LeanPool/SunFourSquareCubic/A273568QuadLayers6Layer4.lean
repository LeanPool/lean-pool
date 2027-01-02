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
noncomputable def layer6x4Part0000 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0001 : QuadLayer := (.leaf (sunMask%
    ["1z592/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0002 : QuadLayer := (.node layer6x4Part0000 layer6x4Part0001)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0003 : QuadLayer := (.leaf (sunMask% ["4z1441/2z9315/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0004 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0005 : QuadLayer := (.node layer6x4Part0003 layer6x4Part0004)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0006 : QuadLayer := (.node layer6x4Part0002 layer6x4Part0005)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0007 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0008 : QuadLayer := (.leaf (sunMask% ["2z2246/1z592/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0009 : QuadLayer := (.node layer6x4Part0007 layer6x4Part0008)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0010 : QuadLayer := (.leaf (sunMask% ["1z13876/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0011 : QuadLayer := (.leaf (sunMask% ["1z13876/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0012 : QuadLayer := (.node layer6x4Part0010 layer6x4Part0011)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0013 : QuadLayer := (.node layer6x4Part0009 layer6x4Part0012)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0014 : QuadLayer := (.node layer6x4Part0006 layer6x4Part0013)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0015 : QuadLayer := (.leaf (sunMask% ["4z18667/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0016 : QuadLayer := (.leaf (sunMask% ["4z18667/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0017 : QuadLayer := (.node layer6x4Part0015 layer6x4Part0016)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0018 : QuadLayer := (.leaf (sunMask% ["2z1498/4z111/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0019 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0020 : QuadLayer := (.node layer6x4Part0018 layer6x4Part0019)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0021 : QuadLayer := (.node layer6x4Part0017 layer6x4Part0020)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0022 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0023 : QuadLayer := (.leaf (sunMask% ["8z1376/2z8583/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0024 : QuadLayer := (.node layer6x4Part0022 layer6x4Part0023)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0025 : QuadLayer := (.leaf (sunMask%
    ["2z1610/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0026 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0027 : QuadLayer := (.node layer6x4Part0025 layer6x4Part0026)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0028 : QuadLayer := (.node layer6x4Part0024 layer6x4Part0027)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0029 : QuadLayer := (.node layer6x4Part0021 layer6x4Part0028)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0030 : QuadLayer := (.node layer6x4Part0014 layer6x4Part0029)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0031 : QuadLayer := (.leaf (sunMask%
    ["4z5942/4z75/1z12648/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0032 : QuadLayer := (.leaf (sunMask% ["4z6018/1z5710/8z6937/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0033 : QuadLayer := (.node layer6x4Part0031 layer6x4Part0032)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0034 : QuadLayer := (.leaf (sunMask% ["1z5781/1z1156/8z6937/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0035 : QuadLayer := (.leaf (sunMask% ["1z1151/4z4629/1z8094/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0036 : QuadLayer := (.node layer6x4Part0034 layer6x4Part0035)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0037 : QuadLayer := (.node layer6x4Part0033 layer6x4Part0036)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0038 : QuadLayer := (.leaf (sunMask% ["8z1810/1z12648/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0039 : QuadLayer := (.leaf (sunMask% ["2z155/1z6558/2z6089/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0040 : QuadLayer := (.node layer6x4Part0038 layer6x4Part0039)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0041 : QuadLayer := (.leaf (sunMask% ["2z4709/1z4180/1z3913/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0042 : QuadLayer := (.leaf (sunMask% ["4z12238/1z8094/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0043 : QuadLayer := (.node layer6x4Part0041 layer6x4Part0042)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0044 : QuadLayer := (.node layer6x4Part0040 layer6x4Part0043)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0045 : QuadLayer := (.node layer6x4Part0037 layer6x4Part0044)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0046 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0047 : QuadLayer := (.leaf (sunMask% ["8z7309/4z4551/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0048 : QuadLayer := (.node layer6x4Part0046 layer6x4Part0047)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0049 : QuadLayer := (.leaf (sunMask% ["8z5898/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0050 : QuadLayer := (.leaf (sunMask% ["400000002z4266/8z11861/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0051 : QuadLayer := (.node layer6x4Part0049 layer6x4Part0050)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0052 : QuadLayer := (.node layer6x4Part0048 layer6x4Part0051)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0053 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0054 : QuadLayer := (.leaf (sunMask% ["1z5911/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0055 : QuadLayer := (.node layer6x4Part0053 layer6x4Part0054)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0056 : QuadLayer := (.leaf (sunMask% ["4z11016/4z5735/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0057 : QuadLayer := (.leaf (sunMask% ["4z623/az16128/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0058 : QuadLayer := (.node layer6x4Part0056 layer6x4Part0057)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0059 : QuadLayer := (.node layer6x4Part0055 layer6x4Part0058)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0060 : QuadLayer := (.node layer6x4Part0052 layer6x4Part0059)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0061 : QuadLayer := (.node layer6x4Part0045 layer6x4Part0060)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0062 : QuadLayer := (.node layer6x4Part0030 layer6x4Part0061)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0063 : QuadLayer := (.leaf (sunMask%
    ["1000000008z2846/1z15456/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0064 : QuadLayer := (.leaf (sunMask% ["1z11460/4z3995/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0065 : QuadLayer := (.node layer6x4Part0063 layer6x4Part0064)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0066 : QuadLayer := (.leaf (sunMask% ["4z5892/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0067 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0068 : QuadLayer := (.node layer6x4Part0066 layer6x4Part0067)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0069 : QuadLayer := (.node layer6x4Part0065 layer6x4Part0068)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0070 : QuadLayer := (.leaf (sunMask% ["14z10791/2z7519/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0071 : QuadLayer := (.leaf (sunMask% ["2z5903/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0072 : QuadLayer := (.node layer6x4Part0070 layer6x4Part0071)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0073 : QuadLayer := (.leaf (sunMask% ["2z2314/1z5204/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0074 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0075 : QuadLayer := (.node layer6x4Part0073 layer6x4Part0074)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0076 : QuadLayer := (.node layer6x4Part0072 layer6x4Part0075)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0077 : QuadLayer := (.node layer6x4Part0069 layer6x4Part0076)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0078 : QuadLayer := (.leaf (sunMask% ["1z305/2z6527/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0079 : QuadLayer := (.leaf (sunMask%
    ["8z6536/4z5324/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0080 : QuadLayer := (.node layer6x4Part0078 layer6x4Part0079)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0081 : QuadLayer := (.leaf (sunMask% ["2z3062/2z4456/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0082 : QuadLayer := (.leaf (sunMask%
    ["8z121/2z10747/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0083 : QuadLayer := (.node layer6x4Part0081 layer6x4Part0082)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0084 : QuadLayer := (.node layer6x4Part0080 layer6x4Part0083)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0085 : QuadLayer := (.leaf (sunMask% ["4z191/1z13707/8z1748/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0086 : QuadLayer := (.leaf (sunMask% ["1z10354/2z5101/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0087 : QuadLayer := (.node layer6x4Part0085 layer6x4Part0086)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0088 : QuadLayer := (.leaf (sunMask% ["4z12086/4z4665/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0089 : QuadLayer := (.leaf (sunMask% ["4z17/2z14985/8z1748/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0090 : QuadLayer := (.node layer6x4Part0088 layer6x4Part0089)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0091 : QuadLayer := (.node layer6x4Part0087 layer6x4Part0090)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0092 : QuadLayer := (.node layer6x4Part0084 layer6x4Part0091)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0093 : QuadLayer := (.node layer6x4Part0077 layer6x4Part0092)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0094 : QuadLayer := (.leaf (sunMask%
    ["8z3758/4z14967/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0095 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0096 : QuadLayer := (.node layer6x4Part0094 layer6x4Part0095)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0097 : QuadLayer := (.leaf (sunMask%
    ["2z12442/1z759/2z1958/2z63/4z1239/8z1701/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0098 : QuadLayer := (.leaf (sunMask% ["4z6584/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0099 : QuadLayer := (.node layer6x4Part0097 layer6x4Part0098)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0100 : QuadLayer := (.node layer6x4Part0096 layer6x4Part0099)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0101 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0102 : QuadLayer := (.leaf (sunMask% ["2z4909/4z11254/8z3537/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0103 : QuadLayer := (.node layer6x4Part0101 layer6x4Part0102)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0104 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0105 : QuadLayer := (.leaf (sunMask% ["4z1764/2z5381/1z5181/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0106 : QuadLayer := (.node layer6x4Part0104 layer6x4Part0105)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0107 : QuadLayer := (.node layer6x4Part0103 layer6x4Part0106)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0108 : QuadLayer := (.node layer6x4Part0100 layer6x4Part0107)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0109 : QuadLayer := (.leaf (sunMask% ["8z16212/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0110 : QuadLayer := (.leaf (sunMask% ["2z1615/1z9422/8z8663/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0111 : QuadLayer := (.node layer6x4Part0109 layer6x4Part0110)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0112 : QuadLayer := (.leaf (sunMask% ["2z18167/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0113 : QuadLayer := (.leaf (sunMask% ["1z624/8z5132/4z12328/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0114 : QuadLayer := (.node layer6x4Part0112 layer6x4Part0113)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0115 : QuadLayer := (.node layer6x4Part0111 layer6x4Part0114)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0116 : QuadLayer := (.leaf (sunMask%
    ["8z12454/2z544/2z1520/1z1632/4z48/8000000000"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0117 : QuadLayer := (.leaf (sunMask% ["4z4312/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0118 : QuadLayer := (.node layer6x4Part0116 layer6x4Part0117)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0119 : QuadLayer := (.leaf (sunMask% ["4z1485/4z10738/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0120 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0121 : QuadLayer := (.node layer6x4Part0119 layer6x4Part0120)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0122 : QuadLayer := (.node layer6x4Part0118 layer6x4Part0121)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0123 : QuadLayer := (.node layer6x4Part0115 layer6x4Part0122)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0124 : QuadLayer := (.node layer6x4Part0108 layer6x4Part0123)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0125 : QuadLayer := (.node layer6x4Part0093 layer6x4Part0124)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0126 : QuadLayer := (.node layer6x4Part0062 layer6x4Part0125)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0127 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0128 : QuadLayer := (.leaf (sunMask% ["4z5652/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0129 : QuadLayer := (.node layer6x4Part0127 layer6x4Part0128)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0130 : QuadLayer := (.leaf (sunMask%
    ["1z9466/8z5519/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0131 : QuadLayer := (.leaf (sunMask%
    ["1z8158/8z649/2z995/1z5181/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0132 : QuadLayer := (.node layer6x4Part0130 layer6x4Part0131)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0133 : QuadLayer := (.node layer6x4Part0129 layer6x4Part0132)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0134 : QuadLayer := (.leaf (sunMask% ["2z7298/2z3421/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0135 : QuadLayer := (.leaf (sunMask%
    ["2z5980/1z664/8z536/8z3537/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0136 : QuadLayer := (.node layer6x4Part0134 layer6x4Part0135)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0137 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0138 : QuadLayer := (.leaf (sunMask% ["8z3142/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0139 : QuadLayer := (.node layer6x4Part0137 layer6x4Part0138)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0140 : QuadLayer := (.node layer6x4Part0136 layer6x4Part0139)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0141 : QuadLayer := (.node layer6x4Part0133 layer6x4Part0140)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0142 : QuadLayer := (.leaf (sunMask%
    ["1z781/2z3764/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0143 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0144 : QuadLayer := (.node layer6x4Part0142 layer6x4Part0143)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0145 : QuadLayer := (.leaf (sunMask% ["8z19149/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0146 : QuadLayer := (.leaf (sunMask%
    ["400000002z2464/2z3764/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0147 : QuadLayer := (.node layer6x4Part0145 layer6x4Part0146)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0148 : QuadLayer := (.node layer6x4Part0144 layer6x4Part0147)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0149 : QuadLayer := (.leaf (sunMask% ["8z14194/8z847/2z3764/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0150 : QuadLayer := (.leaf (sunMask%
    ["8z14194/8z279/8z2310/2z2021/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0151 : QuadLayer := (.node layer6x4Part0149 layer6x4Part0150)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0152 : QuadLayer := (.leaf (sunMask% ["4z1833/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0153 : QuadLayer := (.leaf (sunMask% ["2z3764/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0154 : QuadLayer := (.node layer6x4Part0152 layer6x4Part0153)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0155 : QuadLayer := (.node layer6x4Part0151 layer6x4Part0154)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0156 : QuadLayer := (.node layer6x4Part0148 layer6x4Part0155)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0157 : QuadLayer := (.node layer6x4Part0141 layer6x4Part0156)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0158 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0159 : QuadLayer := (.leaf (sunMask%
    ["8z2310/2z2021/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0160 : QuadLayer := (.node layer6x4Part0158 layer6x4Part0159)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0161 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0162 : QuadLayer := (.leaf (sunMask% ["2z7906/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0163 : QuadLayer := (.node layer6x4Part0161 layer6x4Part0162)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0164 : QuadLayer := (.node layer6x4Part0160 layer6x4Part0163)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0165 : QuadLayer := (.leaf (sunMask% ["8z18807/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0166 : QuadLayer := (.leaf (sunMask% ["8z18807/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0167 : QuadLayer := (.node layer6x4Part0165 layer6x4Part0166)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0168 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0169 : QuadLayer := (.leaf (sunMask% ["4z6237/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0170 : QuadLayer := (.node layer6x4Part0168 layer6x4Part0169)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0171 : QuadLayer := (.node layer6x4Part0167 layer6x4Part0170)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0172 : QuadLayer := (.node layer6x4Part0164 layer6x4Part0171)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0173 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0174 : QuadLayer := (.leaf (sunMask%
    ["1z6234/4z1090/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0175 : QuadLayer := (.node layer6x4Part0173 layer6x4Part0174)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0176 : QuadLayer := (.leaf (sunMask% ["4z7492/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0177 : QuadLayer := (.leaf (sunMask%
    ["1z10176/2z6815/4z1090/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0178 : QuadLayer := (.node layer6x4Part0176 layer6x4Part0177)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0179 : QuadLayer := (.node layer6x4Part0175 layer6x4Part0178)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0180 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0181 : QuadLayer := (.leaf (sunMask% ["4z8674/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0182 : QuadLayer := (.node layer6x4Part0180 layer6x4Part0181)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0183 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0184 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0185 : QuadLayer := (.node layer6x4Part0183 layer6x4Part0184)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0186 : QuadLayer := (.node layer6x4Part0182 layer6x4Part0185)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0187 : QuadLayer := (.node layer6x4Part0179 layer6x4Part0186)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0188 : QuadLayer := (.node layer6x4Part0172 layer6x4Part0187)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0189 : QuadLayer := (.node layer6x4Part0157 layer6x4Part0188)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0190 : QuadLayer := (.leaf (sunMask%
    ["2z2136/8z6523/8z11314/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0191 : QuadLayer := (.leaf (sunMask% ["1z6682/8z499/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0192 : QuadLayer := (.node layer6x4Part0190 layer6x4Part0191)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0193 : QuadLayer := (.leaf (sunMask%
    ["1z15580/8z4995/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0194 : QuadLayer := (.leaf (sunMask% ["8z19757/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0195 : QuadLayer := (.node layer6x4Part0193 layer6x4Part0194)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0196 : QuadLayer := (.node layer6x4Part0192 layer6x4Part0195)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0197 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0198 : QuadLayer := (.leaf (sunMask% ["2z3113/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0199 : QuadLayer := (.node layer6x4Part0197 layer6x4Part0198)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0200 : QuadLayer := (.leaf (sunMask% ["2z3113/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0201 : QuadLayer := (.leaf (sunMask%
    ["2z2523/4z17510/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0202 : QuadLayer := (.node layer6x4Part0200 layer6x4Part0201)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0203 : QuadLayer := (.node layer6x4Part0199 layer6x4Part0202)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0204 : QuadLayer := (.node layer6x4Part0196 layer6x4Part0203)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0205 : QuadLayer := (.leaf (sunMask%
    ["8z1086/2z5408/8z107/1z357/4z5622/1z44/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0206 : QuadLayer := (.leaf (sunMask% ["10002z25/1z6025/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0207 : QuadLayer := (.node layer6x4Part0205 layer6x4Part0206)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0208 : QuadLayer := (.leaf (sunMask%
    ["1z7917/8z28/8z1057/4z108/4z5436/1z5980/1z44/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0209 : QuadLayer := (.leaf (sunMask%
    ["1z869/1z89/10002z14/2z217/8z5447/4z3033/2z108/4z216/1z5437/4z216/1z217/4z152/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0210 : QuadLayer := (.node layer6x4Part0208 layer6x4Part0209)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0211 : QuadLayer := (.node layer6x4Part0207 layer6x4Part0210)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0212 : QuadLayer := (.leaf (sunMask% ["4z5667/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0213 : QuadLayer := (.leaf (sunMask%
    ["1z622/8z9877/1z2346/2z3113/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0214 : QuadLayer := (.node layer6x4Part0212 layer6x4Part0213)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0215 : QuadLayer := (.leaf (sunMask%
    ["1z5405/4z5559/8z1881/2z3113/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0216 : QuadLayer := (.leaf (sunMask%
    ["2z12571/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0217 : QuadLayer := (.node layer6x4Part0215 layer6x4Part0216)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0218 : QuadLayer := (.node layer6x4Part0214 layer6x4Part0217)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0219 : QuadLayer := (.node layer6x4Part0211 layer6x4Part0218)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0220 : QuadLayer := (.node layer6x4Part0204 layer6x4Part0219)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0221 : QuadLayer := (.leaf (sunMask% ["1z4550/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0222 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0223 : QuadLayer := (.node layer6x4Part0221 layer6x4Part0222)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0224 : QuadLayer := (.leaf (sunMask% ["4z10555/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0225 : QuadLayer := (.leaf (sunMask% ["2z10150/8z2420/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0226 : QuadLayer := (.node layer6x4Part0224 layer6x4Part0225)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0227 : QuadLayer := (.node layer6x4Part0223 layer6x4Part0226)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0228 : QuadLayer := (.leaf (sunMask% ["8z7228/8z6524/8z4924/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0229 : QuadLayer := (.leaf (sunMask% ["8z9877/1z5460/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0230 : QuadLayer := (.node layer6x4Part0228 layer6x4Part0229)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0231 : QuadLayer := (.leaf (sunMask% ["8z13753/8z4841/4z82/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0232 : QuadLayer := (.leaf (sunMask% ["2z10648/4z9385/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0233 : QuadLayer := (.node layer6x4Part0231 layer6x4Part0232)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0234 : QuadLayer := (.node layer6x4Part0230 layer6x4Part0233)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0235 : QuadLayer := (.node layer6x4Part0227 layer6x4Part0234)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0236 : QuadLayer := (.leaf (sunMask% ["8z2253/4z3652/8z1965/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0237 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0238 : QuadLayer := (.node layer6x4Part0236 layer6x4Part0237)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0239 : QuadLayer := (.leaf (sunMask% ["2z295/8z7872/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0240 : QuadLayer := (.leaf (sunMask% ["2z7332/8z10/1z824/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0241 : QuadLayer := (.node layer6x4Part0239 layer6x4Part0240)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0242 : QuadLayer := (.node layer6x4Part0238 layer6x4Part0241)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0243 : QuadLayer := (.leaf (sunMask% ["4z10852/8z2331/8z1965/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0244 : QuadLayer := (.leaf (sunMask% ["2z732/4z15150/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0245 : QuadLayer := (.node layer6x4Part0243 layer6x4Part0244)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0246 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0247 : QuadLayer := (.leaf (sunMask% ["2z15058/1000008z818/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0248 : QuadLayer := (.node layer6x4Part0246 layer6x4Part0247)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0249 : QuadLayer := (.node layer6x4Part0245 layer6x4Part0248)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0250 : QuadLayer := (.node layer6x4Part0242 layer6x4Part0249)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0251 : QuadLayer := (.node layer6x4Part0235 layer6x4Part0250)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0252 : QuadLayer := (.node layer6x4Part0220 layer6x4Part0251)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0253 : QuadLayer := (.node layer6x4Part0189 layer6x4Part0252)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0254 : QuadLayer := (.node layer6x4Part0126 layer6x4Part0253)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0255 : QuadLayer := (.leaf (sunMask% ["2z15456/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0256 : QuadLayer := (.leaf (sunMask% ["2z15883/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0257 : QuadLayer := (.node layer6x4Part0255 layer6x4Part0256)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0258 : QuadLayer := (.leaf (sunMask% ["1z4160/2z3986/1z11351/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0259 : QuadLayer := (.leaf (sunMask% ["4z3865/2z544/2z15338/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0260 : QuadLayer := (.node layer6x4Part0258 layer6x4Part0259)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0261 : QuadLayer := (.node layer6x4Part0257 layer6x4Part0260)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0262 : QuadLayer := (.leaf (sunMask% ["1z7513/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0263 : QuadLayer := (.leaf (sunMask% ["8z9575/1z2847/8z7940/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0264 : QuadLayer := (.node layer6x4Part0262 layer6x4Part0263)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0265 : QuadLayer := (.leaf (sunMask% ["2z8168/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0266 : QuadLayer := (.leaf (sunMask% ["1z2789/2z227/8z7940/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0267 : QuadLayer := (.node layer6x4Part0265 layer6x4Part0266)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0268 : QuadLayer := (.node layer6x4Part0264 layer6x4Part0267)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0269 : QuadLayer := (.node layer6x4Part0261 layer6x4Part0268)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0270 : QuadLayer := (.leaf (sunMask% ["4z5618/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0271 : QuadLayer := (.leaf (sunMask% ["2z7957/1z10788/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0272 : QuadLayer := (.node layer6x4Part0270 layer6x4Part0271)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0273 : QuadLayer := (.leaf (sunMask% ["1z8715/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0274 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0275 : QuadLayer := (.node layer6x4Part0273 layer6x4Part0274)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0276 : QuadLayer := (.node layer6x4Part0272 layer6x4Part0275)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0277 : QuadLayer := (.leaf (sunMask% ["8z4297/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0278 : QuadLayer := (.leaf (sunMask% ["1z13061/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0279 : QuadLayer := (.node layer6x4Part0277 layer6x4Part0278)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0280 : QuadLayer := (.leaf (sunMask% ["1z9137/1z10361/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0281 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0282 : QuadLayer := (.node layer6x4Part0280 layer6x4Part0281)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0283 : QuadLayer := (.node layer6x4Part0279 layer6x4Part0282)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0284 : QuadLayer := (.node layer6x4Part0276 layer6x4Part0283)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0285 : QuadLayer := (.node layer6x4Part0269 layer6x4Part0284)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0286 : QuadLayer := (.leaf (sunMask%
    ["1z2171/8z2156/8z9881/1z554/8z5516/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0287 : QuadLayer := (.leaf (sunMask% ["4z15708/4z3133/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0288 : QuadLayer := (.node layer6x4Part0286 layer6x4Part0287)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0289 : QuadLayer := (.leaf (sunMask% ["4z17/8z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0290 : QuadLayer := (.leaf (sunMask% ["2z5191/1z5672/8z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0291 : QuadLayer := (.node layer6x4Part0289 layer6x4Part0290)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0292 : QuadLayer := (.node layer6x4Part0288 layer6x4Part0291)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0293 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0294 : QuadLayer := (.leaf (sunMask% ["4z4478/4z14363/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0295 : QuadLayer := (.node layer6x4Part0293 layer6x4Part0294)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0296 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0297 : QuadLayer := (.leaf (sunMask% ["4z2474/8z11888/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0298 : QuadLayer := (.node layer6x4Part0296 layer6x4Part0297)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0299 : QuadLayer := (.node layer6x4Part0295 layer6x4Part0298)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0300 : QuadLayer := (.node layer6x4Part0292 layer6x4Part0299)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0301 : QuadLayer := (.leaf (sunMask%
    ["2z12484/8z4999/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0302 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0303 : QuadLayer := (.node layer6x4Part0301 layer6x4Part0302)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0304 : QuadLayer := (.leaf (sunMask% ["1z1452/8z11918/4z416/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0305 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0306 : QuadLayer := (.node layer6x4Part0304 layer6x4Part0305)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0307 : QuadLayer := (.node layer6x4Part0303 layer6x4Part0306)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0308 : QuadLayer := (.leaf (sunMask% ["800000004z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0309 : QuadLayer := (.leaf (sunMask%
    ["8z11980/4z2384/8z2236/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0310 : QuadLayer := (.node layer6x4Part0308 layer6x4Part0309)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0311 : QuadLayer := (.leaf (sunMask%
    ["8z2193/1z7289/2z6210/4z1182/2z3438/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0312 : QuadLayer := (.leaf (sunMask% ["8z6289/8z5598/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0313 : QuadLayer := (.node layer6x4Part0311 layer6x4Part0312)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0314 : QuadLayer := (.node layer6x4Part0310 layer6x4Part0313)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0315 : QuadLayer := (.node layer6x4Part0307 layer6x4Part0314)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0316 : QuadLayer := (.node layer6x4Part0300 layer6x4Part0315)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0317 : QuadLayer := (.node layer6x4Part0285 layer6x4Part0316)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0318 : QuadLayer := (.leaf (sunMask% ["1z6071/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0319 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0320 : QuadLayer := (.node layer6x4Part0318 layer6x4Part0319)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0321 : QuadLayer := (.leaf (sunMask% ["1z13788/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0322 : QuadLayer := (.leaf (sunMask% ["1z6071/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0323 : QuadLayer := (.node layer6x4Part0321 layer6x4Part0322)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0324 : QuadLayer := (.node layer6x4Part0320 layer6x4Part0323)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0325 : QuadLayer := (.leaf (sunMask%
    ["8z7228/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0326 : QuadLayer := (.leaf (sunMask% ["4z4621/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0327 : QuadLayer := (.node layer6x4Part0325 layer6x4Part0326)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0328 : QuadLayer := (.leaf (sunMask% ["4z4621/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0329 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0330 : QuadLayer := (.node layer6x4Part0328 layer6x4Part0329)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0331 : QuadLayer := (.node layer6x4Part0327 layer6x4Part0330)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0332 : QuadLayer := (.node layer6x4Part0324 layer6x4Part0331)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0333 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0334 : QuadLayer := (.leaf (sunMask% ["4z7381/8z243/8z12649/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0335 : QuadLayer := (.node layer6x4Part0333 layer6x4Part0334)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0336 : QuadLayer := (.leaf (sunMask% ["8z6029/4z6619/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0337 : QuadLayer := (.leaf (sunMask% ["4z20/1z4195/4z6619/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0338 : QuadLayer := (.node layer6x4Part0336 layer6x4Part0337)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0339 : QuadLayer := (.node layer6x4Part0335 layer6x4Part0338)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0340 : QuadLayer := (.leaf (sunMask% ["2z13143/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0341 : QuadLayer := (.leaf (sunMask% ["1z18193/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0342 : QuadLayer := (.node layer6x4Part0340 layer6x4Part0341)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0343 : QuadLayer := (.leaf (sunMask%
    ["1z1837/4z585/2z2625/2z2026/1z1075/8z2129/8z923/8z366/4z6619/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0344 : QuadLayer := (.leaf (sunMask%
    ["4z6619/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0345 : QuadLayer := (.node layer6x4Part0343 layer6x4Part0344)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0346 : QuadLayer := (.node layer6x4Part0342 layer6x4Part0345)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0347 : QuadLayer := (.node layer6x4Part0339 layer6x4Part0346)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0348 : QuadLayer := (.node layer6x4Part0332 layer6x4Part0347)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0349 : QuadLayer := (.leaf (sunMask% ["4z306/2z15344/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0350 : QuadLayer := (.leaf (sunMask% ["4z20275/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0351 : QuadLayer := (.node layer6x4Part0349 layer6x4Part0350)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0352 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0353 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0354 : QuadLayer := (.node layer6x4Part0352 layer6x4Part0353)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0355 : QuadLayer := (.node layer6x4Part0351 layer6x4Part0354)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0356 : QuadLayer := (.leaf (sunMask%
    ["2z4562/8z9623/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0357 : QuadLayer := (.leaf (sunMask%
    ["8z6248/2z1292/8z9230/4z3662/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0358 : QuadLayer := (.node layer6x4Part0356 layer6x4Part0357)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0359 : QuadLayer := (.leaf (sunMask% ["2z6129/2z5917/2z8268/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0360 : QuadLayer := (.leaf (sunMask% ["8z5064/2z12653/1z1532/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0361 : QuadLayer := (.node layer6x4Part0359 layer6x4Part0360)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0362 : QuadLayer := (.node layer6x4Part0358 layer6x4Part0361)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0363 : QuadLayer := (.node layer6x4Part0355 layer6x4Part0362)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0364 : QuadLayer := (.leaf (sunMask% ["4z1235/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0365 : QuadLayer := (.leaf (sunMask% ["8z12770/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0366 : QuadLayer := (.node layer6x4Part0364 layer6x4Part0365)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0367 : QuadLayer := (.leaf (sunMask% ["8z5890/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0368 : QuadLayer := (.leaf (sunMask% ["4z10836/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0369 : QuadLayer := (.node layer6x4Part0367 layer6x4Part0368)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0370 : QuadLayer := (.node layer6x4Part0366 layer6x4Part0369)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0371 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0372 : QuadLayer := (.leaf (sunMask% ["1z18193/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0373 : QuadLayer := (.node layer6x4Part0371 layer6x4Part0372)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0374 : QuadLayer := (.leaf (sunMask% ["1z18193/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0375 : QuadLayer := (.leaf (sunMask%
    ["1z1532/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0376 : QuadLayer := (.node layer6x4Part0374 layer6x4Part0375)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0377 : QuadLayer := (.node layer6x4Part0373 layer6x4Part0376)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0378 : QuadLayer := (.node layer6x4Part0370 layer6x4Part0377)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0379 : QuadLayer := (.node layer6x4Part0363 layer6x4Part0378)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0380 : QuadLayer := (.node layer6x4Part0348 layer6x4Part0379)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0381 : QuadLayer := (.node layer6x4Part0317 layer6x4Part0380)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0382 : QuadLayer := (.leaf (sunMask%
    ["4z1994/2z827/1z3360/2z9087/1z1164/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0383 : QuadLayer := (.leaf (sunMask% ["1z6576/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0384 : QuadLayer := (.node layer6x4Part0382 layer6x4Part0383)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0385 : QuadLayer := (.leaf (sunMask%
    ["8z482/2z446/2z13276/1z1164/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0386 : QuadLayer := (.leaf (sunMask% ["4z17282/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0387 : QuadLayer := (.node layer6x4Part0385 layer6x4Part0386)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0388 : QuadLayer := (.node layer6x4Part0384 layer6x4Part0387)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0389 : QuadLayer := (.leaf (sunMask%
    ["4z5894/4z3596/8z50/1z7006/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0390 : QuadLayer := (.leaf (sunMask% ["1z9539/1z6576/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0391 : QuadLayer := (.node layer6x4Part0389 layer6x4Part0390)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0392 : QuadLayer := (.leaf (sunMask%
    ["2z3643/8z4177/2z59/1z7006/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0393 : QuadLayer := (.leaf (sunMask%
    ["2z10290/4z4326/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0394 : QuadLayer := (.node layer6x4Part0392 layer6x4Part0393)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0395 : QuadLayer := (.node layer6x4Part0391 layer6x4Part0394)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0396 : QuadLayer := (.node layer6x4Part0388 layer6x4Part0395)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0397 : QuadLayer := (.leaf (sunMask% ["1z11127/4z2485/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0398 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0399 : QuadLayer := (.node layer6x4Part0397 layer6x4Part0398)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0400 : QuadLayer := (.leaf (sunMask% ["2z5057/4z2485/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0401 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0402 : QuadLayer := (.node layer6x4Part0400 layer6x4Part0401)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0403 : QuadLayer := (.node layer6x4Part0399 layer6x4Part0402)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0404 : QuadLayer := (.leaf (sunMask%
    ["2z3786/4z401/2z8229/8z2022/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0405 : QuadLayer := (.leaf (sunMask% ["2z8916/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0406 : QuadLayer := (.node layer6x4Part0404 layer6x4Part0405)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0407 : QuadLayer := (.leaf (sunMask%
    ["1z4755/8z929/2z6897/2z5520/8z2022/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0408 : QuadLayer := (.leaf (sunMask% ["4z4326/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0409 : QuadLayer := (.node layer6x4Part0407 layer6x4Part0408)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0410 : QuadLayer := (.node layer6x4Part0406 layer6x4Part0409)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0411 : QuadLayer := (.node layer6x4Part0403 layer6x4Part0410)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0412 : QuadLayer := (.node layer6x4Part0396 layer6x4Part0411)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0413 : QuadLayer := (.leaf (sunMask% ["8z16955/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0414 : QuadLayer := (.leaf (sunMask% ["2z8916/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0415 : QuadLayer := (.node layer6x4Part0413 layer6x4Part0414)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0416 : QuadLayer := (.leaf (sunMask% ["2z2165/2z6532/8z11293/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0417 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0418 : QuadLayer := (.node layer6x4Part0416 layer6x4Part0417)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0419 : QuadLayer := (.node layer6x4Part0415 layer6x4Part0418)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0420 : QuadLayer := (.leaf (sunMask%
    ["8z1846/4z5277/1z9460/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0421 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0422 : QuadLayer := (.node layer6x4Part0420 layer6x4Part0421)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0423 : QuadLayer := (.leaf (sunMask% ["4z9025/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0424 : QuadLayer := (.leaf (sunMask% ["4z17282/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0425 : QuadLayer := (.node layer6x4Part0423 layer6x4Part0424)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0426 : QuadLayer := (.node layer6x4Part0422 layer6x4Part0425)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0427 : QuadLayer := (.node layer6x4Part0419 layer6x4Part0426)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0428 : QuadLayer := (.leaf (sunMask% ["8z601/2z4100/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0429 : QuadLayer := (.leaf (sunMask% ["2z611/4z17075/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0430 : QuadLayer := (.node layer6x4Part0428 layer6x4Part0429)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0431 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0432 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0433 : QuadLayer := (.node layer6x4Part0431 layer6x4Part0432)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0434 : QuadLayer := (.node layer6x4Part0430 layer6x4Part0433)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0435 : QuadLayer := (.leaf (sunMask% ["8z3194/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0436 : QuadLayer := (.leaf (sunMask% ["2z19078/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0437 : QuadLayer := (.node layer6x4Part0435 layer6x4Part0436)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0438 : QuadLayer := (.leaf (sunMask%
    ["8z3194/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0439 : QuadLayer := (.leaf (sunMask% ["2z416/4z17/2z6524/2z675/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0440 : QuadLayer := (.node layer6x4Part0438 layer6x4Part0439)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0441 : QuadLayer := (.node layer6x4Part0437 layer6x4Part0440)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0442 : QuadLayer := (.node layer6x4Part0434 layer6x4Part0441)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0443 : QuadLayer := (.node layer6x4Part0427 layer6x4Part0442)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0444 : QuadLayer := (.node layer6x4Part0412 layer6x4Part0443)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0445 : QuadLayer := (.leaf (sunMask% ["2z35/4z14745/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0446 : QuadLayer := (.leaf (sunMask% ["2z6454/2z13108/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0447 : QuadLayer := (.node layer6x4Part0445 layer6x4Part0446)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0448 : QuadLayer := (.leaf (sunMask% ["4z220/8z14524/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0449 : QuadLayer := (.leaf (sunMask%
    ["1z1086/8z2302/8z11176/1z700/2z2646/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0450 : QuadLayer := (.node layer6x4Part0448 layer6x4Part0449)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0451 : QuadLayer := (.node layer6x4Part0447 layer6x4Part0450)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0452 : QuadLayer := (.leaf (sunMask%
    ["4z5750/2z10680/2z4100/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0453 : QuadLayer := (.leaf (sunMask% ["4z10082/2z6992/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0454 : QuadLayer := (.node layer6x4Part0452 layer6x4Part0453)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0455 : QuadLayer := (.leaf (sunMask%
    ["8z5927/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0456 : QuadLayer := (.leaf (sunMask% ["4z20532/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0457 : QuadLayer := (.node layer6x4Part0455 layer6x4Part0456)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0458 : QuadLayer := (.node layer6x4Part0454 layer6x4Part0457)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0459 : QuadLayer := (.node layer6x4Part0451 layer6x4Part0458)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0460 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0461 : QuadLayer := (.leaf (sunMask% ["2z19563/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0462 : QuadLayer := (.node layer6x4Part0460 layer6x4Part0461)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0463 : QuadLayer := (.leaf (sunMask% ["2z976/8z1780/1z4246/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0464 : QuadLayer := (.leaf (sunMask%
    ["8z103/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0465 : QuadLayer := (.node layer6x4Part0463 layer6x4Part0464)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0466 : QuadLayer := (.node layer6x4Part0462 layer6x4Part0465)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0467 : QuadLayer := (.leaf (sunMask%
    ["1z3439/1z1739/1z10971/8z548/1z2645/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0468 : QuadLayer := (.leaf (sunMask%
    ["2z1237/8z542/1z869/1z2501/8z867/108002z6521/8z5139/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0469 : QuadLayer := (.node layer6x4Part0467 layer6x4Part0468)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0470 : QuadLayer := (.leaf (sunMask%
    ["1z3994/1z1381/8z527/1z10801/8z546/4z2647/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0471 : QuadLayer := (.leaf (sunMask%
    ["1z1381/8z3324/4z8509/2z2689/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0472 : QuadLayer := (.node layer6x4Part0470 layer6x4Part0471)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0473 : QuadLayer := (.node layer6x4Part0469 layer6x4Part0472)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0474 : QuadLayer := (.node layer6x4Part0466 layer6x4Part0473)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0475 : QuadLayer := (.node layer6x4Part0459 layer6x4Part0474)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0476 : QuadLayer := (.leaf (sunMask%
    ["2z19307/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0477 : QuadLayer := (.leaf (sunMask%
    ["2z305/1z16/8z1588/8z17395/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0478 : QuadLayer := (.node layer6x4Part0476 layer6x4Part0477)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0479 : QuadLayer := (.leaf (sunMask%
    ["8z9859/2z7535/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0480 : QuadLayer := (.leaf (sunMask% ["4z3718/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0481 : QuadLayer := (.node layer6x4Part0479 layer6x4Part0480)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0482 : QuadLayer := (.node layer6x4Part0478 layer6x4Part0481)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0483 : QuadLayer := (.leaf (sunMask%
    ["1z10745/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0484 : QuadLayer := (.leaf (sunMask% ["4z3128/8z10019/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0485 : QuadLayer := (.node layer6x4Part0483 layer6x4Part0484)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0486 : QuadLayer := (.leaf (sunMask%
    ["8z5276/8z1394/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0487 : QuadLayer := (.leaf (sunMask% ["4z11170/8z5635/8z1394/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0488 : QuadLayer := (.node layer6x4Part0486 layer6x4Part0487)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0489 : QuadLayer := (.node layer6x4Part0485 layer6x4Part0488)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0490 : QuadLayer := (.node layer6x4Part0482 layer6x4Part0489)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0491 : QuadLayer := (.leaf (sunMask% ["2z19307/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0492 : QuadLayer := (.leaf (sunMask% ["1z726/2z12954/2z6352/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0493 : QuadLayer := (.node layer6x4Part0491 layer6x4Part0492)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0494 : QuadLayer := (.leaf (sunMask%
    ["2z468/1z3762/4z9918/2z6352/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0495 : QuadLayer := (.leaf (sunMask% ["2z19861/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0496 : QuadLayer := (.node layer6x4Part0494 layer6x4Part0495)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0497 : QuadLayer := (.node layer6x4Part0493 layer6x4Part0496)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0498 : QuadLayer := (.leaf (sunMask% ["1z9816/2z1289/8z3477/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0499 : QuadLayer := (.leaf (sunMask% ["8z3477/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0500 : QuadLayer := (.node layer6x4Part0498 layer6x4Part0499)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0501 : QuadLayer := (.leaf (sunMask% ["8z645/8z271/8z2777/8z427/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0502 : QuadLayer := (.leaf (sunMask%
    ["4z3196/8z11526/8z3477/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0503 : QuadLayer := (.node layer6x4Part0501 layer6x4Part0502)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0504 : QuadLayer := (.node layer6x4Part0500 layer6x4Part0503)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0505 : QuadLayer := (.node layer6x4Part0497 layer6x4Part0504)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0506 : QuadLayer := (.node layer6x4Part0490 layer6x4Part0505)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0507 : QuadLayer := (.node layer6x4Part0475 layer6x4Part0506)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0508 : QuadLayer := (.node layer6x4Part0444 layer6x4Part0507)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0509 : QuadLayer := (.node layer6x4Part0381 layer6x4Part0508)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0510 : QuadLayer := (.node layer6x4Part0254 layer6x4Part0509)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0511 : QuadLayer := (.leaf (sunMask% ["2z2264/1z991/2z4767/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0512 : QuadLayer := (.leaf (sunMask% ["2z6352/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0513 : QuadLayer := (.node layer6x4Part0511 layer6x4Part0512)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0514 : QuadLayer := (.leaf (sunMask%
    ["4z8246/2z488/2z1182/2z3224/8z3127/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0515 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0516 : QuadLayer := (.node layer6x4Part0514 layer6x4Part0515)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0517 : QuadLayer := (.node layer6x4Part0513 layer6x4Part0516)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0518 : QuadLayer := (.leaf (sunMask% ["1z5759/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0519 : QuadLayer := (.leaf (sunMask% ["4z13148/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0520 : QuadLayer := (.node layer6x4Part0518 layer6x4Part0519)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0521 : QuadLayer := (.leaf (sunMask%
    ["2z6317/1z14185/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0522 : QuadLayer := (.leaf (sunMask%
    ["2001z27/1z729/1z6396/8z1759/8z5270/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0523 : QuadLayer := (.node layer6x4Part0521 layer6x4Part0522)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0524 : QuadLayer := (.node layer6x4Part0520 layer6x4Part0523)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0525 : QuadLayer := (.node layer6x4Part0517 layer6x4Part0524)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0526 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0527 : QuadLayer := (.leaf (sunMask% ["8z2826/2z10117/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0528 : QuadLayer := (.node layer6x4Part0526 layer6x4Part0527)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0529 : QuadLayer := (.leaf (sunMask%
    ["4z106/108z5587/2z14681/200000"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0530 : QuadLayer := (.leaf (sunMask% ["8z1952/2z6209/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0531 : QuadLayer := (.node layer6x4Part0529 layer6x4Part0530)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0532 : QuadLayer := (.node layer6x4Part0528 layer6x4Part0531)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0533 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0534 : QuadLayer := (.leaf (sunMask%
    ["24z154/2z6695/2z10486/4z881/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0535 : QuadLayer := (.node layer6x4Part0533 layer6x4Part0534)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0536 : QuadLayer := (.leaf (sunMask%
    ["2z1957/8z18604/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0537 : QuadLayer := (.leaf (sunMask% ["8z9893/1z5996/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0538 : QuadLayer := (.node layer6x4Part0536 layer6x4Part0537)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0539 : QuadLayer := (.node layer6x4Part0535 layer6x4Part0538)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0540 : QuadLayer := (.node layer6x4Part0532 layer6x4Part0539)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0541 : QuadLayer := (.node layer6x4Part0525 layer6x4Part0540)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0542 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0543 : QuadLayer := (.leaf (sunMask% ["8z3599/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0544 : QuadLayer := (.node layer6x4Part0542 layer6x4Part0543)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0545 : QuadLayer := (.leaf (sunMask% ["4z19660/200000"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0546 : QuadLayer := (.leaf (sunMask% ["4z18050/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0547 : QuadLayer := (.node layer6x4Part0545 layer6x4Part0546)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0548 : QuadLayer := (.node layer6x4Part0544 layer6x4Part0547)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0549 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0550 : QuadLayer := (.leaf (sunMask%
    ["2z10181/4z881/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0551 : QuadLayer := (.node layer6x4Part0549 layer6x4Part0550)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0552 : QuadLayer := (.leaf (sunMask% ["2z3821/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0553 : QuadLayer := (.leaf (sunMask%
    ["8z16521/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0554 : QuadLayer := (.node layer6x4Part0552 layer6x4Part0553)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0555 : QuadLayer := (.node layer6x4Part0551 layer6x4Part0554)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0556 : QuadLayer := (.node layer6x4Part0548 layer6x4Part0555)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0557 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0558 : QuadLayer := (.leaf (sunMask% ["8z20165/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0559 : QuadLayer := (.node layer6x4Part0557 layer6x4Part0558)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0560 : QuadLayer := (.leaf (sunMask%
    ["8z498/4z3889/1z11954/2z3821/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0561 : QuadLayer := (.leaf (sunMask%
    ["8z421/8z322/1z15776/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0562 : QuadLayer := (.node layer6x4Part0560 layer6x4Part0561)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0563 : QuadLayer := (.node layer6x4Part0559 layer6x4Part0562)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0564 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0565 : QuadLayer := (.leaf (sunMask%
    ["8z9101/2z2795/4z4667/8z3599/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0566 : QuadLayer := (.node layer6x4Part0564 layer6x4Part0565)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0567 : QuadLayer := (.leaf (sunMask% ["8z20165/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0568 : QuadLayer := (.leaf (sunMask%
    ["4z1950/8z7831/4z8267/"]))
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0569 : QuadLayer := (.node layer6x4Part0567 layer6x4Part0568)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0570 : QuadLayer := (.node layer6x4Part0566 layer6x4Part0569)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0571 : QuadLayer := (.node layer6x4Part0563 layer6x4Part0570)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0572 : QuadLayer := (.node layer6x4Part0556 layer6x4Part0571)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0573 : QuadLayer := (.node layer6x4Part0541 layer6x4Part0572)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0575 : QuadLayer := (.node layer6x4Part0573 layer6x4Part0574)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0577 : QuadLayer := (.node layer6x4Part0575 layer6x4Part0576)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0579 : QuadLayer := (.node layer6x4Part0577 layer6x4Part0578)
/-- Generated certificate helper. -/
noncomputable def layer6x4Part0580 : QuadLayer := (.node layer6x4Part0510 layer6x4Part0579)

/-- Generated certificate root. -/
noncomputable def L4 : QuadLayer := layer6x4Part0580

end Sun273568.Quad.Prune6
