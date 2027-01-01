/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1Masks
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers1 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite

/-- Four-prime pruning layer `L4` for the quad layers1layer4 case. -/
noncomputable def layer1_4Part0000 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0001 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0002 : QuadLayer := (.node layer1_4Part0000 layer1_4Part0001)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0003 : QuadLayer := (.leaf (sunMask% ["4z1544/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0004 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0005 : QuadLayer := (.node layer1_4Part0003 layer1_4Part0004)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0006 : QuadLayer := (.node layer1_4Part0002 layer1_4Part0005)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0007 : QuadLayer := (.leaf (sunMask%
    ["8z1451/2z4001/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0008 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0009 : QuadLayer := (.node layer1_4Part0007 layer1_4Part0008)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0010 : QuadLayer := (.leaf (sunMask% ["8z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0011 : QuadLayer := (.leaf (sunMask%
    ["8z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0012 : QuadLayer := (.node layer1_4Part0010 layer1_4Part0011)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0013 : QuadLayer := (.node layer1_4Part0009 layer1_4Part0012)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0014 : QuadLayer := (.node layer1_4Part0006 layer1_4Part0013)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0015 : QuadLayer := (.leaf (sunMask% ["8z4602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0016 : QuadLayer := (.leaf (sunMask%
    ["8z4602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0017 : QuadLayer := (.node layer1_4Part0015 layer1_4Part0016)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0018 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0019 : QuadLayer := (.leaf (sunMask% ["8z2351/8z2385/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0020 : QuadLayer := (.node layer1_4Part0018 layer1_4Part0019)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0021 : QuadLayer := (.node layer1_4Part0017 layer1_4Part0020)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0022 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0023 : QuadLayer := (.leaf (sunMask% ["4z5339/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0024 : QuadLayer := (.node layer1_4Part0022 layer1_4Part0023)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0025 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0026 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0027 : QuadLayer := (.node layer1_4Part0025 layer1_4Part0026)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0028 : QuadLayer := (.node layer1_4Part0024 layer1_4Part0027)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0029 : QuadLayer := (.node layer1_4Part0021 layer1_4Part0028)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0030 : QuadLayer := (.node layer1_4Part0014 layer1_4Part0029)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0031 : QuadLayer := (.leaf (sunMask% ["8z4602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0032 : QuadLayer := (.leaf (sunMask% ["8z4602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0033 : QuadLayer := (.node layer1_4Part0031 layer1_4Part0032)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0034 : QuadLayer := (.leaf (sunMask% ["8z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0035 : QuadLayer := (.leaf (sunMask% ["8z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0036 : QuadLayer := (.node layer1_4Part0034 layer1_4Part0035)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0037 : QuadLayer := (.node layer1_4Part0033 layer1_4Part0036)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0038 : QuadLayer := (.leaf (sunMask%
    ["8z1451/2z4001/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0039 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0040 : QuadLayer := (.node layer1_4Part0038 layer1_4Part0039)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0041 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0042 : QuadLayer := (.leaf (sunMask% ["8z2351/8z2385/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0043 : QuadLayer := (.node layer1_4Part0041 layer1_4Part0042)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0044 : QuadLayer := (.node layer1_4Part0040 layer1_4Part0043)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0045 : QuadLayer := (.node layer1_4Part0037 layer1_4Part0044)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0046 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0047 : QuadLayer := (.leaf (sunMask% ["2z4181/4z306/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0048 : QuadLayer := (.node layer1_4Part0046 layer1_4Part0047)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0049 : QuadLayer := (.leaf (sunMask% ["2z4946/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0050 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0051 : QuadLayer := (.node layer1_4Part0049 layer1_4Part0050)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0052 : QuadLayer := (.node layer1_4Part0048 layer1_4Part0051)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0053 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0054 : QuadLayer := (.leaf (sunMask%
    ["8z5512/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0055 : QuadLayer := (.node layer1_4Part0053 layer1_4Part0054)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0056 : QuadLayer := (.leaf (sunMask% ["2z2385/4z364/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0057 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0058 : QuadLayer := (.node layer1_4Part0056 layer1_4Part0057)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0059 : QuadLayer := (.node layer1_4Part0055 layer1_4Part0058)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0060 : QuadLayer := (.node layer1_4Part0052 layer1_4Part0059)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0061 : QuadLayer := (.node layer1_4Part0045 layer1_4Part0060)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0062 : QuadLayer := (.node layer1_4Part0030 layer1_4Part0061)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0063 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0064 : QuadLayer := (.leaf (sunMask% ["2z2075/1z1138/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0065 : QuadLayer := (.node layer1_4Part0063 layer1_4Part0064)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0066 : QuadLayer := (.leaf (sunMask% ["2z3519/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0067 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0068 : QuadLayer := (.node layer1_4Part0066 layer1_4Part0067)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0069 : QuadLayer := (.node layer1_4Part0065 layer1_4Part0068)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0070 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0071 : QuadLayer := (.leaf (sunMask%
    ["8z2565/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0072 : QuadLayer := (.node layer1_4Part0070 layer1_4Part0071)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0073 : QuadLayer := (.leaf (sunMask% ["8z564/4z1165/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0074 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0075 : QuadLayer := (.node layer1_4Part0073 layer1_4Part0074)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0076 : QuadLayer := (.node layer1_4Part0072 layer1_4Part0075)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0077 : QuadLayer := (.node layer1_4Part0069 layer1_4Part0076)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0078 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0079 : QuadLayer := (.leaf (sunMask% ["2z3349/1z1138/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0080 : QuadLayer := (.node layer1_4Part0078 layer1_4Part0079)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0081 : QuadLayer := (.leaf (sunMask%
    ["8z1365/4z364/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0082 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0083 : QuadLayer := (.node layer1_4Part0081 layer1_4Part0082)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0084 : QuadLayer := (.node layer1_4Part0080 layer1_4Part0083)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0085 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0086 : QuadLayer := (.leaf (sunMask%
    ["2z2907/4z306/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0087 : QuadLayer := (.node layer1_4Part0085 layer1_4Part0086)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0088 : QuadLayer := (.leaf (sunMask% ["2z1584/4z1165/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0089 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0090 : QuadLayer := (.node layer1_4Part0088 layer1_4Part0089)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0091 : QuadLayer := (.node layer1_4Part0087 layer1_4Part0090)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0092 : QuadLayer := (.node layer1_4Part0084 layer1_4Part0091)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0093 : QuadLayer := (.node layer1_4Part0077 layer1_4Part0092)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0094 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0095 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0096 : QuadLayer := (.node layer1_4Part0094 layer1_4Part0095)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0097 : QuadLayer := (.leaf (sunMask% ["8z4907/1z1438/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0098 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0099 : QuadLayer := (.node layer1_4Part0097 layer1_4Part0098)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0100 : QuadLayer := (.node layer1_4Part0096 layer1_4Part0099)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0101 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0102 : QuadLayer := (.leaf (sunMask% ["8z653/1z6373/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0103 : QuadLayer := (.node layer1_4Part0101 layer1_4Part0102)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0104 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0105 : QuadLayer := (.leaf (sunMask% ["8z505/8z6345/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0106 : QuadLayer := (.node layer1_4Part0104 layer1_4Part0105)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0107 : QuadLayer := (.node layer1_4Part0103 layer1_4Part0106)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0108 : QuadLayer := (.node layer1_4Part0100 layer1_4Part0107)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0109 : QuadLayer := (.leaf (sunMask%
    ["1z5560/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0110 : QuadLayer := (.leaf (sunMask% ["8z7027/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0111 : QuadLayer := (.node layer1_4Part0109 layer1_4Part0110)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0112 : QuadLayer := (.leaf (sunMask% ["4z2569/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0113 : QuadLayer := (.leaf (sunMask% ["8z6345/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0114 : QuadLayer := (.node layer1_4Part0112 layer1_4Part0113)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0115 : QuadLayer := (.node layer1_4Part0111 layer1_4Part0114)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0116 : QuadLayer := (.leaf (sunMask% ["2z2604/8z4424/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0117 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0118 : QuadLayer := (.node layer1_4Part0116 layer1_4Part0117)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0119 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0120 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0121 : QuadLayer := (.node layer1_4Part0119 layer1_4Part0120)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0122 : QuadLayer := (.node layer1_4Part0118 layer1_4Part0121)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0123 : QuadLayer := (.node layer1_4Part0115 layer1_4Part0122)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0124 : QuadLayer := (.node layer1_4Part0108 layer1_4Part0123)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0125 : QuadLayer := (.node layer1_4Part0093 layer1_4Part0124)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0126 : QuadLayer := (.node layer1_4Part0062 layer1_4Part0125)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0127 : QuadLayer := (.leaf (sunMask% ["2z1468/1z5560/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0128 : QuadLayer := (.leaf (sunMask% ["4z5343/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0129 : QuadLayer := (.node layer1_4Part0127 layer1_4Part0128)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0130 : QuadLayer := (.leaf (sunMask%
    ["2z3867/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0131 : QuadLayer := (.leaf (sunMask% ["8z897/1z2085/2z3867/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0132 : QuadLayer := (.node layer1_4Part0130 layer1_4Part0131)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0133 : QuadLayer := (.node layer1_4Part0129 layer1_4Part0132)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0134 : QuadLayer := (.leaf (sunMask%
    ["4z2652/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0135 : QuadLayer := (.leaf (sunMask% ["8z427/1z3720/4z2652/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0136 : QuadLayer := (.node layer1_4Part0134 layer1_4Part0135)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0137 : QuadLayer := (.leaf (sunMask%
    ["8z3776/4z2569/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0138 : QuadLayer := (.leaf (sunMask% ["8z1982/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0139 : QuadLayer := (.node layer1_4Part0137 layer1_4Part0138)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0140 : QuadLayer := (.node layer1_4Part0136 layer1_4Part0139)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0141 : QuadLayer := (.node layer1_4Part0133 layer1_4Part0140)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0142 : QuadLayer := (.leaf (sunMask%
    ["8z5762/8z81/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0143 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0144 : QuadLayer := (.node layer1_4Part0142 layer1_4Part0143)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0145 : QuadLayer := (.leaf (sunMask% ["1z1837/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0146 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0147 : QuadLayer := (.node layer1_4Part0145 layer1_4Part0146)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0148 : QuadLayer := (.node layer1_4Part0144 layer1_4Part0147)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0149 : QuadLayer := (.leaf (sunMask% ["4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0150 : QuadLayer := (.leaf (sunMask% ["1z4806/4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0151 : QuadLayer := (.node layer1_4Part0149 layer1_4Part0150)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0152 : QuadLayer := (.leaf (sunMask% ["1z1837/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0153 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0154 : QuadLayer := (.node layer1_4Part0152 layer1_4Part0153)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0155 : QuadLayer := (.node layer1_4Part0151 layer1_4Part0154)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0156 : QuadLayer := (.node layer1_4Part0148 layer1_4Part0155)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0157 : QuadLayer := (.node layer1_4Part0141 layer1_4Part0156)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0158 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0159 : QuadLayer := (.leaf (sunMask% ["1z6227/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0160 : QuadLayer := (.node layer1_4Part0158 layer1_4Part0159)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0161 : QuadLayer := (.leaf (sunMask% ["1z1563/1z185/4z1651/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0162 : QuadLayer := (.leaf (sunMask%
    ["4z5765/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0163 : QuadLayer := (.node layer1_4Part0161 layer1_4Part0162)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0164 : QuadLayer := (.node layer1_4Part0160 layer1_4Part0163)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0165 : QuadLayer := (.leaf (sunMask% ["4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0166 : QuadLayer := (.leaf (sunMask% ["4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0167 : QuadLayer := (.node layer1_4Part0165 layer1_4Part0166)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0168 : QuadLayer := (.leaf (sunMask% ["1z1563/1z1837/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0169 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0170 : QuadLayer := (.node layer1_4Part0168 layer1_4Part0169)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0171 : QuadLayer := (.node layer1_4Part0167 layer1_4Part0170)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0172 : QuadLayer := (.node layer1_4Part0164 layer1_4Part0171)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0173 : QuadLayer := (.leaf (sunMask% ["8z5762/8z81/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0174 : QuadLayer := (.leaf (sunMask% ["1z2865/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0175 : QuadLayer := (.node layer1_4Part0173 layer1_4Part0174)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0176 : QuadLayer := (.leaf (sunMask%
    ["1z1837/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0177 : QuadLayer := (.leaf (sunMask% ["1z1353/4z2899/1z2865/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0178 : QuadLayer := (.node layer1_4Part0176 layer1_4Part0177)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0179 : QuadLayer := (.node layer1_4Part0175 layer1_4Part0178)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0180 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0181 : QuadLayer := (.leaf (sunMask% ["8z7239/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0182 : QuadLayer := (.node layer1_4Part0180 layer1_4Part0181)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0183 : QuadLayer := (.leaf (sunMask% ["1z185/4z1651/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0184 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0185 : QuadLayer := (.node layer1_4Part0183 layer1_4Part0184)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0186 : QuadLayer := (.node layer1_4Part0182 layer1_4Part0185)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0187 : QuadLayer := (.node layer1_4Part0179 layer1_4Part0186)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0188 : QuadLayer := (.node layer1_4Part0172 layer1_4Part0187)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0189 : QuadLayer := (.node layer1_4Part0157 layer1_4Part0188)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0190 : QuadLayer := (.leaf (sunMask% ["8z2442/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0191 : QuadLayer := (.leaf (sunMask% ["8z2442/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0192 : QuadLayer := (.node layer1_4Part0190 layer1_4Part0191)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0193 : QuadLayer := (.leaf (sunMask% ["2z174/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0194 : QuadLayer := (.leaf (sunMask% ["1z6732/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0195 : QuadLayer := (.node layer1_4Part0193 layer1_4Part0194)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0196 : QuadLayer := (.node layer1_4Part0192 layer1_4Part0195)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0197 : QuadLayer := (.leaf (sunMask% ["8z2977/1z3654/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0198 : QuadLayer := (.leaf (sunMask% ["1z7037/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0199 : QuadLayer := (.node layer1_4Part0197 layer1_4Part0198)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0200 : QuadLayer := (.leaf (sunMask%
    ["1z7037/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0201 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0202 : QuadLayer := (.node layer1_4Part0200 layer1_4Part0201)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0203 : QuadLayer := (.node layer1_4Part0199 layer1_4Part0202)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0204 : QuadLayer := (.node layer1_4Part0196 layer1_4Part0203)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0205 : QuadLayer := (.leaf (sunMask% ["8z443/1z3654/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0206 : QuadLayer := (.leaf (sunMask% ["8z4098/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0207 : QuadLayer := (.node layer1_4Part0205 layer1_4Part0206)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0208 : QuadLayer := (.leaf (sunMask% ["8z3923/2z174/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0209 : QuadLayer := (.leaf (sunMask%
    ["1z2633/8z3981/4z116/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0210 : QuadLayer := (.node layer1_4Part0208 layer1_4Part0209)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0211 : QuadLayer := (.node layer1_4Part0207 layer1_4Part0210)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0212 : QuadLayer := (.leaf (sunMask% ["8z6632/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0213 : QuadLayer := (.leaf (sunMask%
    ["1z2821/2z4215/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0214 : QuadLayer := (.node layer1_4Part0212 layer1_4Part0213)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0215 : QuadLayer := (.leaf (sunMask% ["1z6220/4z816/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0216 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0217 : QuadLayer := (.node layer1_4Part0215 layer1_4Part0216)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0218 : QuadLayer := (.node layer1_4Part0214 layer1_4Part0217)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0219 : QuadLayer := (.node layer1_4Part0211 layer1_4Part0218)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0220 : QuadLayer := (.node layer1_4Part0204 layer1_4Part0219)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0221 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0222 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0223 : QuadLayer := (.node layer1_4Part0221 layer1_4Part0222)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0224 : QuadLayer := (.leaf (sunMask% ["4z816/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0225 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0226 : QuadLayer := (.node layer1_4Part0224 layer1_4Part0225)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0227 : QuadLayer := (.node layer1_4Part0223 layer1_4Part0226)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0228 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0229 : QuadLayer := (.leaf (sunMask% ["2z4215/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0230 : QuadLayer := (.node layer1_4Part0228 layer1_4Part0229)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0231 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0232 : QuadLayer := (.leaf (sunMask% ["4z116/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0233 : QuadLayer := (.node layer1_4Part0231 layer1_4Part0232)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0234 : QuadLayer := (.node layer1_4Part0230 layer1_4Part0233)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0235 : QuadLayer := (.node layer1_4Part0227 layer1_4Part0234)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0236 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0237 : QuadLayer := (.leaf (sunMask% ["1z800/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0238 : QuadLayer := (.node layer1_4Part0236 layer1_4Part0237)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0239 : QuadLayer := (.leaf (sunMask% ["1z3975/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0240 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0241 : QuadLayer := (.node layer1_4Part0239 layer1_4Part0240)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0242 : QuadLayer := (.node layer1_4Part0238 layer1_4Part0241)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0243 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0244 : QuadLayer := (.leaf (sunMask% ["2z5294/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0245 : QuadLayer := (.node layer1_4Part0243 layer1_4Part0244)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0246 : QuadLayer := (.leaf (sunMask% ["4z502/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0247 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0248 : QuadLayer := (.node layer1_4Part0246 layer1_4Part0247)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0249 : QuadLayer := (.node layer1_4Part0245 layer1_4Part0248)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0250 : QuadLayer := (.node layer1_4Part0242 layer1_4Part0249)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0251 : QuadLayer := (.node layer1_4Part0235 layer1_4Part0250)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0252 : QuadLayer := (.node layer1_4Part0220 layer1_4Part0251)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0253 : QuadLayer := (.node layer1_4Part0189 layer1_4Part0252)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0254 : QuadLayer := (.node layer1_4Part0126 layer1_4Part0253)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0255 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0256 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0257 : QuadLayer := (.node layer1_4Part0255 layer1_4Part0256)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0258 : QuadLayer := (.leaf (sunMask%
    ["1z3472/4z502/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0259 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0260 : QuadLayer := (.node layer1_4Part0258 layer1_4Part0259)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0261 : QuadLayer := (.node layer1_4Part0257 layer1_4Part0260)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0262 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0263 : QuadLayer := (.leaf (sunMask%
    ["2z4493/1z800/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0264 : QuadLayer := (.node layer1_4Part0262 layer1_4Part0263)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0265 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0266 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0267 : QuadLayer := (.node layer1_4Part0265 layer1_4Part0266)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0268 : QuadLayer := (.node layer1_4Part0264 layer1_4Part0267)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0269 : QuadLayer := (.node layer1_4Part0261 layer1_4Part0268)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0270 : QuadLayer := (.leaf (sunMask%
    ["2z4878/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0271 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0272 : QuadLayer := (.node layer1_4Part0270 layer1_4Part0271)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0273 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0274 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0275 : QuadLayer := (.node layer1_4Part0273 layer1_4Part0274)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0276 : QuadLayer := (.node layer1_4Part0272 layer1_4Part0275)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0277 : QuadLayer := (.leaf (sunMask%
    ["2z4878/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0278 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0279 : QuadLayer := (.node layer1_4Part0277 layer1_4Part0278)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0280 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0281 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0282 : QuadLayer := (.node layer1_4Part0280 layer1_4Part0281)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0283 : QuadLayer := (.node layer1_4Part0279 layer1_4Part0282)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0284 : QuadLayer := (.node layer1_4Part0276 layer1_4Part0283)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0285 : QuadLayer := (.node layer1_4Part0269 layer1_4Part0284)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0286 : QuadLayer := (.leaf (sunMask% ["2z1018/4z5546/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0287 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0288 : QuadLayer := (.node layer1_4Part0286 layer1_4Part0287)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0289 : QuadLayer := (.leaf (sunMask%
    ["1z4191/2z998/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0290 : QuadLayer := (.leaf (sunMask% ["1z5331/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0291 : QuadLayer := (.node layer1_4Part0289 layer1_4Part0290)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0292 : QuadLayer := (.node layer1_4Part0288 layer1_4Part0291)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0293 : QuadLayer := (.leaf (sunMask%
    ["8z2002/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0294 : QuadLayer := (.leaf (sunMask% ["8z1450/8z1963/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0295 : QuadLayer := (.node layer1_4Part0293 layer1_4Part0294)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0296 : QuadLayer := (.leaf (sunMask% ["1z5190/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0297 : QuadLayer := (.leaf (sunMask% ["1z2838/4z2492/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0298 : QuadLayer := (.node layer1_4Part0296 layer1_4Part0297)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0299 : QuadLayer := (.node layer1_4Part0295 layer1_4Part0298)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0300 : QuadLayer := (.node layer1_4Part0292 layer1_4Part0299)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0301 : QuadLayer := (.leaf (sunMask%
    ["1z676/4z622/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0302 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0303 : QuadLayer := (.node layer1_4Part0301 layer1_4Part0302)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0304 : QuadLayer := (.leaf (sunMask% ["2z301/4z696/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0305 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0306 : QuadLayer := (.node layer1_4Part0304 layer1_4Part0305)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0307 : QuadLayer := (.node layer1_4Part0303 layer1_4Part0306)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0308 : QuadLayer := (.leaf (sunMask% ["8z1379/4z622/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0309 : QuadLayer := (.leaf (sunMask% ["8z1963/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0310 : QuadLayer := (.node layer1_4Part0308 layer1_4Part0309)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0311 : QuadLayer := (.leaf (sunMask% ["4z1651/2z4157/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0312 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0313 : QuadLayer := (.node layer1_4Part0311 layer1_4Part0312)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0314 : QuadLayer := (.node layer1_4Part0310 layer1_4Part0313)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0315 : QuadLayer := (.node layer1_4Part0307 layer1_4Part0314)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0316 : QuadLayer := (.node layer1_4Part0300 layer1_4Part0315)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0317 : QuadLayer := (.node layer1_4Part0285 layer1_4Part0316)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0318 : QuadLayer := (.leaf (sunMask% ["2z6565/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0319 : QuadLayer := (.leaf (sunMask% ["8z3414/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0320 : QuadLayer := (.node layer1_4Part0318 layer1_4Part0319)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0321 : QuadLayer := (.leaf (sunMask%
    ["4z696/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0322 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0323 : QuadLayer := (.node layer1_4Part0321 layer1_4Part0322)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0324 : QuadLayer := (.node layer1_4Part0320 layer1_4Part0323)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0325 : QuadLayer := (.leaf (sunMask% ["1z1299/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0326 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0327 : QuadLayer := (.node layer1_4Part0325 layer1_4Part0326)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0328 : QuadLayer := (.leaf (sunMask% ["4z5809/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0329 : QuadLayer := (.leaf (sunMask% ["4z2492/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0330 : QuadLayer := (.node layer1_4Part0328 layer1_4Part0329)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0331 : QuadLayer := (.node layer1_4Part0327 layer1_4Part0330)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0332 : QuadLayer := (.node layer1_4Part0324 layer1_4Part0331)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0333 : QuadLayer := (.leaf (sunMask% ["4z5492/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0334 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0335 : QuadLayer := (.node layer1_4Part0333 layer1_4Part0334)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0336 : QuadLayer := (.leaf (sunMask% ["1z6932/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0337 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0338 : QuadLayer := (.node layer1_4Part0336 layer1_4Part0337)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0339 : QuadLayer := (.node layer1_4Part0335 layer1_4Part0338)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0340 : QuadLayer := (.leaf (sunMask% ["4z5492/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0341 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0342 : QuadLayer := (.node layer1_4Part0340 layer1_4Part0341)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0343 : QuadLayer := (.leaf (sunMask%
    ["2z5926/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0344 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0345 : QuadLayer := (.node layer1_4Part0343 layer1_4Part0344)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0346 : QuadLayer := (.node layer1_4Part0342 layer1_4Part0345)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0347 : QuadLayer := (.node layer1_4Part0339 layer1_4Part0346)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0348 : QuadLayer := (.node layer1_4Part0332 layer1_4Part0347)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0349 : QuadLayer := (.leaf (sunMask% ["2z6115/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0350 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0351 : QuadLayer := (.node layer1_4Part0349 layer1_4Part0350)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0352 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0353 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0354 : QuadLayer := (.node layer1_4Part0352 layer1_4Part0353)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0355 : QuadLayer := (.node layer1_4Part0351 layer1_4Part0354)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0356 : QuadLayer := (.leaf (sunMask% ["4z4782/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0357 : QuadLayer := (.leaf (sunMask% ["4z1020/4z4782/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0358 : QuadLayer := (.node layer1_4Part0356 layer1_4Part0357)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0359 : QuadLayer := (.leaf (sunMask% ["4z4782/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0360 : QuadLayer := (.leaf (sunMask%
    ["4z1020/4z1785/1z2996/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0361 : QuadLayer := (.node layer1_4Part0359 layer1_4Part0360)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0362 : QuadLayer := (.node layer1_4Part0358 layer1_4Part0361)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0363 : QuadLayer := (.node layer1_4Part0355 layer1_4Part0362)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0364 : QuadLayer := (.leaf (sunMask% ["8z2757/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0365 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0366 : QuadLayer := (.node layer1_4Part0364 layer1_4Part0365)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0367 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0368 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0369 : QuadLayer := (.node layer1_4Part0367 layer1_4Part0368)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0370 : QuadLayer := (.node layer1_4Part0366 layer1_4Part0369)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0371 : QuadLayer := (.leaf (sunMask% ["8z2757/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0372 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0373 : QuadLayer := (.node layer1_4Part0371 layer1_4Part0372)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0374 : QuadLayer := (.leaf (sunMask% ["1z6932/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0375 : QuadLayer := (.leaf (sunMask% ["1z2996/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0376 : QuadLayer := (.node layer1_4Part0374 layer1_4Part0375)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0377 : QuadLayer := (.node layer1_4Part0373 layer1_4Part0376)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0378 : QuadLayer := (.node layer1_4Part0370 layer1_4Part0377)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0379 : QuadLayer := (.node layer1_4Part0363 layer1_4Part0378)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0380 : QuadLayer := (.node layer1_4Part0348 layer1_4Part0379)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0381 : QuadLayer := (.node layer1_4Part0317 layer1_4Part0380)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0382 : QuadLayer := (.leaf (sunMask% ["2z5950/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0383 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0384 : QuadLayer := (.node layer1_4Part0382 layer1_4Part0383)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0385 : QuadLayer := (.leaf (sunMask% ["1z760/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0386 : QuadLayer := (.leaf (sunMask% ["2z646/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0387 : QuadLayer := (.node layer1_4Part0385 layer1_4Part0386)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0388 : QuadLayer := (.node layer1_4Part0384 layer1_4Part0387)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0389 : QuadLayer := (.leaf (sunMask% ["8z5201/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0390 : QuadLayer := (.leaf (sunMask% ["2z1042/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0391 : QuadLayer := (.node layer1_4Part0389 layer1_4Part0390)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0392 : QuadLayer := (.leaf (sunMask% ["1z2029/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0393 : QuadLayer := (.leaf (sunMask% ["2z646/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0394 : QuadLayer := (.node layer1_4Part0392 layer1_4Part0393)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0395 : QuadLayer := (.node layer1_4Part0391 layer1_4Part0394)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0396 : QuadLayer := (.node layer1_4Part0388 layer1_4Part0395)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0397 : QuadLayer := (.leaf (sunMask% ["8z1693/1z3061/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0398 : QuadLayer := (.leaf (sunMask% ["1z6353/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0399 : QuadLayer := (.node layer1_4Part0397 layer1_4Part0398)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0400 : QuadLayer := (.leaf (sunMask% ["2z273/2z5369/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0401 : QuadLayer := (.leaf (sunMask%
    ["2z7005/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0402 : QuadLayer := (.node layer1_4Part0400 layer1_4Part0401)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0403 : QuadLayer := (.node layer1_4Part0399 layer1_4Part0402)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0404 : QuadLayer := (.leaf (sunMask% ["8z3932/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0405 : QuadLayer := (.leaf (sunMask%
    ["2z1042/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0406 : QuadLayer := (.node layer1_4Part0404 layer1_4Part0405)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0407 : QuadLayer := (.leaf (sunMask% ["8z4887/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0408 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0409 : QuadLayer := (.node layer1_4Part0407 layer1_4Part0408)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0410 : QuadLayer := (.node layer1_4Part0406 layer1_4Part0409)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0411 : QuadLayer := (.node layer1_4Part0403 layer1_4Part0410)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0412 : QuadLayer := (.node layer1_4Part0396 layer1_4Part0411)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0413 : QuadLayer := (.leaf (sunMask% ["2z2463/8z1693/1z3061/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0414 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0415 : QuadLayer := (.node layer1_4Part0413 layer1_4Part0414)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0416 : QuadLayer := (.leaf (sunMask% ["2z2733/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0417 : QuadLayer := (.leaf (sunMask% ["2z7005/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0418 : QuadLayer := (.node layer1_4Part0416 layer1_4Part0417)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0419 : QuadLayer := (.node layer1_4Part0415 layer1_4Part0418)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0420 : QuadLayer := (.leaf (sunMask%
    ["1z3838/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0421 : QuadLayer := (.leaf (sunMask% ["1z6353/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0422 : QuadLayer := (.node layer1_4Part0420 layer1_4Part0421)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0423 : QuadLayer := (.leaf (sunMask%
    ["8z512/2z273/2z5369/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0424 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0425 : QuadLayer := (.node layer1_4Part0423 layer1_4Part0424)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0426 : QuadLayer := (.node layer1_4Part0422 layer1_4Part0425)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0427 : QuadLayer := (.node layer1_4Part0419 layer1_4Part0426)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0428 : QuadLayer := (.leaf (sunMask% ["2z294/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0429 : QuadLayer := (.leaf (sunMask% ["4z3365/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0430 : QuadLayer := (.node layer1_4Part0428 layer1_4Part0429)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0431 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0432 : QuadLayer := (.leaf (sunMask%
    ["8z2738/8z2112/8z897/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0433 : QuadLayer := (.node layer1_4Part0431 layer1_4Part0432)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0434 : QuadLayer := (.node layer1_4Part0430 layer1_4Part0433)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0435 : QuadLayer := (.leaf (sunMask% ["1z4308/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0436 : QuadLayer := (.leaf (sunMask%
    ["8z3731/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0437 : QuadLayer := (.node layer1_4Part0435 layer1_4Part0436)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0438 : QuadLayer := (.leaf (sunMask% ["2z4991/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0439 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0440 : QuadLayer := (.node layer1_4Part0438 layer1_4Part0439)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0441 : QuadLayer := (.node layer1_4Part0437 layer1_4Part0440)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0442 : QuadLayer := (.node layer1_4Part0434 layer1_4Part0441)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0443 : QuadLayer := (.node layer1_4Part0427 layer1_4Part0442)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0444 : QuadLayer := (.node layer1_4Part0412 layer1_4Part0443)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0445 : QuadLayer := (.leaf (sunMask% ["1z672/8z5068/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0446 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0447 : QuadLayer := (.node layer1_4Part0445 layer1_4Part0446)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0448 : QuadLayer := (.leaf (sunMask%
    ["2z4991/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0449 : QuadLayer := (.leaf (sunMask% ["2z1733/1z751/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0450 : QuadLayer := (.node layer1_4Part0448 layer1_4Part0449)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0451 : QuadLayer := (.node layer1_4Part0447 layer1_4Part0450)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0452 : QuadLayer := (.leaf (sunMask%
    ["8z4773/2z294/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0453 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0454 : QuadLayer := (.node layer1_4Part0452 layer1_4Part0453)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0455 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0456 : QuadLayer := (.leaf (sunMask%
    ["8z524/2z1263/8z1221/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0457 : QuadLayer := (.node layer1_4Part0455 layer1_4Part0456)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0458 : QuadLayer := (.node layer1_4Part0454 layer1_4Part0457)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0459 : QuadLayer := (.node layer1_4Part0451 layer1_4Part0458)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0460 : QuadLayer := (.leaf (sunMask% ["1z5741/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0461 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0462 : QuadLayer := (.node layer1_4Part0460 layer1_4Part0461)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0463 : QuadLayer := (.leaf (sunMask% ["1z1346/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0464 : QuadLayer := (.leaf (sunMask% ["8z4527/8z927/2z293/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0465 : QuadLayer := (.node layer1_4Part0463 layer1_4Part0464)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0466 : QuadLayer := (.node layer1_4Part0462 layer1_4Part0465)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0467 : QuadLayer := (.leaf (sunMask% ["1z1991/4z2316/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0468 : QuadLayer := (.leaf (sunMask%
    ["8z365/4z1048/4z2316/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0469 : QuadLayer := (.node layer1_4Part0467 layer1_4Part0468)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0470 : QuadLayer := (.leaf (sunMask% ["4z2316/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0471 : QuadLayer := (.leaf (sunMask%
    ["4z2022/2z293/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0472 : QuadLayer := (.node layer1_4Part0470 layer1_4Part0471)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0473 : QuadLayer := (.node layer1_4Part0469 layer1_4Part0472)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0474 : QuadLayer := (.node layer1_4Part0466 layer1_4Part0473)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0475 : QuadLayer := (.node layer1_4Part0459 layer1_4Part0474)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0476 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0477 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0478 : QuadLayer := (.node layer1_4Part0476 layer1_4Part0477)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0479 : QuadLayer := (.leaf (sunMask% ["8z89/1z7073/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0480 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0481 : QuadLayer := (.node layer1_4Part0479 layer1_4Part0480)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0482 : QuadLayer := (.node layer1_4Part0478 layer1_4Part0481)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0483 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0484 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0485 : QuadLayer := (.node layer1_4Part0483 layer1_4Part0484)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0486 : QuadLayer := (.leaf (sunMask% ["8z89/1z4908/4z2164/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0487 : QuadLayer := (.leaf (sunMask% ["8z1354/1z3056/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0488 : QuadLayer := (.node layer1_4Part0486 layer1_4Part0487)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0489 : QuadLayer := (.node layer1_4Part0485 layer1_4Part0488)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0490 : QuadLayer := (.node layer1_4Part0482 layer1_4Part0489)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0491 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0492 : QuadLayer := (.leaf (sunMask% ["4z774/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0493 : QuadLayer := (.node layer1_4Part0491 layer1_4Part0492)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0494 : QuadLayer := (.leaf (sunMask%
    ["4z251/1z522/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0495 : QuadLayer := (.leaf (sunMask% ["1z3804/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0496 : QuadLayer := (.node layer1_4Part0494 layer1_4Part0495)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0497 : QuadLayer := (.node layer1_4Part0493 layer1_4Part0496)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0498 : QuadLayer := (.leaf (sunMask%
    ["2z681/1z2033/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0499 : QuadLayer := (.leaf (sunMask% ["2z2715/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0500 : QuadLayer := (.node layer1_4Part0498 layer1_4Part0499)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0501 : QuadLayer := (.leaf (sunMask% ["2z2715/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0502 : QuadLayer := (.leaf (sunMask% ["8z1695/2z681/1z2033/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0503 : QuadLayer := (.node layer1_4Part0501 layer1_4Part0502)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0504 : QuadLayer := (.node layer1_4Part0500 layer1_4Part0503)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0505 : QuadLayer := (.node layer1_4Part0497 layer1_4Part0504)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0506 : QuadLayer := (.node layer1_4Part0490 layer1_4Part0505)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0507 : QuadLayer := (.node layer1_4Part0475 layer1_4Part0506)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0508 : QuadLayer := (.node layer1_4Part0444 layer1_4Part0507)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0509 : QuadLayer := (.node layer1_4Part0381 layer1_4Part0508)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0510 : QuadLayer := (.node layer1_4Part0254 layer1_4Part0509)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0511 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0512 : QuadLayer := (.leaf (sunMask% ["4z774/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0513 : QuadLayer := (.node layer1_4Part0511 layer1_4Part0512)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0514 : QuadLayer := (.leaf (sunMask%
    ["4z1389/4z774/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0515 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0516 : QuadLayer := (.node layer1_4Part0514 layer1_4Part0515)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0517 : QuadLayer := (.node layer1_4Part0513 layer1_4Part0516)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0518 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0519 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0520 : QuadLayer := (.node layer1_4Part0518 layer1_4Part0519)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0521 : QuadLayer := (.leaf (sunMask% ["1z522/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0522 : QuadLayer := (.leaf (sunMask% ["1z3056/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0523 : QuadLayer := (.node layer1_4Part0521 layer1_4Part0522)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0524 : QuadLayer := (.node layer1_4Part0520 layer1_4Part0523)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0525 : QuadLayer := (.node layer1_4Part0517 layer1_4Part0524)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0526 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0527 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0528 : QuadLayer := (.node layer1_4Part0526 layer1_4Part0527)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0529 : QuadLayer := (.leaf (sunMask% ["2z3023/2z1915/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0530 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0531 : QuadLayer := (.node layer1_4Part0529 layer1_4Part0530)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0532 : QuadLayer := (.node layer1_4Part0528 layer1_4Part0531)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0533 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0534 : QuadLayer := (.leaf (sunMask% ["4z272/1z3066/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0535 : QuadLayer := (.node layer1_4Part0533 layer1_4Part0534)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0536 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0537 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0538 : QuadLayer := (.node layer1_4Part0536 layer1_4Part0537)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0539 : QuadLayer := (.node layer1_4Part0535 layer1_4Part0538)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0540 : QuadLayer := (.node layer1_4Part0532 layer1_4Part0539)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0541 : QuadLayer := (.node layer1_4Part0525 layer1_4Part0540)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0542 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0543 : QuadLayer := (.leaf (sunMask% ["4z4632/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0544 : QuadLayer := (.node layer1_4Part0542 layer1_4Part0543)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0545 : QuadLayer := (.leaf (sunMask%
    ["2z1915/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0546 : QuadLayer := (.leaf (sunMask% ["2z5605/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0547 : QuadLayer := (.node layer1_4Part0545 layer1_4Part0546)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0548 : QuadLayer := (.node layer1_4Part0544 layer1_4Part0547)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0549 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0550 : QuadLayer := (.leaf (sunMask%
    ["4z3339/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0551 : QuadLayer := (.node layer1_4Part0549 layer1_4Part0550)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0552 : QuadLayer := (.leaf (sunMask% ["2z2895/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0553 : QuadLayer := (.leaf (sunMask% ["2z5605/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0554 : QuadLayer := (.node layer1_4Part0552 layer1_4Part0553)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0555 : QuadLayer := (.node layer1_4Part0551 layer1_4Part0554)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0556 : QuadLayer := (.node layer1_4Part0548 layer1_4Part0555)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0557 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0558 : QuadLayer := (.leaf (sunMask% ["2z5651/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0559 : QuadLayer := (.node layer1_4Part0557 layer1_4Part0558)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0560 : QuadLayer := (.leaf (sunMask%
    ["2z2755/2z2895/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0561 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0562 : QuadLayer := (.node layer1_4Part0560 layer1_4Part0561)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0563 : QuadLayer := (.node layer1_4Part0559 layer1_4Part0562)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0564 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0565 : QuadLayer := (.leaf (sunMask%
    ["2z1018/4z4632/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0566 : QuadLayer := (.node layer1_4Part0564 layer1_4Part0565)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0567 : QuadLayer := (.leaf (sunMask% ["2z5651/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0568 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0569 : QuadLayer := (.node layer1_4Part0567 layer1_4Part0568)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0570 : QuadLayer := (.node layer1_4Part0566 layer1_4Part0569)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0571 : QuadLayer := (.node layer1_4Part0563 layer1_4Part0570)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0572 : QuadLayer := (.node layer1_4Part0556 layer1_4Part0571)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0573 : QuadLayer := (.node layer1_4Part0541 layer1_4Part0572)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0575 : QuadLayer := (.node layer1_4Part0573 layer1_4Part0574)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0577 : QuadLayer := (.node layer1_4Part0575 layer1_4Part0576)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0579 : QuadLayer := (.node layer1_4Part0577 layer1_4Part0578)
/-- Generated certificate helper. -/
noncomputable def layer1_4Part0580 : QuadLayer := (.node layer1_4Part0510 layer1_4Part0579)

/-- Generated certificate root. -/
noncomputable def L4 : QuadLayer := layer1_4Part0580

end Sun273568.Quad.Prune1
