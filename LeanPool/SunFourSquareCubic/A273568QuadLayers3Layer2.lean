/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3Masks
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers3 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite

/-- Four-prime pruning layer `L2` for the quad layers3layer2 case. -/
noncomputable def layer3x2Part0000 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0001 : QuadLayer := (.leaf (sunMask%
    ["4z14453/4z443/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0002 : QuadLayer := (.node layer3x2Part0000 layer3x2Part0001)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0003 : QuadLayer := (.leaf (sunMask% ["1z3580/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0004 : QuadLayer := (.leaf (sunMask% ["1z6899/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0005 : QuadLayer := (.node layer3x2Part0003 layer3x2Part0004)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0006 : QuadLayer := (.node layer3x2Part0002 layer3x2Part0005)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0007 : QuadLayer := (.leaf (sunMask% ["1z40/8z11406/2z823/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0008 : QuadLayer := (.leaf (sunMask% ["2z16276/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0009 : QuadLayer := (.node layer3x2Part0007 layer3x2Part0008)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0010 : QuadLayer := (.leaf (sunMask% ["2z1250/4z3381/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0011 : QuadLayer := (.leaf (sunMask% ["2z4632/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0012 : QuadLayer := (.node layer3x2Part0010 layer3x2Part0011)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0013 : QuadLayer := (.node layer3x2Part0009 layer3x2Part0012)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0014 : QuadLayer := (.node layer3x2Part0006 layer3x2Part0013)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0015 : QuadLayer := (.leaf (sunMask% ["2z10511/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0016 : QuadLayer := (.leaf (sunMask% ["4z919/2z10511/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0017 : QuadLayer := (.node layer3x2Part0015 layer3x2Part0016)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0018 : QuadLayer := (.leaf (sunMask% ["1z15945/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0019 : QuadLayer := (.leaf (sunMask% ["2z39/1z952/8z2579/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0020 : QuadLayer := (.node layer3x2Part0018 layer3x2Part0019)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0021 : QuadLayer := (.node layer3x2Part0017 layer3x2Part0020)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0022 : QuadLayer := (.leaf (sunMask% ["1z12812/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0023 : QuadLayer := (.leaf (sunMask% ["8z12280/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0024 : QuadLayer := (.node layer3x2Part0022 layer3x2Part0023)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0025 : QuadLayer := (.leaf (sunMask%
    ["4z15103/4z119/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0026 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0027 : QuadLayer := (.node layer3x2Part0025 layer3x2Part0026)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0028 : QuadLayer := (.node layer3x2Part0024 layer3x2Part0027)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0029 : QuadLayer := (.node layer3x2Part0021 layer3x2Part0028)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0030 : QuadLayer := (.node layer3x2Part0014 layer3x2Part0029)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0031 : QuadLayer := (.leaf (sunMask%
    ["2z10511/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0032 : QuadLayer := (.leaf (sunMask% ["2z10511/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0033 : QuadLayer := (.node layer3x2Part0031 layer3x2Part0032)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0034 : QuadLayer := (.leaf (sunMask% ["2z4632/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0035 : QuadLayer := (.leaf (sunMask% ["2z4632/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0036 : QuadLayer := (.node layer3x2Part0034 layer3x2Part0035)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0037 : QuadLayer := (.node layer3x2Part0033 layer3x2Part0036)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0038 : QuadLayer := (.leaf (sunMask% ["2z10200/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0039 : QuadLayer := (.leaf (sunMask%
    ["8z326/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0040 : QuadLayer := (.node layer3x2Part0038 layer3x2Part0039)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0041 : QuadLayer := (.leaf (sunMask% ["8z326/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0042 : QuadLayer := (.leaf (sunMask% ["2z4110/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0043 : QuadLayer := (.node layer3x2Part0041 layer3x2Part0042)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0044 : QuadLayer := (.node layer3x2Part0040 layer3x2Part0043)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0045 : QuadLayer := (.node layer3x2Part0037 layer3x2Part0044)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0046 : QuadLayer := (.leaf (sunMask% ["8z3927/8z6305/8z700/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0047 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0048 : QuadLayer := (.node layer3x2Part0046 layer3x2Part0047)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0049 : QuadLayer := (.leaf (sunMask% ["2z14788/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0050 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0051 : QuadLayer := (.node layer3x2Part0049 layer3x2Part0050)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0052 : QuadLayer := (.node layer3x2Part0048 layer3x2Part0051)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0053 : QuadLayer := (.leaf (sunMask%
    ["4z2815/4z7602/4z819/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0054 : QuadLayer := (.leaf (sunMask% ["2z16303/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0055 : QuadLayer := (.node layer3x2Part0053 layer3x2Part0054)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0056 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0057 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0058 : QuadLayer := (.node layer3x2Part0056 layer3x2Part0057)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0059 : QuadLayer := (.node layer3x2Part0055 layer3x2Part0058)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0060 : QuadLayer := (.node layer3x2Part0052 layer3x2Part0059)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0061 : QuadLayer := (.node layer3x2Part0045 layer3x2Part0060)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0062 : QuadLayer := (.node layer3x2Part0030 layer3x2Part0061)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0063 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0064 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0065 : QuadLayer := (.node layer3x2Part0063 layer3x2Part0064)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0066 : QuadLayer := (.leaf (sunMask%
    ["8z15978/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0067 : QuadLayer := (.leaf (sunMask% ["1z1462/8z4424/4z2576/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0068 : QuadLayer := (.node layer3x2Part0066 layer3x2Part0067)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0069 : QuadLayer := (.node layer3x2Part0065 layer3x2Part0068)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0070 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0071 : QuadLayer := (.leaf (sunMask% ["8z14027/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0072 : QuadLayer := (.node layer3x2Part0070 layer3x2Part0071)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0073 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0074 : QuadLayer := (.leaf (sunMask%
    ["4z278/8z8253/8z2697/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0075 : QuadLayer := (.node layer3x2Part0073 layer3x2Part0074)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0076 : QuadLayer := (.node layer3x2Part0072 layer3x2Part0075)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0077 : QuadLayer := (.node layer3x2Part0069 layer3x2Part0076)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0078 : QuadLayer := (.leaf (sunMask% ["1z5530/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0079 : QuadLayer := (.leaf (sunMask% ["2z7290/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0080 : QuadLayer := (.node layer3x2Part0078 layer3x2Part0079)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0081 : QuadLayer := (.leaf (sunMask% ["2z6208/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0082 : QuadLayer := (.leaf (sunMask%
    ["4z9185/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0083 : QuadLayer := (.node layer3x2Part0081 layer3x2Part0082)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0084 : QuadLayer := (.node layer3x2Part0080 layer3x2Part0083)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0085 : QuadLayer := (.leaf (sunMask% ["8z3776/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0086 : QuadLayer := (.leaf (sunMask% ["1z10237/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0087 : QuadLayer := (.node layer3x2Part0085 layer3x2Part0086)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0088 : QuadLayer := (.leaf (sunMask% ["4z3916/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0089 : QuadLayer := (.leaf (sunMask% ["8z12023/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0090 : QuadLayer := (.node layer3x2Part0088 layer3x2Part0089)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0091 : QuadLayer := (.node layer3x2Part0087 layer3x2Part0090)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0092 : QuadLayer := (.node layer3x2Part0084 layer3x2Part0091)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0093 : QuadLayer := (.node layer3x2Part0077 layer3x2Part0092)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0094 : QuadLayer := (.leaf (sunMask% ["1z946/2z3065/8z8944/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0095 : QuadLayer := (.leaf (sunMask%
    ["1z89/2z10242/4z61/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0096 : QuadLayer := (.node layer3x2Part0094 layer3x2Part0095)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0097 : QuadLayer := (.leaf (sunMask% ["8z8941/4z3331/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0098 : QuadLayer := (.leaf (sunMask%
    ["2z10492/4z61/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0099 : QuadLayer := (.node layer3x2Part0097 layer3x2Part0098)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0100 : QuadLayer := (.node layer3x2Part0096 layer3x2Part0099)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0101 : QuadLayer := (.leaf (sunMask% ["4z3819/4z4835/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0102 : QuadLayer := (.leaf (sunMask%
    ["8z1373/2z3113/1z11516/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0103 : QuadLayer := (.node layer3x2Part0101 layer3x2Part0102)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0104 : QuadLayer := (.leaf (sunMask% ["1z6859/4z6167/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0105 : QuadLayer := (.leaf (sunMask%
    ["8z1225/4z10158/1z4344/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0106 : QuadLayer := (.node layer3x2Part0104 layer3x2Part0105)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0107 : QuadLayer := (.node layer3x2Part0103 layer3x2Part0106)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0108 : QuadLayer := (.node layer3x2Part0100 layer3x2Part0107)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0109 : QuadLayer := (.leaf (sunMask% ["4z7027/8z5094/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0110 : QuadLayer := (.leaf (sunMask%
    ["8z10759/1z17/4z4188/8z1037/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0111 : QuadLayer := (.node layer3x2Part0109 layer3x2Part0110)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0112 : QuadLayer := (.leaf (sunMask%
    ["8z2905/4z4435/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0113 : QuadLayer := (.leaf (sunMask%
    ["4z7292/2z16/4z5489/1z1703/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0114 : QuadLayer := (.node layer3x2Part0112 layer3x2Part0113)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0115 : QuadLayer := (.node layer3x2Part0111 layer3x2Part0114)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0116 : QuadLayer := (.leaf (sunMask% ["2z5650/8z4521/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0117 : QuadLayer := (.leaf (sunMask% ["2z2980/2z508/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0118 : QuadLayer := (.node layer3x2Part0116 layer3x2Part0117)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0119 : QuadLayer := (.leaf (sunMask%
    ["2z1879/1z32/8z4757/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0120 : QuadLayer := (.leaf (sunMask% ["8z690/1z2584/2z508/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0121 : QuadLayer := (.node layer3x2Part0119 layer3x2Part0120)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0122 : QuadLayer := (.node layer3x2Part0118 layer3x2Part0121)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0123 : QuadLayer := (.node layer3x2Part0115 layer3x2Part0122)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0124 : QuadLayer := (.node layer3x2Part0108 layer3x2Part0123)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0125 : QuadLayer := (.node layer3x2Part0093 layer3x2Part0124)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0126 : QuadLayer := (.node layer3x2Part0062 layer3x2Part0125)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0127 : QuadLayer := (.leaf (sunMask% ["4z11094/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0128 : QuadLayer := (.leaf (sunMask%
    ["1z3152/1z969/10000000004z95/8z3713/4z61/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0129 : QuadLayer := (.node layer3x2Part0127 layer3x2Part0128)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0130 : QuadLayer := (.leaf (sunMask%
    ["4z6362/1z1328/2z7223/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0131 : QuadLayer := (.leaf (sunMask%
    ["8z529/4z1519/1z598/2z786/2z473/2z10319/1z1437/4z61/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0132 : QuadLayer := (.node layer3x2Part0130 layer3x2Part0131)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0133 : QuadLayer := (.node layer3x2Part0129 layer3x2Part0132)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0134 : QuadLayer := (.leaf (sunMask%
    ["2z6831/8z1103/4z5261/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0135 : QuadLayer := (.leaf (sunMask%
    ["2z462/2z508/2z1530/1z2216/1z6873/2z1673/8z1825/2z508/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0136 : QuadLayer := (.node layer3x2Part0134 layer3x2Part0135)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0137 : QuadLayer := (.leaf (sunMask%
    ["2z9364/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0138 : QuadLayer := (.leaf (sunMask%
    ["4z2496/40004z116/2z4884/1z5005/2z508/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0139 : QuadLayer := (.node layer3x2Part0137 layer3x2Part0138)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0140 : QuadLayer := (.node layer3x2Part0136 layer3x2Part0139)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0141 : QuadLayer := (.node layer3x2Part0133 layer3x2Part0140)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0142 : QuadLayer := (.leaf (sunMask% ["2z12330/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0143 : QuadLayer := (.leaf (sunMask% ["8z107/1z8724/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0144 : QuadLayer := (.node layer3x2Part0142 layer3x2Part0143)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0145 : QuadLayer := (.leaf (sunMask% ["2z776/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0146 : QuadLayer := (.leaf (sunMask% ["4z8808/8z6139/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0147 : QuadLayer := (.node layer3x2Part0145 layer3x2Part0146)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0148 : QuadLayer := (.node layer3x2Part0144 layer3x2Part0147)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0149 : QuadLayer := (.leaf (sunMask%
    ["4z3256/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0150 : QuadLayer := (.leaf (sunMask% ["1z2556/8z8496/4z3256/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0151 : QuadLayer := (.node layer3x2Part0149 layer3x2Part0150)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0152 : QuadLayer := (.leaf (sunMask%
    ["2z5357/2z868/1z934/8z1787/1z34/4z5189/4z103/201z954/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0153 : QuadLayer := (.leaf (sunMask% ["8z8073/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0154 : QuadLayer := (.node layer3x2Part0152 layer3x2Part0153)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0155 : QuadLayer := (.node layer3x2Part0151 layer3x2Part0154)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0156 : QuadLayer := (.node layer3x2Part0148 layer3x2Part0155)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0157 : QuadLayer := (.node layer3x2Part0141 layer3x2Part0156)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0158 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0159 : QuadLayer := (.leaf (sunMask% ["1z14310/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0160 : QuadLayer := (.node layer3x2Part0158 layer3x2Part0159)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0161 : QuadLayer := (.leaf (sunMask%
    ["2z10357/4z800/8z55/1z217/4z108/8z3152/1z108/2z543/4z232/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0162 : QuadLayer := (.leaf (sunMask%
    ["1z13235/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0163 : QuadLayer := (.node layer3x2Part0161 layer3x2Part0162)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0164 : QuadLayer := (.node layer3x2Part0160 layer3x2Part0163)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0165 : QuadLayer := (.leaf (sunMask% ["4z3256/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0166 : QuadLayer := (.leaf (sunMask% ["4z3256/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0167 : QuadLayer := (.node layer3x2Part0165 layer3x2Part0166)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0168 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0169 : QuadLayer := (.leaf (sunMask% ["2z7634/8z428/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0170 : QuadLayer := (.node layer3x2Part0168 layer3x2Part0169)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0171 : QuadLayer := (.node layer3x2Part0167 layer3x2Part0170)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0172 : QuadLayer := (.node layer3x2Part0164 layer3x2Part0171)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0173 : QuadLayer := (.leaf (sunMask% ["4z1064/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0174 : QuadLayer := (.leaf (sunMask% ["8z579/2z7223/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0175 : QuadLayer := (.node layer3x2Part0173 layer3x2Part0174)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0176 : QuadLayer := (.leaf (sunMask%
    ["8z3055/1z967/1z12/2z1621/4z2414/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0177 : QuadLayer := (.leaf (sunMask%
    ["2z82/4z1881/4z1033/1z3525/2z1635/8z7650/1z422/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0178 : QuadLayer := (.node layer3x2Part0176 layer3x2Part0177)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0179 : QuadLayer := (.node layer3x2Part0175 layer3x2Part0178)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0180 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0181 : QuadLayer := (.leaf (sunMask%
    ["2z106/2z1153/2z3341/4z12010/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0182 : QuadLayer := (.node layer3x2Part0180 layer3x2Part0181)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0183 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0184 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0185 : QuadLayer := (.node layer3x2Part0183 layer3x2Part0184)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0186 : QuadLayer := (.node layer3x2Part0182 layer3x2Part0185)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0187 : QuadLayer := (.node layer3x2Part0179 layer3x2Part0186)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0188 : QuadLayer := (.node layer3x2Part0172 layer3x2Part0187)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0189 : QuadLayer := (.node layer3x2Part0157 layer3x2Part0188)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0190 : QuadLayer := (.leaf (sunMask% ["2z167/2z919/8z10/4z11610/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0191 : QuadLayer := (.leaf (sunMask%
    ["2z1501/2008z3363/1z9808/1z1808/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0192 : QuadLayer := (.node layer3x2Part0190 layer3x2Part0191)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0193 : QuadLayer := (.leaf (sunMask% ["4z6816/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0194 : QuadLayer := (.leaf (sunMask%
    ["1z48/2z603/4z9134/4z2451/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0195 : QuadLayer := (.node layer3x2Part0193 layer3x2Part0194)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0196 : QuadLayer := (.node layer3x2Part0192 layer3x2Part0195)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0197 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0198 : QuadLayer := (.leaf (sunMask% ["2z16163/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0199 : QuadLayer := (.node layer3x2Part0197 layer3x2Part0198)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0200 : QuadLayer := (.leaf (sunMask% ["2z6813/8z9349/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0201 : QuadLayer := (.leaf (sunMask% ["2z4312/8z6291/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0202 : QuadLayer := (.node layer3x2Part0200 layer3x2Part0201)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0203 : QuadLayer := (.node layer3x2Part0199 layer3x2Part0202)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0204 : QuadLayer := (.node layer3x2Part0196 layer3x2Part0203)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0205 : QuadLayer := (.leaf (sunMask% ["2z9396/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0206 : QuadLayer := (.leaf (sunMask% ["2z4725/4z4670/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0207 : QuadLayer := (.node layer3x2Part0205 layer3x2Part0206)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0208 : QuadLayer := (.leaf (sunMask% ["2z9396/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0209 : QuadLayer := (.leaf certificateQuadLayers3Mask518)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0210 : QuadLayer := (.node layer3x2Part0208 layer3x2Part0209)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0211 : QuadLayer := (.node layer3x2Part0207 layer3x2Part0210)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0212 : QuadLayer := (.leaf (sunMask% ["2z6617/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0213 : QuadLayer := (.leaf (sunMask% ["2z6587/1z9575/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0214 : QuadLayer := (.node layer3x2Part0212 layer3x2Part0213)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0215 : QuadLayer := (.leaf (sunMask%
    ["2z3478/4z6956/2z5727/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0216 : QuadLayer := (.leaf (sunMask% ["4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0217 : QuadLayer := (.node layer3x2Part0215 layer3x2Part0216)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0218 : QuadLayer := (.node layer3x2Part0214 layer3x2Part0217)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0219 : QuadLayer := (.node layer3x2Part0211 layer3x2Part0218)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0220 : QuadLayer := (.node layer3x2Part0204 layer3x2Part0219)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0221 : QuadLayer := (.leaf (sunMask% ["8z1366/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0222 : QuadLayer := (.leaf (sunMask% ["1z715/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0223 : QuadLayer := (.node layer3x2Part0221 layer3x2Part0222)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0224 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0225 : QuadLayer := (.leaf (sunMask% ["4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0226 : QuadLayer := (.node layer3x2Part0224 layer3x2Part0225)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0227 : QuadLayer := (.node layer3x2Part0223 layer3x2Part0226)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0228 : QuadLayer := (.leaf (sunMask% ["8z1906/8z8776/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0229 : QuadLayer := (.leaf (sunMask% ["1z2272/4z7302/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0230 : QuadLayer := (.node layer3x2Part0228 layer3x2Part0229)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0231 : QuadLayer := (.leaf (sunMask% ["1z4956/1z6552/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0232 : QuadLayer := (.leaf (sunMask%
    ["4z250/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0233 : QuadLayer := (.node layer3x2Part0231 layer3x2Part0232)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0234 : QuadLayer := (.node layer3x2Part0230 layer3x2Part0233)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0235 : QuadLayer := (.node layer3x2Part0227 layer3x2Part0234)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0236 : QuadLayer := (.leaf (sunMask% ["2z10596/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0237 : QuadLayer := (.leaf (sunMask%
    ["4z325/201z62/4z216/1z9569/1z453/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0238 : QuadLayer := (.node layer3x2Part0236 layer3x2Part0237)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0239 : QuadLayer := (.leaf (sunMask% ["2z10596/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0240 : QuadLayer := (.leaf (sunMask% ["1z7452/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0241 : QuadLayer := (.node layer3x2Part0239 layer3x2Part0240)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0242 : QuadLayer := (.node layer3x2Part0238 layer3x2Part0241)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0243 : QuadLayer := (.leaf (sunMask% ["1z6583/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0244 : QuadLayer := (.leaf (sunMask%
    ["1z6583/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0245 : QuadLayer := (.node layer3x2Part0243 layer3x2Part0244)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0246 : QuadLayer := (.leaf (sunMask%
    ["2z297/4z27/1z40/4z216/1z5872/4z132/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0247 : QuadLayer := (.leaf (sunMask% ["1z4314/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0248 : QuadLayer := (.node layer3x2Part0246 layer3x2Part0247)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0249 : QuadLayer := (.node layer3x2Part0245 layer3x2Part0248)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0250 : QuadLayer := (.node layer3x2Part0242 layer3x2Part0249)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0251 : QuadLayer := (.node layer3x2Part0235 layer3x2Part0250)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0252 : QuadLayer := (.node layer3x2Part0220 layer3x2Part0251)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0253 : QuadLayer := (.node layer3x2Part0189 layer3x2Part0252)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0254 : QuadLayer := (.node layer3x2Part0126 layer3x2Part0253)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0255 : QuadLayer := (.leaf (sunMask%
    ["2z258/8z216/2z8800/4z442/4z876/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0256 : QuadLayer := (.leaf (sunMask% ["1z9493/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0257 : QuadLayer := (.node layer3x2Part0255 layer3x2Part0256)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0258 : QuadLayer := (.leaf (sunMask% ["2z10596/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0259 : QuadLayer := (.leaf (sunMask% ["4z5690/804z1721/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0260 : QuadLayer := (.node layer3x2Part0258 layer3x2Part0259)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0261 : QuadLayer := (.node layer3x2Part0257 layer3x2Part0260)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0262 : QuadLayer := (.leaf (sunMask%
    ["1z153/4z108/8z4352/1z974/1z992/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0263 : QuadLayer := (.leaf (sunMask% ["1z6583/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0264 : QuadLayer := (.node layer3x2Part0262 layer3x2Part0263)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0265 : QuadLayer := (.leaf (sunMask% ["8z12745/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0266 : QuadLayer := (.leaf (sunMask% ["4z2995/401z1273/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0267 : QuadLayer := (.node layer3x2Part0265 layer3x2Part0266)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0268 : QuadLayer := (.node layer3x2Part0264 layer3x2Part0267)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0269 : QuadLayer := (.node layer3x2Part0261 layer3x2Part0268)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0270 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0271 : QuadLayer := (.leaf (sunMask% ["1z9493/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0272 : QuadLayer := (.node layer3x2Part0270 layer3x2Part0271)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0273 : QuadLayer := (.leaf (sunMask% ["1z7003/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0274 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0275 : QuadLayer := (.node layer3x2Part0273 layer3x2Part0274)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0276 : QuadLayer := (.node layer3x2Part0272 layer3x2Part0275)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0277 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0278 : QuadLayer := (.leaf (sunMask% ["2z11235/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0279 : QuadLayer := (.node layer3x2Part0277 layer3x2Part0278)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0280 : QuadLayer := (.leaf (sunMask%
    ["8z12745/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0281 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0282 : QuadLayer := (.node layer3x2Part0280 layer3x2Part0281)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0283 : QuadLayer := (.node layer3x2Part0279 layer3x2Part0282)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0284 : QuadLayer := (.node layer3x2Part0276 layer3x2Part0283)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0285 : QuadLayer := (.node layer3x2Part0269 layer3x2Part0284)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0286 : QuadLayer := (.leaf (sunMask%
    ["2z475/2z3434/4z1137/2z7642/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0287 : QuadLayer := (.leaf (sunMask% ["1z14734/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0288 : QuadLayer := (.node layer3x2Part0286 layer3x2Part0287)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0289 : QuadLayer := (.leaf (sunMask%
    ["1z2374/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0290 : QuadLayer := (.leaf (sunMask% ["2z7642/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0291 : QuadLayer := (.node layer3x2Part0289 layer3x2Part0290)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0292 : QuadLayer := (.node layer3x2Part0288 layer3x2Part0291)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0293 : QuadLayer := (.leaf (sunMask% ["2z7642/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0294 : QuadLayer := (.leaf (sunMask% ["2z5584/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0295 : QuadLayer := (.node layer3x2Part0293 layer3x2Part0294)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0296 : QuadLayer := (.leaf (sunMask% ["2z5584/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0297 : QuadLayer := (.leaf (sunMask%
    ["2z7642/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0298 : QuadLayer := (.node layer3x2Part0296 layer3x2Part0297)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0299 : QuadLayer := (.node layer3x2Part0295 layer3x2Part0298)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0300 : QuadLayer := (.node layer3x2Part0292 layer3x2Part0299)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0301 : QuadLayer := (.leaf (sunMask% ["4z1519/2z1467/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0302 : QuadLayer := (.leaf (sunMask%
    ["4z2779/4z495/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0303 : QuadLayer := (.node layer3x2Part0301 layer3x2Part0302)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0304 : QuadLayer := (.leaf (sunMask% ["1z765/1z1608/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0305 : QuadLayer := (.leaf (sunMask%
    ["8z10052/2z70/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0306 : QuadLayer := (.node layer3x2Part0304 layer3x2Part0305)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0307 : QuadLayer := (.node layer3x2Part0303 layer3x2Part0306)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0308 : QuadLayer := (.leaf (sunMask% ["2z1467/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0309 : QuadLayer := (.leaf (sunMask%
    ["2z5584/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0310 : QuadLayer := (.node layer3x2Part0308 layer3x2Part0309)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0311 : QuadLayer := (.leaf (sunMask%
    ["2z3253/4z688/2z1096/8z4487/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0312 : QuadLayer := (.leaf (sunMask%
    ["8z15856/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0313 : QuadLayer := (.node layer3x2Part0311 layer3x2Part0312)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0314 : QuadLayer := (.node layer3x2Part0310 layer3x2Part0313)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0315 : QuadLayer := (.node layer3x2Part0307 layer3x2Part0314)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0316 : QuadLayer := (.node layer3x2Part0300 layer3x2Part0315)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0317 : QuadLayer := (.node layer3x2Part0285 layer3x2Part0316)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0318 : QuadLayer := (.leaf (sunMask% ["2z424/8z14710/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0319 : QuadLayer := (.leaf (sunMask% ["4z967/2z10/8z44/8z10265/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0320 : QuadLayer := (.node layer3x2Part0318 layer3x2Part0319)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0321 : QuadLayer := (.leaf (sunMask% ["4z7825/1z1608/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0322 : QuadLayer := (.leaf (sunMask% ["8z15856/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0323 : QuadLayer := (.node layer3x2Part0321 layer3x2Part0322)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0324 : QuadLayer := (.node layer3x2Part0320 layer3x2Part0323)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0325 : QuadLayer := (.leaf (sunMask% ["1z8152/4z2987/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0326 : QuadLayer := (.leaf (sunMask% ["1z14734/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0327 : QuadLayer := (.node layer3x2Part0325 layer3x2Part0326)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0328 : QuadLayer := (.leaf (sunMask% ["8z2725/2z13089/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0329 : QuadLayer := (.leaf (sunMask%
    ["8z2665/2z51/1z32/1z3065/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0330 : QuadLayer := (.node layer3x2Part0328 layer3x2Part0329)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0331 : QuadLayer := (.node layer3x2Part0327 layer3x2Part0330)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0332 : QuadLayer := (.node layer3x2Part0324 layer3x2Part0331)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0333 : QuadLayer := (.leaf (sunMask%
    ["8z6221/4z5037/4z49/8z112/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0334 : QuadLayer := (.leaf (sunMask% ["1z4737/4z443/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0335 : QuadLayer := (.node layer3x2Part0333 layer3x2Part0334)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0336 : QuadLayer := (.leaf (sunMask%
    ["1z5181/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0337 : QuadLayer := (.leaf (sunMask% ["1z3153/2z10845/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0338 : QuadLayer := (.node layer3x2Part0336 layer3x2Part0337)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0339 : QuadLayer := (.node layer3x2Part0335 layer3x2Part0338)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0340 : QuadLayer := (.leaf certificateQuadLayers3Mask519)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0341 : QuadLayer := (.leaf (sunMask% ["1z5181/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0342 : QuadLayer := (.node layer3x2Part0340 layer3x2Part0341)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0343 : QuadLayer := (.leaf (sunMask%
    ["4z1901/4z108/8z4335/4z1956/1z5181/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0344 : QuadLayer := (.leaf (sunMask% ["4z11583/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0345 : QuadLayer := (.node layer3x2Part0343 layer3x2Part0344)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0346 : QuadLayer := (.node layer3x2Part0342 layer3x2Part0345)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0347 : QuadLayer := (.node layer3x2Part0339 layer3x2Part0346)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0348 : QuadLayer := (.node layer3x2Part0332 layer3x2Part0347)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0349 : QuadLayer := (.leaf (sunMask% ["4z12587/2z1342/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0350 : QuadLayer := (.leaf (sunMask% ["8z2457/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0351 : QuadLayer := (.node layer3x2Part0349 layer3x2Part0350)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0352 : QuadLayer := (.leaf (sunMask% ["8z3748/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0353 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0354 : QuadLayer := (.node layer3x2Part0352 layer3x2Part0353)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0355 : QuadLayer := (.node layer3x2Part0351 layer3x2Part0354)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0356 : QuadLayer := (.leaf (sunMask% ["8z10923/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0357 : QuadLayer := (.leaf certificateQuadLayers3Mask520)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0358 : QuadLayer := (.node layer3x2Part0356 layer3x2Part0357)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0359 : QuadLayer := (.leaf (sunMask%
    ["4z659/8z3697/2z3725/2z3499/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0360 : QuadLayer := (.leaf (sunMask%
    ["8z170/4z1084/4z22/8z1385/4z659/8z4062/8z6860/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0361 : QuadLayer := (.node layer3x2Part0359 layer3x2Part0360)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0362 : QuadLayer := (.node layer3x2Part0358 layer3x2Part0361)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0363 : QuadLayer := (.node layer3x2Part0355 layer3x2Part0362)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0364 : QuadLayer := (.leaf (sunMask%
    ["2z543/4z2146/2z434/2z788/2z2158/1z7127/1z80/8z1261/4z1936/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0365 : QuadLayer := (.leaf (sunMask%
    ["4z4796/4z2558/2z586/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0366 : QuadLayer := (.node layer3x2Part0364 layer3x2Part0365)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0367 : QuadLayer := (.leaf (sunMask% ["2z5231/1z3411/8z3977/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0368 : QuadLayer := (.leaf (sunMask% ["1z11616/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0369 : QuadLayer := (.node layer3x2Part0367 layer3x2Part0368)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0370 : QuadLayer := (.node layer3x2Part0366 layer3x2Part0369)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0371 : QuadLayer := (.leaf (sunMask% ["8z46/2z7177/8z2006/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0372 : QuadLayer := (.leaf (sunMask% ["2z15423/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0373 : QuadLayer := (.node layer3x2Part0371 layer3x2Part0372)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0374 : QuadLayer := (.leaf (sunMask%
    ["1z217/4z1086/1z1674/8z3544/1z9757/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0375 : QuadLayer := (.leaf (sunMask% ["8z6860/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0376 : QuadLayer := (.node layer3x2Part0374 layer3x2Part0375)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0377 : QuadLayer := (.node layer3x2Part0373 layer3x2Part0376)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0378 : QuadLayer := (.node layer3x2Part0370 layer3x2Part0377)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0379 : QuadLayer := (.node layer3x2Part0363 layer3x2Part0378)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0380 : QuadLayer := (.node layer3x2Part0348 layer3x2Part0379)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0381 : QuadLayer := (.node layer3x2Part0317 layer3x2Part0380)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0382 : QuadLayer := (.leaf (sunMask% ["8z5993/1z5151/8z2913/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0383 : QuadLayer := (.leaf (sunMask% ["1z7099/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0384 : QuadLayer := (.node layer3x2Part0382 layer3x2Part0383)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0385 : QuadLayer := (.leaf (sunMask%
    ["8z1751/8z2913/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0386 : QuadLayer := (.leaf (sunMask% ["8z4169/400008z353/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0387 : QuadLayer := (.node layer3x2Part0385 layer3x2Part0386)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0388 : QuadLayer := (.node layer3x2Part0384 layer3x2Part0387)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0389 : QuadLayer := (.leaf (sunMask%
    ["4z583/8z2842/400008z2576/8z2012/4001z3934/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0390 : QuadLayer := (.leaf (sunMask%
    ["2z10244/4z470/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0391 : QuadLayer := (.node layer3x2Part0389 layer3x2Part0390)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0392 : QuadLayer := (.leaf (sunMask%
    ["8z998/200000002z4856/2z537/8z60/1z1662/8z4665/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0393 : QuadLayer := (.leaf (sunMask% ["4z3629/2z28/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0394 : QuadLayer := (.node layer3x2Part0392 layer3x2Part0393)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0395 : QuadLayer := (.node layer3x2Part0391 layer3x2Part0394)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0396 : QuadLayer := (.node layer3x2Part0388 layer3x2Part0395)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0397 : QuadLayer := (.leaf (sunMask% ["1z15699/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0398 : QuadLayer := (.leaf (sunMask% ["1z15699/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0399 : QuadLayer := (.node layer3x2Part0397 layer3x2Part0398)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0400 : QuadLayer := (.leaf (sunMask% ["1z14589/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0401 : QuadLayer := (.leaf (sunMask% ["1z14589/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0402 : QuadLayer := (.node layer3x2Part0400 layer3x2Part0401)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0403 : QuadLayer := (.node layer3x2Part0399 layer3x2Part0402)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0404 : QuadLayer := (.leaf (sunMask% ["4z9045/8z2913/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0405 : QuadLayer := (.leaf (sunMask% ["2z11876/1z12/8z350/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0406 : QuadLayer := (.node layer3x2Part0404 layer3x2Part0405)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0407 : QuadLayer := (.leaf (sunMask% ["4z5421/4z8110/8z2913/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0408 : QuadLayer := (.leaf (sunMask% ["4z9810/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0409 : QuadLayer := (.node layer3x2Part0407 layer3x2Part0408)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0410 : QuadLayer := (.node layer3x2Part0406 layer3x2Part0409)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0411 : QuadLayer := (.node layer3x2Part0403 layer3x2Part0410)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0412 : QuadLayer := (.node layer3x2Part0396 layer3x2Part0411)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0413 : QuadLayer := (.leaf (sunMask% ["4z2568/1z12921/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0414 : QuadLayer := (.leaf (sunMask% ["1z7099/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0415 : QuadLayer := (.node layer3x2Part0413 layer3x2Part0414)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0416 : QuadLayer := (.leaf (sunMask% ["1z6626/1z1670/2z6291/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0417 : QuadLayer := (.leaf (sunMask% ["1z14589/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0418 : QuadLayer := (.node layer3x2Part0416 layer3x2Part0417)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0419 : QuadLayer := (.node layer3x2Part0415 layer3x2Part0418)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0420 : QuadLayer := (.leaf (sunMask% ["1z6943/8z3286/1z5468/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0421 : QuadLayer := (.leaf (sunMask% ["1z15699/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0422 : QuadLayer := (.node layer3x2Part0420 layer3x2Part0421)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0423 : QuadLayer := (.leaf (sunMask% ["8z6553/4z7012/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0424 : QuadLayer := (.leaf (sunMask% ["4z9810/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0425 : QuadLayer := (.node layer3x2Part0423 layer3x2Part0424)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0426 : QuadLayer := (.node layer3x2Part0422 layer3x2Part0425)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0427 : QuadLayer := (.node layer3x2Part0419 layer3x2Part0426)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0428 : QuadLayer := (.leaf (sunMask% ["1z729/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0429 : QuadLayer := (.leaf (sunMask% ["2z7621/8z60/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0430 : QuadLayer := (.node layer3x2Part0428 layer3x2Part0429)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0431 : QuadLayer := (.leaf (sunMask%
    ["2z10483/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0432 : QuadLayer := (.leaf (sunMask%
    ["8z180/2z22/8z4373/1z326/8z325/4z2935/2z325/1z1304/1z333/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0433 : QuadLayer := (.node layer3x2Part0431 layer3x2Part0432)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0434 : QuadLayer := (.node layer3x2Part0430 layer3x2Part0433)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0435 : QuadLayer := (.leaf (sunMask%
    ["4z2836/4z3417/1z4999/8z875/2z3452/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0436 : QuadLayer := (.leaf (sunMask%
    ["1z287/2z1669/4z12746/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0437 : QuadLayer := (.node layer3x2Part0435 layer3x2Part0436)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0438 : QuadLayer := (.leaf (sunMask%
    ["4z776/4z2067/2z2631/8z135/4z514/4z1634/1z4983/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0439 : QuadLayer := (.leaf (sunMask%
    ["4z250/4z2644/8z9850/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0440 : QuadLayer := (.node layer3x2Part0438 layer3x2Part0439)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0441 : QuadLayer := (.node layer3x2Part0437 layer3x2Part0440)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0442 : QuadLayer := (.node layer3x2Part0434 layer3x2Part0441)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0443 : QuadLayer := (.node layer3x2Part0427 layer3x2Part0442)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0444 : QuadLayer := (.node layer3x2Part0412 layer3x2Part0443)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0445 : QuadLayer := (.leaf (sunMask%
    ["4z11627/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0446 : QuadLayer := (.leaf (sunMask% ["4z1172/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0447 : QuadLayer := (.node layer3x2Part0445 layer3x2Part0446)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0448 : QuadLayer := (.leaf (sunMask% ["4z14258/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0449 : QuadLayer := (.leaf (sunMask% ["4z4610/2z7935/4z1711/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0450 : QuadLayer := (.node layer3x2Part0448 layer3x2Part0449)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0451 : QuadLayer := (.node layer3x2Part0447 layer3x2Part0450)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0452 : QuadLayer := (.leaf (sunMask%
    ["1z3394/4z10897/1z729/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0453 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0454 : QuadLayer := (.node layer3x2Part0452 layer3x2Part0453)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0455 : QuadLayer := (.leaf (sunMask% ["1z5688/1z9333/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0456 : QuadLayer := (.leaf (sunMask% ["2z5274/8z7038/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0457 : QuadLayer := (.node layer3x2Part0455 layer3x2Part0456)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0458 : QuadLayer := (.node layer3x2Part0454 layer3x2Part0457)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0459 : QuadLayer := (.node layer3x2Part0451 layer3x2Part0458)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0460 : QuadLayer := (.leaf (sunMask% ["2z15629/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0461 : QuadLayer := (.leaf (sunMask% ["4z1172/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0462 : QuadLayer := (.node layer3x2Part0460 layer3x2Part0461)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0463 : QuadLayer := (.leaf (sunMask%
    ["2z5352/8z5455/4z1730/2z3089/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0464 : QuadLayer := (.leaf (sunMask% ["4z7227/1z7290/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0465 : QuadLayer := (.node layer3x2Part0463 layer3x2Part0464)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0466 : QuadLayer := (.node layer3x2Part0462 layer3x2Part0465)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0467 : QuadLayer := (.leaf (sunMask%
    ["2z6901/2z3478/4z4259/2z988/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0468 : QuadLayer := (.leaf (sunMask%
    ["2z4450/4z2014/2z2405/28az13/1z11/50000002z10/8z5230/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0469 : QuadLayer := (.node layer3x2Part0467 layer3x2Part0468)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0470 : QuadLayer := (.leaf (sunMask%
    ["8z216/2z1370/4z3245/2z5763/4z4784/4z463/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0471 : QuadLayer := (.leaf (sunMask%
    ["4z9009/4z1255/2z3992/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0472 : QuadLayer := (.node layer3x2Part0470 layer3x2Part0471)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0473 : QuadLayer := (.node layer3x2Part0469 layer3x2Part0472)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0474 : QuadLayer := (.node layer3x2Part0466 layer3x2Part0473)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0475 : QuadLayer := (.node layer3x2Part0459 layer3x2Part0474)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0476 : QuadLayer := (.leaf (sunMask% ["4z8000/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0477 : QuadLayer := (.leaf (sunMask% ["4z565/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0478 : QuadLayer := (.node layer3x2Part0476 layer3x2Part0477)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0479 : QuadLayer := (.leaf (sunMask% ["4z5819/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0480 : QuadLayer := (.leaf (sunMask%
    ["1z1006/2z8223/8z1090/4z5819/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0481 : QuadLayer := (.node layer3x2Part0479 layer3x2Part0480)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0482 : QuadLayer := (.node layer3x2Part0478 layer3x2Part0481)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0483 : QuadLayer := (.leaf (sunMask%
    ["8z6173/8z7545/1z1670/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0484 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0485 : QuadLayer := (.node layer3x2Part0483 layer3x2Part0484)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0486 : QuadLayer := (.leaf (sunMask% ["2z5248/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0487 : QuadLayer := (.leaf (sunMask% ["2z828/8z2185/8z7030/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0488 : QuadLayer := (.node layer3x2Part0486 layer3x2Part0487)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0489 : QuadLayer := (.node layer3x2Part0485 layer3x2Part0488)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0490 : QuadLayer := (.node layer3x2Part0482 layer3x2Part0489)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0491 : QuadLayer := (.leaf (sunMask% ["1z3740/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0492 : QuadLayer := (.leaf (sunMask% ["8z1784/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0493 : QuadLayer := (.node layer3x2Part0491 layer3x2Part0492)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0494 : QuadLayer := (.leaf (sunMask% ["8z638/8z1145/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0495 : QuadLayer := (.leaf (sunMask%
    ["4z453/4z467/8z152/2z10/2z11277/1z275/8z3344/4z119/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0496 : QuadLayer := (.node layer3x2Part0494 layer3x2Part0495)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0497 : QuadLayer := (.node layer3x2Part0493 layer3x2Part0496)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0498 : QuadLayer := (.leaf certificateQuadLayers3Mask521)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0499 : QuadLayer := (.leaf (sunMask% ["2z6305/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0500 : QuadLayer := (.node layer3x2Part0498 layer3x2Part0499)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0501 : QuadLayer := (.leaf (sunMask%
    ["1z2364/2z485/4z5819/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0502 : QuadLayer := (.leaf (sunMask%
    ["1z4115/1z605/2z2172/1z752/2z813/2z485/4z4050/1z1768/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0503 : QuadLayer := (.node layer3x2Part0501 layer3x2Part0502)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0504 : QuadLayer := (.node layer3x2Part0500 layer3x2Part0503)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0505 : QuadLayer := (.node layer3x2Part0497 layer3x2Part0504)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0506 : QuadLayer := (.node layer3x2Part0490 layer3x2Part0505)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0507 : QuadLayer := (.node layer3x2Part0475 layer3x2Part0506)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0508 : QuadLayer := (.node layer3x2Part0444 layer3x2Part0507)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0509 : QuadLayer := (.node layer3x2Part0381 layer3x2Part0508)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0510 : QuadLayer := (.node layer3x2Part0254 layer3x2Part0509)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0511 : QuadLayer := (.leaf (sunMask% ["1z3740/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0512 : QuadLayer := (.leaf (sunMask%
    ["8z4632/8z1784/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0513 : QuadLayer := (.node layer3x2Part0511 layer3x2Part0512)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0514 : QuadLayer := (.leaf (sunMask% ["2z2508/1z12208/8z1784/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0515 : QuadLayer := (.leaf (sunMask%
    ["1z3740/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0516 : QuadLayer := (.node layer3x2Part0514 layer3x2Part0515)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0517 : QuadLayer := (.node layer3x2Part0513 layer3x2Part0516)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0518 : QuadLayer := (.leaf (sunMask% ["1z9527/1z2008/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0519 : QuadLayer := (.leaf (sunMask%
    ["2z8997/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0520 : QuadLayer := (.node layer3x2Part0518 layer3x2Part0519)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0521 : QuadLayer := (.leaf (sunMask%
    ["1z420/2z5135/2z8991/8z1145/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0522 : QuadLayer := (.leaf (sunMask%
    ["21z5568/8z1717/2z5312/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0523 : QuadLayer := (.node layer3x2Part0521 layer3x2Part0522)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0524 : QuadLayer := (.node layer3x2Part0520 layer3x2Part0523)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0525 : QuadLayer := (.node layer3x2Part0517 layer3x2Part0524)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0526 : QuadLayer := (.leaf (sunMask% ["2z11755/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0527 : QuadLayer := (.leaf (sunMask% ["8z14454/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0528 : QuadLayer := (.node layer3x2Part0526 layer3x2Part0527)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0529 : QuadLayer := (.leaf (sunMask% ["2z3264/4z1091/2z10157/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0530 : QuadLayer := (.leaf (sunMask% ["2z6625/4z5129/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0531 : QuadLayer := (.node layer3x2Part0529 layer3x2Part0530)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0532 : QuadLayer := (.node layer3x2Part0528 layer3x2Part0531)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0533 : QuadLayer := (.leaf (sunMask% ["8z8715/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0534 : QuadLayer := (.leaf (sunMask% ["4z9463/2z675/1z6342/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0535 : QuadLayer := (.node layer3x2Part0533 layer3x2Part0534)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0536 : QuadLayer := (.leaf (sunMask% ["2z15876/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0537 : QuadLayer := (.leaf (sunMask%
    ["8z5318/4z3396/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0538 : QuadLayer := (.node layer3x2Part0536 layer3x2Part0537)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0539 : QuadLayer := (.node layer3x2Part0535 layer3x2Part0538)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0540 : QuadLayer := (.node layer3x2Part0532 layer3x2Part0539)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0541 : QuadLayer := (.node layer3x2Part0525 layer3x2Part0540)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0542 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0543 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0544 : QuadLayer := (.node layer3x2Part0542 layer3x2Part0543)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0545 : QuadLayer := (.leaf (sunMask% ["8z262/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0546 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0547 : QuadLayer := (.node layer3x2Part0545 layer3x2Part0546)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0548 : QuadLayer := (.node layer3x2Part0544 layer3x2Part0547)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0549 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0550 : QuadLayer := (.leaf (sunMask% ["1z362/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0551 : QuadLayer := (.node layer3x2Part0549 layer3x2Part0550)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0552 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0553 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0554 : QuadLayer := (.node layer3x2Part0552 layer3x2Part0553)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0555 : QuadLayer := (.node layer3x2Part0551 layer3x2Part0554)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0556 : QuadLayer := (.node layer3x2Part0548 layer3x2Part0555)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0557 : QuadLayer := (.leaf (sunMask% ["8z8715/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0558 : QuadLayer := (.leaf (sunMask% ["4z8885/2z3993/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0559 : QuadLayer := (.node layer3x2Part0557 layer3x2Part0558)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0560 : QuadLayer := (.leaf (sunMask% ["2z1865/1z290/4z12879/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0561 : QuadLayer := (.leaf (sunMask% ["8z6895/2z1819/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0562 : QuadLayer := (.node layer3x2Part0560 layer3x2Part0561)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0563 : QuadLayer := (.node layer3x2Part0559 layer3x2Part0562)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0564 : QuadLayer := (.leaf (sunMask% ["2z11755/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0565 : QuadLayer := (.leaf (sunMask% ["4z1378/2z536/4z12879/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0566 : QuadLayer := (.node layer3x2Part0564 layer3x2Part0565)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0567 : QuadLayer := (.leaf (sunMask% ["4z5500/1z7378/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0568 : QuadLayer := (.leaf (sunMask% ["2z10574/1z1180/"]))
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0569 : QuadLayer := (.node layer3x2Part0567 layer3x2Part0568)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0570 : QuadLayer := (.node layer3x2Part0566 layer3x2Part0569)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0571 : QuadLayer := (.node layer3x2Part0563 layer3x2Part0570)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0572 : QuadLayer := (.node layer3x2Part0556 layer3x2Part0571)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0573 : QuadLayer := (.node layer3x2Part0541 layer3x2Part0572)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0575 : QuadLayer := (.node layer3x2Part0573 layer3x2Part0574)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0577 : QuadLayer := (.node layer3x2Part0575 layer3x2Part0576)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0579 : QuadLayer := (.node layer3x2Part0577 layer3x2Part0578)
/-- Generated certificate helper. -/
noncomputable def layer3x2Part0580 : QuadLayer := (.node layer3x2Part0510 layer3x2Part0579)

/-- Generated certificate root. -/
noncomputable def L2 : QuadLayer := layer3x2Part0580

end Sun273568.Quad.Prune3
