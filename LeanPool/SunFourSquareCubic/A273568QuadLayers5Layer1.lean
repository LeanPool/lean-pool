/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568QuadLayers5Masks
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers5 -/

@[expose] public section

namespace Sun273568.Quad.Prune5
open Sun273568.Quad Sun273568.Quad.Lite

/-- Four-prime pruning layer `L1` for the quad layers5layer1 case. -/
noncomputable def layer5x1Part0000 : QuadLayer := (.leaf (sunMask%
    ["2z1189/8z1005/8z3076/4z289/2z908/8z5319/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0001 : QuadLayer := (.leaf certificateQuadLayers5Mask288)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0002 : QuadLayer := (.node layer5x1Part0000 layer5x1Part0001)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0003 : QuadLayer := (.leaf certificateQuadLayers5Mask289)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0004 : QuadLayer := (.leaf certificateQuadLayers5Mask290)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0005 : QuadLayer := (.node layer5x1Part0003 layer5x1Part0004)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0006 : QuadLayer := (.node layer5x1Part0002 layer5x1Part0005)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0007 : QuadLayer := (.leaf (sunMask%
    ["1z206/1z433/4z854/8z6967/4z1258/8z1247/1z1255/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0008 : QuadLayer := (.leaf certificateQuadLayers5Mask291)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0009 : QuadLayer := (.node layer5x1Part0007 layer5x1Part0008)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0010 : QuadLayer := (.leaf certificateQuadLayers5Mask292)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0011 : QuadLayer := (.leaf certificateQuadLayers5Mask293)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0012 : QuadLayer := (.node layer5x1Part0010 layer5x1Part0011)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0013 : QuadLayer := (.node layer5x1Part0009 layer5x1Part0012)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0014 : QuadLayer := (.node layer5x1Part0006 layer5x1Part0013)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0015 : QuadLayer := (.leaf certificateQuadLayers5Mask294)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0016 : QuadLayer := (.leaf certificateQuadLayers5Mask295)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0017 : QuadLayer := (.node layer5x1Part0015 layer5x1Part0016)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0018 : QuadLayer := (.leaf certificateQuadLayers5Mask296)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0019 : QuadLayer := (.leaf (sunMask%
    ["8z545/8z1220/1z206/1z4571/1z173/2z3119/1z492/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0020 : QuadLayer := (.node layer5x1Part0018 layer5x1Part0019)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0021 : QuadLayer := (.node layer5x1Part0017 layer5x1Part0020)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0022 : QuadLayer := (.leaf certificateQuadLayers5Mask297)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0023 : QuadLayer := (.leaf certificateQuadLayers5Mask298)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0024 : QuadLayer := (.node layer5x1Part0022 layer5x1Part0023)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0025 : QuadLayer := (.leaf certificateQuadLayers5Mask299)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0026 : QuadLayer := (.leaf (sunMask%
    ["2z932/1z916/2z1679/2z439/1z2073/4z5723/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0027 : QuadLayer := (.node layer5x1Part0025 layer5x1Part0026)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0028 : QuadLayer := (.node layer5x1Part0024 layer5x1Part0027)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0029 : QuadLayer := (.node layer5x1Part0021 layer5x1Part0028)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0030 : QuadLayer := (.node layer5x1Part0014 layer5x1Part0029)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0031 : QuadLayer := (.leaf certificateQuadLayers5Mask300)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0032 : QuadLayer := (.leaf certificateQuadLayers5Mask301)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0033 : QuadLayer := (.node layer5x1Part0031 layer5x1Part0032)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0034 : QuadLayer := (.leaf certificateQuadLayers5Mask302)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0035 : QuadLayer := (.leaf certificateQuadLayers5Mask303)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0036 : QuadLayer := (.node layer5x1Part0034 layer5x1Part0035)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0037 : QuadLayer := (.node layer5x1Part0033 layer5x1Part0036)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0038 : QuadLayer := (.leaf certificateQuadLayers5Mask304)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0039 : QuadLayer := (.leaf certificateQuadLayers5Mask305)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0040 : QuadLayer := (.node layer5x1Part0038 layer5x1Part0039)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0041 : QuadLayer := (.leaf certificateQuadLayers5Mask306)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0042 : QuadLayer := (.leaf certificateQuadLayers5Mask307)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0043 : QuadLayer := (.node layer5x1Part0041 layer5x1Part0042)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0044 : QuadLayer := (.node layer5x1Part0040 layer5x1Part0043)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0045 : QuadLayer := (.node layer5x1Part0037 layer5x1Part0044)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0046 : QuadLayer := (.leaf certificateQuadLayers5Mask308)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0047 : QuadLayer := (.leaf certificateQuadLayers5Mask309)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0048 : QuadLayer := (.node layer5x1Part0046 layer5x1Part0047)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0049 : QuadLayer := (.leaf certificateQuadLayers5Mask310)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0050 : QuadLayer := (.leaf certificateQuadLayers5Mask311)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0051 : QuadLayer := (.node layer5x1Part0049 layer5x1Part0050)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0052 : QuadLayer := (.node layer5x1Part0048 layer5x1Part0051)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0053 : QuadLayer := (.leaf certificateQuadLayers5Mask312)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0054 : QuadLayer := (.leaf certificateQuadLayers5Mask313)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0055 : QuadLayer := (.node layer5x1Part0053 layer5x1Part0054)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0056 : QuadLayer := (.leaf certificateQuadLayers5Mask314)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0057 : QuadLayer := (.leaf certificateQuadLayers5Mask315)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0058 : QuadLayer := (.node layer5x1Part0056 layer5x1Part0057)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0059 : QuadLayer := (.node layer5x1Part0055 layer5x1Part0058)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0060 : QuadLayer := (.node layer5x1Part0052 layer5x1Part0059)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0061 : QuadLayer := (.node layer5x1Part0045 layer5x1Part0060)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0062 : QuadLayer := (.node layer5x1Part0030 layer5x1Part0061)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0063 : QuadLayer := (.leaf certificateQuadLayers5Mask316)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0064 : QuadLayer := (.leaf certificateQuadLayers5Mask317)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0065 : QuadLayer := (.node layer5x1Part0063 layer5x1Part0064)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0066 : QuadLayer := (.leaf certificateQuadLayers5Mask318)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0067 : QuadLayer := (.leaf certificateQuadLayers5Mask319)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0068 : QuadLayer := (.node layer5x1Part0066 layer5x1Part0067)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0069 : QuadLayer := (.node layer5x1Part0065 layer5x1Part0068)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0070 : QuadLayer := (.leaf certificateQuadLayers5Mask320)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0071 : QuadLayer := (.leaf certificateQuadLayers5Mask321)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0072 : QuadLayer := (.node layer5x1Part0070 layer5x1Part0071)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0073 : QuadLayer := (.leaf certificateQuadLayers5Mask322)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0074 : QuadLayer := (.leaf certificateQuadLayers5Mask323)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0075 : QuadLayer := (.node layer5x1Part0073 layer5x1Part0074)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0076 : QuadLayer := (.node layer5x1Part0072 layer5x1Part0075)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0077 : QuadLayer := (.node layer5x1Part0069 layer5x1Part0076)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0078 : QuadLayer := (.leaf certificateQuadLayers5Mask324)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0079 : QuadLayer := (.leaf certificateQuadLayers5Mask325)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0080 : QuadLayer := (.node layer5x1Part0078 layer5x1Part0079)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0081 : QuadLayer := (.leaf certificateQuadLayers5Mask326)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0082 : QuadLayer := (.leaf certificateQuadLayers5Mask327)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0083 : QuadLayer := (.node layer5x1Part0081 layer5x1Part0082)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0084 : QuadLayer := (.node layer5x1Part0080 layer5x1Part0083)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0085 : QuadLayer := (.leaf certificateQuadLayers5Mask328)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0086 : QuadLayer := (.leaf certificateQuadLayers5Mask329)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0087 : QuadLayer := (.node layer5x1Part0085 layer5x1Part0086)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0088 : QuadLayer := (.leaf certificateQuadLayers5Mask330)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0089 : QuadLayer := (.leaf certificateQuadLayers5Mask331)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0090 : QuadLayer := (.node layer5x1Part0088 layer5x1Part0089)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0091 : QuadLayer := (.node layer5x1Part0087 layer5x1Part0090)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0092 : QuadLayer := (.node layer5x1Part0084 layer5x1Part0091)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0093 : QuadLayer := (.node layer5x1Part0077 layer5x1Part0092)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0094 : QuadLayer := (.leaf certificateQuadLayers5Mask332)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0095 : QuadLayer := (.leaf certificateQuadLayers5Mask333)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0096 : QuadLayer := (.node layer5x1Part0094 layer5x1Part0095)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0097 : QuadLayer := (.leaf certificateQuadLayers5Mask334)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0098 : QuadLayer := (.leaf certificateQuadLayers5Mask335)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0099 : QuadLayer := (.node layer5x1Part0097 layer5x1Part0098)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0100 : QuadLayer := (.node layer5x1Part0096 layer5x1Part0099)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0101 : QuadLayer := (.leaf certificateQuadLayers5Mask336)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0102 : QuadLayer := (.leaf certificateQuadLayers5Mask337)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0103 : QuadLayer := (.node layer5x1Part0101 layer5x1Part0102)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0104 : QuadLayer := (.leaf certificateQuadLayers5Mask338)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0105 : QuadLayer := (.leaf certificateQuadLayers5Mask339)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0106 : QuadLayer := (.node layer5x1Part0104 layer5x1Part0105)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0107 : QuadLayer := (.node layer5x1Part0103 layer5x1Part0106)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0108 : QuadLayer := (.node layer5x1Part0100 layer5x1Part0107)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0109 : QuadLayer := (.leaf certificateQuadLayers5Mask340)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0110 : QuadLayer := (.leaf certificateQuadLayers5Mask341)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0111 : QuadLayer := (.node layer5x1Part0109 layer5x1Part0110)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0112 : QuadLayer := (.leaf certificateQuadLayers5Mask342)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0113 : QuadLayer := (.leaf certificateQuadLayers5Mask343)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0114 : QuadLayer := (.node layer5x1Part0112 layer5x1Part0113)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0115 : QuadLayer := (.node layer5x1Part0111 layer5x1Part0114)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0116 : QuadLayer := (.leaf certificateQuadLayers5Mask344)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0117 : QuadLayer := (.leaf certificateQuadLayers5Mask345)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0118 : QuadLayer := (.node layer5x1Part0116 layer5x1Part0117)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0119 : QuadLayer := (.leaf certificateQuadLayers5Mask346)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0120 : QuadLayer := (.leaf certificateQuadLayers5Mask347)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0121 : QuadLayer := (.node layer5x1Part0119 layer5x1Part0120)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0122 : QuadLayer := (.node layer5x1Part0118 layer5x1Part0121)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0123 : QuadLayer := (.node layer5x1Part0115 layer5x1Part0122)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0124 : QuadLayer := (.node layer5x1Part0108 layer5x1Part0123)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0125 : QuadLayer := (.node layer5x1Part0093 layer5x1Part0124)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0126 : QuadLayer := (.node layer5x1Part0062 layer5x1Part0125)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0127 : QuadLayer := (.leaf (sunMask%
    ["2z2353/1z1206/8z3369/1z2160/2z187/1z120/8z206/8z1034/8z1776/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0128 : QuadLayer := (.leaf certificateQuadLayers5Mask348)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0129 : QuadLayer := (.node layer5x1Part0127 layer5x1Part0128)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0130 : QuadLayer := (.leaf certificateQuadLayers5Mask349)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0131 : QuadLayer := (.leaf certificateQuadLayers5Mask350)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0132 : QuadLayer := (.node layer5x1Part0130 layer5x1Part0131)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0133 : QuadLayer := (.node layer5x1Part0129 layer5x1Part0132)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0134 : QuadLayer := (.leaf certificateQuadLayers5Mask351)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0135 : QuadLayer := (.leaf certificateQuadLayers5Mask352)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0136 : QuadLayer := (.node layer5x1Part0134 layer5x1Part0135)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0137 : QuadLayer := (.leaf (sunMask%
    ["1z3108/1z883/2z1766/2z1353/4z68/4z1485/1z36/8z2202/4z140/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0138 : QuadLayer := (.leaf certificateQuadLayers5Mask353)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0139 : QuadLayer := (.node layer5x1Part0137 layer5x1Part0138)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0140 : QuadLayer := (.node layer5x1Part0136 layer5x1Part0139)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0141 : QuadLayer := (.node layer5x1Part0133 layer5x1Part0140)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0142 : QuadLayer := (.leaf certificateQuadLayers5Mask354)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0143 : QuadLayer := (.leaf certificateQuadLayers5Mask355)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0144 : QuadLayer := (.node layer5x1Part0142 layer5x1Part0143)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0145 : QuadLayer := (.leaf certificateQuadLayers5Mask356)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0146 : QuadLayer := (.leaf certificateQuadLayers5Mask357)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0147 : QuadLayer := (.node layer5x1Part0145 layer5x1Part0146)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0148 : QuadLayer := (.node layer5x1Part0144 layer5x1Part0147)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0149 : QuadLayer := (.leaf certificateQuadLayers5Mask358)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0150 : QuadLayer := (.leaf certificateQuadLayers5Mask359)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0151 : QuadLayer := (.node layer5x1Part0149 layer5x1Part0150)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0152 : QuadLayer := (.leaf certificateQuadLayers5Mask360)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0153 : QuadLayer := (.leaf certificateQuadLayers5Mask361)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0154 : QuadLayer := (.node layer5x1Part0152 layer5x1Part0153)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0155 : QuadLayer := (.node layer5x1Part0151 layer5x1Part0154)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0156 : QuadLayer := (.node layer5x1Part0148 layer5x1Part0155)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0157 : QuadLayer := (.node layer5x1Part0141 layer5x1Part0156)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0158 : QuadLayer := (.leaf certificateQuadLayers5Mask362)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0159 : QuadLayer := (.leaf certificateQuadLayers5Mask363)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0160 : QuadLayer := (.node layer5x1Part0158 layer5x1Part0159)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0161 : QuadLayer := (.leaf certificateQuadLayers5Mask364)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0162 : QuadLayer := (.leaf certificateQuadLayers5Mask365)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0163 : QuadLayer := (.node layer5x1Part0161 layer5x1Part0162)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0164 : QuadLayer := (.node layer5x1Part0160 layer5x1Part0163)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0165 : QuadLayer := (.leaf certificateQuadLayers5Mask366)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0166 : QuadLayer := (.leaf certificateQuadLayers5Mask367)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0167 : QuadLayer := (.node layer5x1Part0165 layer5x1Part0166)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0168 : QuadLayer := (.leaf certificateQuadLayers5Mask368)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0169 : QuadLayer := (.leaf certificateQuadLayers5Mask369)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0170 : QuadLayer := (.node layer5x1Part0168 layer5x1Part0169)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0171 : QuadLayer := (.node layer5x1Part0167 layer5x1Part0170)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0172 : QuadLayer := (.node layer5x1Part0164 layer5x1Part0171)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0173 : QuadLayer := (.leaf (sunMask%
    ["8z206/8z1241/8z1415/2z396/1z656/8z2658/2z1721/1z4095/1z689/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0174 : QuadLayer := (.leaf certificateQuadLayers5Mask370)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0175 : QuadLayer := (.node layer5x1Part0173 layer5x1Part0174)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0176 : QuadLayer := (.leaf certificateQuadLayers5Mask371)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0177 : QuadLayer := (.leaf certificateQuadLayers5Mask372)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0178 : QuadLayer := (.node layer5x1Part0176 layer5x1Part0177)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0179 : QuadLayer := (.node layer5x1Part0175 layer5x1Part0178)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0180 : QuadLayer := (.leaf (sunMask%
    ["8z1262/8z3012/4z3306/8z340/4z259/8z69/2z2538/4z472/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0181 : QuadLayer := (.leaf certificateQuadLayers5Mask373)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0182 : QuadLayer := (.node layer5x1Part0180 layer5x1Part0181)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0183 : QuadLayer := (.leaf certificateQuadLayers5Mask374)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0184 : QuadLayer := (.leaf (sunMask%
    ["4z895/2z954/4z9408/8z54/2z404/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0185 : QuadLayer := (.node layer5x1Part0183 layer5x1Part0184)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0186 : QuadLayer := (.node layer5x1Part0182 layer5x1Part0185)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0187 : QuadLayer := (.node layer5x1Part0179 layer5x1Part0186)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0188 : QuadLayer := (.node layer5x1Part0172 layer5x1Part0187)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0189 : QuadLayer := (.node layer5x1Part0157 layer5x1Part0188)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0190 : QuadLayer := (.leaf certificateQuadLayers5Mask375)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0191 : QuadLayer := (.leaf certificateQuadLayers5Mask376)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0192 : QuadLayer := (.node layer5x1Part0190 layer5x1Part0191)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0193 : QuadLayer := (.leaf certificateQuadLayers5Mask377)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0194 : QuadLayer := (.leaf certificateQuadLayers5Mask378)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0195 : QuadLayer := (.node layer5x1Part0193 layer5x1Part0194)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0196 : QuadLayer := (.node layer5x1Part0192 layer5x1Part0195)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0197 : QuadLayer := (.leaf (sunMask%
    ["2z83/8z398/8z14/8z1643/4z1015/2z3243/1z689/1z827/1z594/6z4163/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0198 : QuadLayer := (.leaf certificateQuadLayers5Mask379)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0199 : QuadLayer := (.node layer5x1Part0197 layer5x1Part0198)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0200 : QuadLayer := (.leaf certificateQuadLayers5Mask380)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0201 : QuadLayer := (.leaf certificateQuadLayers5Mask381)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0202 : QuadLayer := (.node layer5x1Part0200 layer5x1Part0201)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0203 : QuadLayer := (.node layer5x1Part0199 layer5x1Part0202)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0204 : QuadLayer := (.node layer5x1Part0196 layer5x1Part0203)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0205 : QuadLayer := (.leaf certificateQuadLayers5Mask382)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0206 : QuadLayer := (.leaf certificateQuadLayers5Mask383)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0207 : QuadLayer := (.node layer5x1Part0205 layer5x1Part0206)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0208 : QuadLayer := (.leaf certificateQuadLayers5Mask384)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0209 : QuadLayer := (.leaf certificateQuadLayers5Mask385)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0210 : QuadLayer := (.node layer5x1Part0208 layer5x1Part0209)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0211 : QuadLayer := (.node layer5x1Part0207 layer5x1Part0210)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0212 : QuadLayer := (.leaf certificateQuadLayers5Mask386)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0213 : QuadLayer := (.leaf certificateQuadLayers5Mask387)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0214 : QuadLayer := (.node layer5x1Part0212 layer5x1Part0213)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0215 : QuadLayer := (.leaf certificateQuadLayers5Mask388)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0216 : QuadLayer := (.leaf certificateQuadLayers5Mask389)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0217 : QuadLayer := (.node layer5x1Part0215 layer5x1Part0216)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0218 : QuadLayer := (.node layer5x1Part0214 layer5x1Part0217)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0219 : QuadLayer := (.node layer5x1Part0211 layer5x1Part0218)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0220 : QuadLayer := (.node layer5x1Part0204 layer5x1Part0219)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0221 : QuadLayer := (.leaf certificateQuadLayers5Mask390)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0222 : QuadLayer := (.leaf certificateQuadLayers5Mask391)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0223 : QuadLayer := (.node layer5x1Part0221 layer5x1Part0222)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0224 : QuadLayer := (.leaf certificateQuadLayers5Mask392)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0225 : QuadLayer := (.leaf certificateQuadLayers5Mask393)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0226 : QuadLayer := (.node layer5x1Part0224 layer5x1Part0225)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0227 : QuadLayer := (.node layer5x1Part0223 layer5x1Part0226)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0228 : QuadLayer := (.leaf certificateQuadLayers5Mask394)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0229 : QuadLayer := (.leaf certificateQuadLayers5Mask395)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0230 : QuadLayer := (.node layer5x1Part0228 layer5x1Part0229)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0231 : QuadLayer := (.leaf certificateQuadLayers5Mask396)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0232 : QuadLayer := (.leaf certificateQuadLayers5Mask397)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0233 : QuadLayer := (.node layer5x1Part0231 layer5x1Part0232)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0234 : QuadLayer := (.node layer5x1Part0230 layer5x1Part0233)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0235 : QuadLayer := (.node layer5x1Part0227 layer5x1Part0234)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0236 : QuadLayer := (.leaf certificateQuadLayers5Mask398)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0237 : QuadLayer := (.leaf certificateQuadLayers5Mask399)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0238 : QuadLayer := (.node layer5x1Part0236 layer5x1Part0237)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0239 : QuadLayer := (.leaf certificateQuadLayers5Mask400)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0240 : QuadLayer := (.leaf certificateQuadLayers5Mask401)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0241 : QuadLayer := (.node layer5x1Part0239 layer5x1Part0240)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0242 : QuadLayer := (.node layer5x1Part0238 layer5x1Part0241)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0243 : QuadLayer := (.leaf certificateQuadLayers5Mask402)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0244 : QuadLayer := (.leaf certificateQuadLayers5Mask403)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0245 : QuadLayer := (.node layer5x1Part0243 layer5x1Part0244)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0246 : QuadLayer := (.leaf certificateQuadLayers5Mask404)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0247 : QuadLayer := (.leaf certificateQuadLayers5Mask405)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0248 : QuadLayer := (.node layer5x1Part0246 layer5x1Part0247)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0249 : QuadLayer := (.node layer5x1Part0245 layer5x1Part0248)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0250 : QuadLayer := (.node layer5x1Part0242 layer5x1Part0249)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0251 : QuadLayer := (.node layer5x1Part0235 layer5x1Part0250)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0252 : QuadLayer := (.node layer5x1Part0220 layer5x1Part0251)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0253 : QuadLayer := (.node layer5x1Part0189 layer5x1Part0252)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0254 : QuadLayer := (.node layer5x1Part0126 layer5x1Part0253)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0255 : QuadLayer := (.leaf certificateQuadLayers5Mask406)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0256 : QuadLayer := (.leaf certificateQuadLayers5Mask407)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0257 : QuadLayer := (.node layer5x1Part0255 layer5x1Part0256)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0258 : QuadLayer := (.leaf certificateQuadLayers5Mask408)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0259 : QuadLayer := (.leaf certificateQuadLayers5Mask409)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0260 : QuadLayer := (.node layer5x1Part0258 layer5x1Part0259)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0261 : QuadLayer := (.node layer5x1Part0257 layer5x1Part0260)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0262 : QuadLayer := (.leaf certificateQuadLayers5Mask410)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0263 : QuadLayer := (.leaf certificateQuadLayers5Mask411)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0264 : QuadLayer := (.node layer5x1Part0262 layer5x1Part0263)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0265 : QuadLayer := (.leaf certificateQuadLayers5Mask412)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0266 : QuadLayer := (.leaf certificateQuadLayers5Mask413)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0267 : QuadLayer := (.node layer5x1Part0265 layer5x1Part0266)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0268 : QuadLayer := (.node layer5x1Part0264 layer5x1Part0267)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0269 : QuadLayer := (.node layer5x1Part0261 layer5x1Part0268)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0270 : QuadLayer := (.leaf certificateQuadLayers5Mask414)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0271 : QuadLayer := (.leaf certificateQuadLayers5Mask415)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0272 : QuadLayer := (.node layer5x1Part0270 layer5x1Part0271)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0273 : QuadLayer := (.leaf certificateQuadLayers5Mask416)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0274 : QuadLayer := (.leaf certificateQuadLayers5Mask417)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0275 : QuadLayer := (.node layer5x1Part0273 layer5x1Part0274)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0276 : QuadLayer := (.node layer5x1Part0272 layer5x1Part0275)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0277 : QuadLayer := (.leaf certificateQuadLayers5Mask418)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0278 : QuadLayer := (.leaf certificateQuadLayers5Mask419)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0279 : QuadLayer := (.node layer5x1Part0277 layer5x1Part0278)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0280 : QuadLayer := (.leaf certificateQuadLayers5Mask420)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0281 : QuadLayer := (.leaf certificateQuadLayers5Mask421)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0282 : QuadLayer := (.node layer5x1Part0280 layer5x1Part0281)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0283 : QuadLayer := (.node layer5x1Part0279 layer5x1Part0282)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0284 : QuadLayer := (.node layer5x1Part0276 layer5x1Part0283)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0285 : QuadLayer := (.node layer5x1Part0269 layer5x1Part0284)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0286 : QuadLayer := (.leaf certificateQuadLayers5Mask422)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0287 : QuadLayer := (.leaf certificateQuadLayers5Mask423)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0288 : QuadLayer := (.node layer5x1Part0286 layer5x1Part0287)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0289 : QuadLayer := (.leaf certificateQuadLayers5Mask424)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0290 : QuadLayer := (.leaf certificateQuadLayers5Mask425)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0291 : QuadLayer := (.node layer5x1Part0289 layer5x1Part0290)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0292 : QuadLayer := (.node layer5x1Part0288 layer5x1Part0291)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0293 : QuadLayer := (.leaf certificateQuadLayers5Mask426)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0294 : QuadLayer := (.leaf certificateQuadLayers5Mask427)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0295 : QuadLayer := (.node layer5x1Part0293 layer5x1Part0294)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0296 : QuadLayer := (.leaf certificateQuadLayers5Mask428)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0297 : QuadLayer := (.leaf certificateQuadLayers5Mask429)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0298 : QuadLayer := (.node layer5x1Part0296 layer5x1Part0297)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0299 : QuadLayer := (.node layer5x1Part0295 layer5x1Part0298)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0300 : QuadLayer := (.node layer5x1Part0292 layer5x1Part0299)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0301 : QuadLayer := (.leaf certificateQuadLayers5Mask430)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0302 : QuadLayer := (.leaf certificateQuadLayers5Mask431)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0303 : QuadLayer := (.node layer5x1Part0301 layer5x1Part0302)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0304 : QuadLayer := (.leaf certificateQuadLayers5Mask432)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0305 : QuadLayer := (.leaf certificateQuadLayers5Mask433)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0306 : QuadLayer := (.node layer5x1Part0304 layer5x1Part0305)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0307 : QuadLayer := (.node layer5x1Part0303 layer5x1Part0306)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0308 : QuadLayer := (.leaf certificateQuadLayers5Mask434)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0309 : QuadLayer := (.leaf certificateQuadLayers5Mask435)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0310 : QuadLayer := (.node layer5x1Part0308 layer5x1Part0309)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0311 : QuadLayer := (.leaf certificateQuadLayers5Mask436)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0312 : QuadLayer := (.leaf certificateQuadLayers5Mask437)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0313 : QuadLayer := (.node layer5x1Part0311 layer5x1Part0312)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0314 : QuadLayer := (.node layer5x1Part0310 layer5x1Part0313)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0315 : QuadLayer := (.node layer5x1Part0307 layer5x1Part0314)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0316 : QuadLayer := (.node layer5x1Part0300 layer5x1Part0315)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0317 : QuadLayer := (.node layer5x1Part0285 layer5x1Part0316)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0318 : QuadLayer := (.leaf certificateQuadLayers5Mask438)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0319 : QuadLayer := (.leaf certificateQuadLayers5Mask439)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0320 : QuadLayer := (.node layer5x1Part0318 layer5x1Part0319)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0321 : QuadLayer := (.leaf certificateQuadLayers5Mask440)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0322 : QuadLayer := (.leaf certificateQuadLayers5Mask441)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0323 : QuadLayer := (.node layer5x1Part0321 layer5x1Part0322)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0324 : QuadLayer := (.node layer5x1Part0320 layer5x1Part0323)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0325 : QuadLayer := (.leaf certificateQuadLayers5Mask442)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0326 : QuadLayer := (.leaf certificateQuadLayers5Mask443)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0327 : QuadLayer := (.node layer5x1Part0325 layer5x1Part0326)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0328 : QuadLayer := (.leaf certificateQuadLayers5Mask444)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0329 : QuadLayer := (.leaf certificateQuadLayers5Mask445)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0330 : QuadLayer := (.node layer5x1Part0328 layer5x1Part0329)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0331 : QuadLayer := (.node layer5x1Part0327 layer5x1Part0330)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0332 : QuadLayer := (.node layer5x1Part0324 layer5x1Part0331)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0333 : QuadLayer := (.leaf certificateQuadLayers5Mask446)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0334 : QuadLayer := (.leaf certificateQuadLayers5Mask447)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0335 : QuadLayer := (.node layer5x1Part0333 layer5x1Part0334)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0336 : QuadLayer := (.leaf certificateQuadLayers5Mask448)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0337 : QuadLayer := (.leaf certificateQuadLayers5Mask449)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0338 : QuadLayer := (.node layer5x1Part0336 layer5x1Part0337)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0339 : QuadLayer := (.node layer5x1Part0335 layer5x1Part0338)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0340 : QuadLayer := (.leaf certificateQuadLayers5Mask450)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0341 : QuadLayer := (.leaf certificateQuadLayers5Mask451)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0342 : QuadLayer := (.node layer5x1Part0340 layer5x1Part0341)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0343 : QuadLayer := (.leaf certificateQuadLayers5Mask452)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0344 : QuadLayer := (.leaf certificateQuadLayers5Mask453)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0345 : QuadLayer := (.node layer5x1Part0343 layer5x1Part0344)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0346 : QuadLayer := (.node layer5x1Part0342 layer5x1Part0345)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0347 : QuadLayer := (.node layer5x1Part0339 layer5x1Part0346)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0348 : QuadLayer := (.node layer5x1Part0332 layer5x1Part0347)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0349 : QuadLayer := (.leaf certificateQuadLayers5Mask454)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0350 : QuadLayer := (.leaf certificateQuadLayers5Mask455)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0351 : QuadLayer := (.node layer5x1Part0349 layer5x1Part0350)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0352 : QuadLayer := (.leaf certificateQuadLayers5Mask456)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0353 : QuadLayer := (.leaf (sunMask%
    ["4z5314/1z1243/1z620/2z1053/2z830/4z3282/4z138/2z168/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0354 : QuadLayer := (.node layer5x1Part0352 layer5x1Part0353)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0355 : QuadLayer := (.node layer5x1Part0351 layer5x1Part0354)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0356 : QuadLayer := (.leaf certificateQuadLayers5Mask457)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0357 : QuadLayer := (.leaf certificateQuadLayers5Mask458)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0358 : QuadLayer := (.node layer5x1Part0356 layer5x1Part0357)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0359 : QuadLayer := (.leaf certificateQuadLayers5Mask459)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0360 : QuadLayer := (.leaf certificateQuadLayers5Mask460)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0361 : QuadLayer := (.node layer5x1Part0359 layer5x1Part0360)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0362 : QuadLayer := (.node layer5x1Part0358 layer5x1Part0361)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0363 : QuadLayer := (.node layer5x1Part0355 layer5x1Part0362)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0364 : QuadLayer := (.leaf certificateQuadLayers5Mask461)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0365 : QuadLayer := (.leaf certificateQuadLayers5Mask462)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0366 : QuadLayer := (.node layer5x1Part0364 layer5x1Part0365)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0367 : QuadLayer := (.leaf certificateQuadLayers5Mask463)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0368 : QuadLayer := (.leaf certificateQuadLayers5Mask464)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0369 : QuadLayer := (.node layer5x1Part0367 layer5x1Part0368)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0370 : QuadLayer := (.node layer5x1Part0366 layer5x1Part0369)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0371 : QuadLayer := (.leaf certificateQuadLayers5Mask465)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0372 : QuadLayer := (.leaf certificateQuadLayers5Mask466)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0373 : QuadLayer := (.node layer5x1Part0371 layer5x1Part0372)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0374 : QuadLayer := (.leaf certificateQuadLayers5Mask467)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0375 : QuadLayer := (.leaf certificateQuadLayers5Mask468)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0376 : QuadLayer := (.node layer5x1Part0374 layer5x1Part0375)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0377 : QuadLayer := (.node layer5x1Part0373 layer5x1Part0376)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0378 : QuadLayer := (.node layer5x1Part0370 layer5x1Part0377)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0379 : QuadLayer := (.node layer5x1Part0363 layer5x1Part0378)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0380 : QuadLayer := (.node layer5x1Part0348 layer5x1Part0379)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0381 : QuadLayer := (.node layer5x1Part0317 layer5x1Part0380)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0382 : QuadLayer := (.leaf certificateQuadLayers5Mask469)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0383 : QuadLayer := (.leaf certificateQuadLayers5Mask470)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0384 : QuadLayer := (.node layer5x1Part0382 layer5x1Part0383)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0385 : QuadLayer := (.leaf certificateQuadLayers5Mask471)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0386 : QuadLayer := (.leaf certificateQuadLayers5Mask472)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0387 : QuadLayer := (.node layer5x1Part0385 layer5x1Part0386)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0388 : QuadLayer := (.node layer5x1Part0384 layer5x1Part0387)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0389 : QuadLayer := (.leaf certificateQuadLayers5Mask473)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0390 : QuadLayer := (.leaf certificateQuadLayers5Mask474)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0391 : QuadLayer := (.node layer5x1Part0389 layer5x1Part0390)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0392 : QuadLayer := (.leaf certificateQuadLayers5Mask475)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0393 : QuadLayer := (.leaf certificateQuadLayers5Mask476)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0394 : QuadLayer := (.node layer5x1Part0392 layer5x1Part0393)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0395 : QuadLayer := (.node layer5x1Part0391 layer5x1Part0394)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0396 : QuadLayer := (.node layer5x1Part0388 layer5x1Part0395)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0397 : QuadLayer := (.leaf certificateQuadLayers5Mask477)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0398 : QuadLayer := (.leaf certificateQuadLayers5Mask478)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0399 : QuadLayer := (.node layer5x1Part0397 layer5x1Part0398)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0400 : QuadLayer := (.leaf certificateQuadLayers5Mask479)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0401 : QuadLayer := (.leaf certificateQuadLayers5Mask480)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0402 : QuadLayer := (.node layer5x1Part0400 layer5x1Part0401)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0403 : QuadLayer := (.node layer5x1Part0399 layer5x1Part0402)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0404 : QuadLayer := (.leaf certificateQuadLayers5Mask481)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0405 : QuadLayer := (.leaf certificateQuadLayers5Mask482)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0406 : QuadLayer := (.node layer5x1Part0404 layer5x1Part0405)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0407 : QuadLayer := (.leaf certificateQuadLayers5Mask483)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0408 : QuadLayer := (.leaf certificateQuadLayers5Mask484)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0409 : QuadLayer := (.node layer5x1Part0407 layer5x1Part0408)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0410 : QuadLayer := (.node layer5x1Part0406 layer5x1Part0409)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0411 : QuadLayer := (.node layer5x1Part0403 layer5x1Part0410)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0412 : QuadLayer := (.node layer5x1Part0396 layer5x1Part0411)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0413 : QuadLayer := (.leaf certificateQuadLayers5Mask485)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0414 : QuadLayer := (.leaf certificateQuadLayers5Mask486)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0415 : QuadLayer := (.node layer5x1Part0413 layer5x1Part0414)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0416 : QuadLayer := (.leaf certificateQuadLayers5Mask487)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0417 : QuadLayer := (.leaf certificateQuadLayers5Mask488)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0418 : QuadLayer := (.node layer5x1Part0416 layer5x1Part0417)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0419 : QuadLayer := (.node layer5x1Part0415 layer5x1Part0418)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0420 : QuadLayer := (.leaf certificateQuadLayers5Mask489)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0421 : QuadLayer := (.leaf certificateQuadLayers5Mask490)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0422 : QuadLayer := (.node layer5x1Part0420 layer5x1Part0421)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0423 : QuadLayer := (.leaf certificateQuadLayers5Mask491)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0424 : QuadLayer := (.leaf certificateQuadLayers5Mask492)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0425 : QuadLayer := (.node layer5x1Part0423 layer5x1Part0424)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0426 : QuadLayer := (.node layer5x1Part0422 layer5x1Part0425)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0427 : QuadLayer := (.node layer5x1Part0419 layer5x1Part0426)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0428 : QuadLayer := (.leaf certificateQuadLayers5Mask493)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0429 : QuadLayer := (.leaf certificateQuadLayers5Mask494)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0430 : QuadLayer := (.node layer5x1Part0428 layer5x1Part0429)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0431 : QuadLayer := (.leaf certificateQuadLayers5Mask495)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0432 : QuadLayer := (.leaf certificateQuadLayers5Mask496)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0433 : QuadLayer := (.node layer5x1Part0431 layer5x1Part0432)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0434 : QuadLayer := (.node layer5x1Part0430 layer5x1Part0433)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0435 : QuadLayer := (.leaf certificateQuadLayers5Mask497)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0436 : QuadLayer := (.leaf certificateQuadLayers5Mask498)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0437 : QuadLayer := (.node layer5x1Part0435 layer5x1Part0436)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0438 : QuadLayer := (.leaf certificateQuadLayers5Mask499)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0439 : QuadLayer := (.leaf certificateQuadLayers5Mask500)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0440 : QuadLayer := (.node layer5x1Part0438 layer5x1Part0439)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0441 : QuadLayer := (.node layer5x1Part0437 layer5x1Part0440)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0442 : QuadLayer := (.node layer5x1Part0434 layer5x1Part0441)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0443 : QuadLayer := (.node layer5x1Part0427 layer5x1Part0442)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0444 : QuadLayer := (.node layer5x1Part0412 layer5x1Part0443)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0445 : QuadLayer := (.leaf certificateQuadLayers5Mask501)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0446 : QuadLayer := (.leaf certificateQuadLayers5Mask502)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0447 : QuadLayer := (.node layer5x1Part0445 layer5x1Part0446)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0448 : QuadLayer := (.leaf certificateQuadLayers5Mask503)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0449 : QuadLayer := (.leaf certificateQuadLayers5Mask504)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0450 : QuadLayer := (.node layer5x1Part0448 layer5x1Part0449)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0451 : QuadLayer := (.node layer5x1Part0447 layer5x1Part0450)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0452 : QuadLayer := (.leaf certificateQuadLayers5Mask505)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0453 : QuadLayer := (.leaf certificateQuadLayers5Mask506)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0454 : QuadLayer := (.node layer5x1Part0452 layer5x1Part0453)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0455 : QuadLayer := (.leaf certificateQuadLayers5Mask507)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0456 : QuadLayer := (.leaf certificateQuadLayers5Mask508)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0457 : QuadLayer := (.node layer5x1Part0455 layer5x1Part0456)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0458 : QuadLayer := (.node layer5x1Part0454 layer5x1Part0457)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0459 : QuadLayer := (.node layer5x1Part0451 layer5x1Part0458)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0460 : QuadLayer := (.leaf certificateQuadLayers5Mask509)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0461 : QuadLayer := (.leaf certificateQuadLayers5Mask510)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0462 : QuadLayer := (.node layer5x1Part0460 layer5x1Part0461)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0463 : QuadLayer := (.leaf certificateQuadLayers5Mask511)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0464 : QuadLayer := (.leaf certificateQuadLayers5Mask512)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0465 : QuadLayer := (.node layer5x1Part0463 layer5x1Part0464)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0466 : QuadLayer := (.node layer5x1Part0462 layer5x1Part0465)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0467 : QuadLayer := (.leaf certificateQuadLayers5Mask513)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0468 : QuadLayer := (.leaf certificateQuadLayers5Mask514)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0469 : QuadLayer := (.node layer5x1Part0467 layer5x1Part0468)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0470 : QuadLayer := (.leaf certificateQuadLayers5Mask515)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0471 : QuadLayer := (.leaf certificateQuadLayers5Mask516)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0472 : QuadLayer := (.node layer5x1Part0470 layer5x1Part0471)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0473 : QuadLayer := (.node layer5x1Part0469 layer5x1Part0472)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0474 : QuadLayer := (.node layer5x1Part0466 layer5x1Part0473)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0475 : QuadLayer := (.node layer5x1Part0459 layer5x1Part0474)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0476 : QuadLayer := (.leaf certificateQuadLayers5Mask517)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0477 : QuadLayer := (.leaf certificateQuadLayers5Mask518)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0478 : QuadLayer := (.node layer5x1Part0476 layer5x1Part0477)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0479 : QuadLayer := (.leaf certificateQuadLayers5Mask519)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0480 : QuadLayer := (.leaf certificateQuadLayers5Mask520)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0481 : QuadLayer := (.node layer5x1Part0479 layer5x1Part0480)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0482 : QuadLayer := (.node layer5x1Part0478 layer5x1Part0481)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0483 : QuadLayer := (.leaf certificateQuadLayers5Mask521)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0484 : QuadLayer := (.leaf certificateQuadLayers5Mask522)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0485 : QuadLayer := (.node layer5x1Part0483 layer5x1Part0484)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0486 : QuadLayer := (.leaf certificateQuadLayers5Mask523)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0487 : QuadLayer := (.leaf certificateQuadLayers5Mask524)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0488 : QuadLayer := (.node layer5x1Part0486 layer5x1Part0487)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0489 : QuadLayer := (.node layer5x1Part0485 layer5x1Part0488)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0490 : QuadLayer := (.node layer5x1Part0482 layer5x1Part0489)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0491 : QuadLayer := (.leaf certificateQuadLayers5Mask525)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0492 : QuadLayer := (.leaf certificateQuadLayers5Mask526)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0493 : QuadLayer := (.node layer5x1Part0491 layer5x1Part0492)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0494 : QuadLayer := (.leaf certificateQuadLayers5Mask527)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0495 : QuadLayer := (.leaf certificateQuadLayers5Mask528)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0496 : QuadLayer := (.node layer5x1Part0494 layer5x1Part0495)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0497 : QuadLayer := (.node layer5x1Part0493 layer5x1Part0496)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0498 : QuadLayer := (.leaf certificateQuadLayers5Mask529)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0499 : QuadLayer := (.leaf certificateQuadLayers5Mask530)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0500 : QuadLayer := (.node layer5x1Part0498 layer5x1Part0499)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0501 : QuadLayer := (.leaf certificateQuadLayers5Mask531)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0502 : QuadLayer := (.leaf certificateQuadLayers5Mask532)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0503 : QuadLayer := (.node layer5x1Part0501 layer5x1Part0502)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0504 : QuadLayer := (.node layer5x1Part0500 layer5x1Part0503)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0505 : QuadLayer := (.node layer5x1Part0497 layer5x1Part0504)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0506 : QuadLayer := (.node layer5x1Part0490 layer5x1Part0505)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0507 : QuadLayer := (.node layer5x1Part0475 layer5x1Part0506)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0508 : QuadLayer := (.node layer5x1Part0444 layer5x1Part0507)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0509 : QuadLayer := (.node layer5x1Part0381 layer5x1Part0508)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0510 : QuadLayer := (.node layer5x1Part0254 layer5x1Part0509)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0511 : QuadLayer := (.leaf certificateQuadLayers5Mask533)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0512 : QuadLayer := (.leaf certificateQuadLayers5Mask534)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0513 : QuadLayer := (.node layer5x1Part0511 layer5x1Part0512)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0514 : QuadLayer := (.leaf certificateQuadLayers5Mask535)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0515 : QuadLayer := (.leaf certificateQuadLayers5Mask536)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0516 : QuadLayer := (.node layer5x1Part0514 layer5x1Part0515)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0517 : QuadLayer := (.node layer5x1Part0513 layer5x1Part0516)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0518 : QuadLayer := (.leaf certificateQuadLayers5Mask537)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0519 : QuadLayer := (.leaf certificateQuadLayers5Mask538)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0520 : QuadLayer := (.node layer5x1Part0518 layer5x1Part0519)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0521 : QuadLayer := (.leaf certificateQuadLayers5Mask539)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0522 : QuadLayer := (.leaf certificateQuadLayers5Mask540)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0523 : QuadLayer := (.node layer5x1Part0521 layer5x1Part0522)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0524 : QuadLayer := (.node layer5x1Part0520 layer5x1Part0523)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0525 : QuadLayer := (.node layer5x1Part0517 layer5x1Part0524)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0526 : QuadLayer := (.leaf certificateQuadLayers5Mask541)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0527 : QuadLayer := (.leaf certificateQuadLayers5Mask542)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0528 : QuadLayer := (.node layer5x1Part0526 layer5x1Part0527)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0529 : QuadLayer := (.leaf certificateQuadLayers5Mask543)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0530 : QuadLayer := (.leaf certificateQuadLayers5Mask544)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0531 : QuadLayer := (.node layer5x1Part0529 layer5x1Part0530)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0532 : QuadLayer := (.node layer5x1Part0528 layer5x1Part0531)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0533 : QuadLayer := (.leaf certificateQuadLayers5Mask545)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0534 : QuadLayer := (.leaf certificateQuadLayers5Mask546)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0535 : QuadLayer := (.node layer5x1Part0533 layer5x1Part0534)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0536 : QuadLayer := (.leaf certificateQuadLayers5Mask547)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0537 : QuadLayer := (.leaf certificateQuadLayers5Mask548)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0538 : QuadLayer := (.node layer5x1Part0536 layer5x1Part0537)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0539 : QuadLayer := (.node layer5x1Part0535 layer5x1Part0538)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0540 : QuadLayer := (.node layer5x1Part0532 layer5x1Part0539)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0541 : QuadLayer := (.node layer5x1Part0525 layer5x1Part0540)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0542 : QuadLayer := (.leaf certificateQuadLayers5Mask549)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0543 : QuadLayer := (.leaf certificateQuadLayers5Mask550)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0544 : QuadLayer := (.node layer5x1Part0542 layer5x1Part0543)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0545 : QuadLayer := (.leaf certificateQuadLayers5Mask551)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0546 : QuadLayer := (.leaf certificateQuadLayers5Mask552)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0547 : QuadLayer := (.node layer5x1Part0545 layer5x1Part0546)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0548 : QuadLayer := (.node layer5x1Part0544 layer5x1Part0547)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0549 : QuadLayer := (.leaf certificateQuadLayers5Mask553)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0550 : QuadLayer := (.leaf certificateQuadLayers5Mask554)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0551 : QuadLayer := (.node layer5x1Part0549 layer5x1Part0550)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0552 : QuadLayer := (.leaf certificateQuadLayers5Mask555)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0553 : QuadLayer := (.leaf certificateQuadLayers5Mask556)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0554 : QuadLayer := (.node layer5x1Part0552 layer5x1Part0553)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0555 : QuadLayer := (.node layer5x1Part0551 layer5x1Part0554)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0556 : QuadLayer := (.node layer5x1Part0548 layer5x1Part0555)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0557 : QuadLayer := (.leaf certificateQuadLayers5Mask557)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0558 : QuadLayer := (.leaf certificateQuadLayers5Mask558)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0559 : QuadLayer := (.node layer5x1Part0557 layer5x1Part0558)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0560 : QuadLayer := (.leaf certificateQuadLayers5Mask559)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0561 : QuadLayer := (.leaf certificateQuadLayers5Mask560)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0562 : QuadLayer := (.node layer5x1Part0560 layer5x1Part0561)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0563 : QuadLayer := (.node layer5x1Part0559 layer5x1Part0562)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0564 : QuadLayer := (.leaf certificateQuadLayers5Mask561)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0565 : QuadLayer := (.leaf certificateQuadLayers5Mask562)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0566 : QuadLayer := (.node layer5x1Part0564 layer5x1Part0565)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0567 : QuadLayer := (.leaf certificateQuadLayers5Mask563)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0568 : QuadLayer := (.leaf certificateQuadLayers5Mask564)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0569 : QuadLayer := (.node layer5x1Part0567 layer5x1Part0568)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0570 : QuadLayer := (.node layer5x1Part0566 layer5x1Part0569)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0571 : QuadLayer := (.node layer5x1Part0563 layer5x1Part0570)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0572 : QuadLayer := (.node layer5x1Part0556 layer5x1Part0571)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0573 : QuadLayer := (.node layer5x1Part0541 layer5x1Part0572)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0575 : QuadLayer := (.node layer5x1Part0573 layer5x1Part0574)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0577 : QuadLayer := (.node layer5x1Part0575 layer5x1Part0576)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0579 : QuadLayer := (.node layer5x1Part0577 layer5x1Part0578)
/-- Generated certificate helper. -/
noncomputable def layer5x1Part0580 : QuadLayer := (.node layer5x1Part0510 layer5x1Part0579)

/-- Generated certificate root. -/
noncomputable def L1 : QuadLayer := layer5x1Part0580

end Sun273568.Quad.Prune5
