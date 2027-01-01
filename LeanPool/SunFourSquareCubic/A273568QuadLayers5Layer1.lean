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
noncomputable def layer5_1_part_0000 : QuadLayer := (.leaf (sunMask%
    ["2z1189/8z1005/8z3076/4z289/2z908/8z5319/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0001 : QuadLayer := (.leaf certificateQuadLayers5Mask288)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0002 : QuadLayer := (.node layer5_1_part_0000 layer5_1_part_0001)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0003 : QuadLayer := (.leaf certificateQuadLayers5Mask289)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0004 : QuadLayer := (.leaf certificateQuadLayers5Mask290)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0005 : QuadLayer := (.node layer5_1_part_0003 layer5_1_part_0004)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0006 : QuadLayer := (.node layer5_1_part_0002 layer5_1_part_0005)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0007 : QuadLayer := (.leaf (sunMask%
    ["1z206/1z433/4z854/8z6967/4z1258/8z1247/1z1255/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0008 : QuadLayer := (.leaf certificateQuadLayers5Mask291)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0009 : QuadLayer := (.node layer5_1_part_0007 layer5_1_part_0008)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0010 : QuadLayer := (.leaf certificateQuadLayers5Mask292)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0011 : QuadLayer := (.leaf certificateQuadLayers5Mask293)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0012 : QuadLayer := (.node layer5_1_part_0010 layer5_1_part_0011)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0013 : QuadLayer := (.node layer5_1_part_0009 layer5_1_part_0012)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0014 : QuadLayer := (.node layer5_1_part_0006 layer5_1_part_0013)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0015 : QuadLayer := (.leaf certificateQuadLayers5Mask294)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0016 : QuadLayer := (.leaf certificateQuadLayers5Mask295)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0017 : QuadLayer := (.node layer5_1_part_0015 layer5_1_part_0016)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0018 : QuadLayer := (.leaf certificateQuadLayers5Mask296)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0019 : QuadLayer := (.leaf (sunMask%
    ["8z545/8z1220/1z206/1z4571/1z173/2z3119/1z492/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0020 : QuadLayer := (.node layer5_1_part_0018 layer5_1_part_0019)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0021 : QuadLayer := (.node layer5_1_part_0017 layer5_1_part_0020)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0022 : QuadLayer := (.leaf certificateQuadLayers5Mask297)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0023 : QuadLayer := (.leaf certificateQuadLayers5Mask298)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0024 : QuadLayer := (.node layer5_1_part_0022 layer5_1_part_0023)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0025 : QuadLayer := (.leaf certificateQuadLayers5Mask299)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0026 : QuadLayer := (.leaf (sunMask%
    ["2z932/1z916/2z1679/2z439/1z2073/4z5723/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0027 : QuadLayer := (.node layer5_1_part_0025 layer5_1_part_0026)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0028 : QuadLayer := (.node layer5_1_part_0024 layer5_1_part_0027)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0029 : QuadLayer := (.node layer5_1_part_0021 layer5_1_part_0028)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0030 : QuadLayer := (.node layer5_1_part_0014 layer5_1_part_0029)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0031 : QuadLayer := (.leaf certificateQuadLayers5Mask300)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0032 : QuadLayer := (.leaf certificateQuadLayers5Mask301)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0033 : QuadLayer := (.node layer5_1_part_0031 layer5_1_part_0032)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0034 : QuadLayer := (.leaf certificateQuadLayers5Mask302)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0035 : QuadLayer := (.leaf certificateQuadLayers5Mask303)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0036 : QuadLayer := (.node layer5_1_part_0034 layer5_1_part_0035)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0037 : QuadLayer := (.node layer5_1_part_0033 layer5_1_part_0036)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0038 : QuadLayer := (.leaf certificateQuadLayers5Mask304)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0039 : QuadLayer := (.leaf certificateQuadLayers5Mask305)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0040 : QuadLayer := (.node layer5_1_part_0038 layer5_1_part_0039)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0041 : QuadLayer := (.leaf certificateQuadLayers5Mask306)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0042 : QuadLayer := (.leaf certificateQuadLayers5Mask307)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0043 : QuadLayer := (.node layer5_1_part_0041 layer5_1_part_0042)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0044 : QuadLayer := (.node layer5_1_part_0040 layer5_1_part_0043)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0045 : QuadLayer := (.node layer5_1_part_0037 layer5_1_part_0044)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0046 : QuadLayer := (.leaf certificateQuadLayers5Mask308)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0047 : QuadLayer := (.leaf certificateQuadLayers5Mask309)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0048 : QuadLayer := (.node layer5_1_part_0046 layer5_1_part_0047)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0049 : QuadLayer := (.leaf certificateQuadLayers5Mask310)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0050 : QuadLayer := (.leaf certificateQuadLayers5Mask311)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0051 : QuadLayer := (.node layer5_1_part_0049 layer5_1_part_0050)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0052 : QuadLayer := (.node layer5_1_part_0048 layer5_1_part_0051)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0053 : QuadLayer := (.leaf certificateQuadLayers5Mask312)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0054 : QuadLayer := (.leaf certificateQuadLayers5Mask313)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0055 : QuadLayer := (.node layer5_1_part_0053 layer5_1_part_0054)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0056 : QuadLayer := (.leaf certificateQuadLayers5Mask314)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0057 : QuadLayer := (.leaf certificateQuadLayers5Mask315)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0058 : QuadLayer := (.node layer5_1_part_0056 layer5_1_part_0057)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0059 : QuadLayer := (.node layer5_1_part_0055 layer5_1_part_0058)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0060 : QuadLayer := (.node layer5_1_part_0052 layer5_1_part_0059)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0061 : QuadLayer := (.node layer5_1_part_0045 layer5_1_part_0060)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0062 : QuadLayer := (.node layer5_1_part_0030 layer5_1_part_0061)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0063 : QuadLayer := (.leaf certificateQuadLayers5Mask316)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0064 : QuadLayer := (.leaf certificateQuadLayers5Mask317)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0065 : QuadLayer := (.node layer5_1_part_0063 layer5_1_part_0064)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0066 : QuadLayer := (.leaf certificateQuadLayers5Mask318)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0067 : QuadLayer := (.leaf certificateQuadLayers5Mask319)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0068 : QuadLayer := (.node layer5_1_part_0066 layer5_1_part_0067)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0069 : QuadLayer := (.node layer5_1_part_0065 layer5_1_part_0068)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0070 : QuadLayer := (.leaf certificateQuadLayers5Mask320)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0071 : QuadLayer := (.leaf certificateQuadLayers5Mask321)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0072 : QuadLayer := (.node layer5_1_part_0070 layer5_1_part_0071)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0073 : QuadLayer := (.leaf certificateQuadLayers5Mask322)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0074 : QuadLayer := (.leaf certificateQuadLayers5Mask323)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0075 : QuadLayer := (.node layer5_1_part_0073 layer5_1_part_0074)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0076 : QuadLayer := (.node layer5_1_part_0072 layer5_1_part_0075)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0077 : QuadLayer := (.node layer5_1_part_0069 layer5_1_part_0076)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0078 : QuadLayer := (.leaf certificateQuadLayers5Mask324)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0079 : QuadLayer := (.leaf certificateQuadLayers5Mask325)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0080 : QuadLayer := (.node layer5_1_part_0078 layer5_1_part_0079)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0081 : QuadLayer := (.leaf certificateQuadLayers5Mask326)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0082 : QuadLayer := (.leaf certificateQuadLayers5Mask327)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0083 : QuadLayer := (.node layer5_1_part_0081 layer5_1_part_0082)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0084 : QuadLayer := (.node layer5_1_part_0080 layer5_1_part_0083)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0085 : QuadLayer := (.leaf certificateQuadLayers5Mask328)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0086 : QuadLayer := (.leaf certificateQuadLayers5Mask329)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0087 : QuadLayer := (.node layer5_1_part_0085 layer5_1_part_0086)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0088 : QuadLayer := (.leaf certificateQuadLayers5Mask330)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0089 : QuadLayer := (.leaf certificateQuadLayers5Mask331)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0090 : QuadLayer := (.node layer5_1_part_0088 layer5_1_part_0089)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0091 : QuadLayer := (.node layer5_1_part_0087 layer5_1_part_0090)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0092 : QuadLayer := (.node layer5_1_part_0084 layer5_1_part_0091)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0093 : QuadLayer := (.node layer5_1_part_0077 layer5_1_part_0092)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0094 : QuadLayer := (.leaf certificateQuadLayers5Mask332)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0095 : QuadLayer := (.leaf certificateQuadLayers5Mask333)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0096 : QuadLayer := (.node layer5_1_part_0094 layer5_1_part_0095)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0097 : QuadLayer := (.leaf certificateQuadLayers5Mask334)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0098 : QuadLayer := (.leaf certificateQuadLayers5Mask335)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0099 : QuadLayer := (.node layer5_1_part_0097 layer5_1_part_0098)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0100 : QuadLayer := (.node layer5_1_part_0096 layer5_1_part_0099)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0101 : QuadLayer := (.leaf certificateQuadLayers5Mask336)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0102 : QuadLayer := (.leaf certificateQuadLayers5Mask337)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0103 : QuadLayer := (.node layer5_1_part_0101 layer5_1_part_0102)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0104 : QuadLayer := (.leaf certificateQuadLayers5Mask338)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0105 : QuadLayer := (.leaf certificateQuadLayers5Mask339)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0106 : QuadLayer := (.node layer5_1_part_0104 layer5_1_part_0105)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0107 : QuadLayer := (.node layer5_1_part_0103 layer5_1_part_0106)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0108 : QuadLayer := (.node layer5_1_part_0100 layer5_1_part_0107)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0109 : QuadLayer := (.leaf certificateQuadLayers5Mask340)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0110 : QuadLayer := (.leaf certificateQuadLayers5Mask341)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0111 : QuadLayer := (.node layer5_1_part_0109 layer5_1_part_0110)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0112 : QuadLayer := (.leaf certificateQuadLayers5Mask342)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0113 : QuadLayer := (.leaf certificateQuadLayers5Mask343)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0114 : QuadLayer := (.node layer5_1_part_0112 layer5_1_part_0113)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0115 : QuadLayer := (.node layer5_1_part_0111 layer5_1_part_0114)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0116 : QuadLayer := (.leaf certificateQuadLayers5Mask344)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0117 : QuadLayer := (.leaf certificateQuadLayers5Mask345)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0118 : QuadLayer := (.node layer5_1_part_0116 layer5_1_part_0117)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0119 : QuadLayer := (.leaf certificateQuadLayers5Mask346)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0120 : QuadLayer := (.leaf certificateQuadLayers5Mask347)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0121 : QuadLayer := (.node layer5_1_part_0119 layer5_1_part_0120)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0122 : QuadLayer := (.node layer5_1_part_0118 layer5_1_part_0121)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0123 : QuadLayer := (.node layer5_1_part_0115 layer5_1_part_0122)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0124 : QuadLayer := (.node layer5_1_part_0108 layer5_1_part_0123)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0125 : QuadLayer := (.node layer5_1_part_0093 layer5_1_part_0124)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0126 : QuadLayer := (.node layer5_1_part_0062 layer5_1_part_0125)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0127 : QuadLayer := (.leaf (sunMask%
    ["2z2353/1z1206/8z3369/1z2160/2z187/1z120/8z206/8z1034/8z1776/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0128 : QuadLayer := (.leaf certificateQuadLayers5Mask348)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0129 : QuadLayer := (.node layer5_1_part_0127 layer5_1_part_0128)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0130 : QuadLayer := (.leaf certificateQuadLayers5Mask349)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0131 : QuadLayer := (.leaf certificateQuadLayers5Mask350)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0132 : QuadLayer := (.node layer5_1_part_0130 layer5_1_part_0131)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0133 : QuadLayer := (.node layer5_1_part_0129 layer5_1_part_0132)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0134 : QuadLayer := (.leaf certificateQuadLayers5Mask351)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0135 : QuadLayer := (.leaf certificateQuadLayers5Mask352)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0136 : QuadLayer := (.node layer5_1_part_0134 layer5_1_part_0135)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0137 : QuadLayer := (.leaf (sunMask%
    ["1z3108/1z883/2z1766/2z1353/4z68/4z1485/1z36/8z2202/4z140/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0138 : QuadLayer := (.leaf certificateQuadLayers5Mask353)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0139 : QuadLayer := (.node layer5_1_part_0137 layer5_1_part_0138)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0140 : QuadLayer := (.node layer5_1_part_0136 layer5_1_part_0139)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0141 : QuadLayer := (.node layer5_1_part_0133 layer5_1_part_0140)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0142 : QuadLayer := (.leaf certificateQuadLayers5Mask354)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0143 : QuadLayer := (.leaf certificateQuadLayers5Mask355)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0144 : QuadLayer := (.node layer5_1_part_0142 layer5_1_part_0143)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0145 : QuadLayer := (.leaf certificateQuadLayers5Mask356)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0146 : QuadLayer := (.leaf certificateQuadLayers5Mask357)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0147 : QuadLayer := (.node layer5_1_part_0145 layer5_1_part_0146)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0148 : QuadLayer := (.node layer5_1_part_0144 layer5_1_part_0147)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0149 : QuadLayer := (.leaf certificateQuadLayers5Mask358)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0150 : QuadLayer := (.leaf certificateQuadLayers5Mask359)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0151 : QuadLayer := (.node layer5_1_part_0149 layer5_1_part_0150)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0152 : QuadLayer := (.leaf certificateQuadLayers5Mask360)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0153 : QuadLayer := (.leaf certificateQuadLayers5Mask361)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0154 : QuadLayer := (.node layer5_1_part_0152 layer5_1_part_0153)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0155 : QuadLayer := (.node layer5_1_part_0151 layer5_1_part_0154)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0156 : QuadLayer := (.node layer5_1_part_0148 layer5_1_part_0155)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0157 : QuadLayer := (.node layer5_1_part_0141 layer5_1_part_0156)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0158 : QuadLayer := (.leaf certificateQuadLayers5Mask362)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0159 : QuadLayer := (.leaf certificateQuadLayers5Mask363)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0160 : QuadLayer := (.node layer5_1_part_0158 layer5_1_part_0159)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0161 : QuadLayer := (.leaf certificateQuadLayers5Mask364)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0162 : QuadLayer := (.leaf certificateQuadLayers5Mask365)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0163 : QuadLayer := (.node layer5_1_part_0161 layer5_1_part_0162)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0164 : QuadLayer := (.node layer5_1_part_0160 layer5_1_part_0163)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0165 : QuadLayer := (.leaf certificateQuadLayers5Mask366)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0166 : QuadLayer := (.leaf certificateQuadLayers5Mask367)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0167 : QuadLayer := (.node layer5_1_part_0165 layer5_1_part_0166)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0168 : QuadLayer := (.leaf certificateQuadLayers5Mask368)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0169 : QuadLayer := (.leaf certificateQuadLayers5Mask369)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0170 : QuadLayer := (.node layer5_1_part_0168 layer5_1_part_0169)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0171 : QuadLayer := (.node layer5_1_part_0167 layer5_1_part_0170)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0172 : QuadLayer := (.node layer5_1_part_0164 layer5_1_part_0171)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0173 : QuadLayer := (.leaf (sunMask%
    ["8z206/8z1241/8z1415/2z396/1z656/8z2658/2z1721/1z4095/1z689/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0174 : QuadLayer := (.leaf certificateQuadLayers5Mask370)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0175 : QuadLayer := (.node layer5_1_part_0173 layer5_1_part_0174)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0176 : QuadLayer := (.leaf certificateQuadLayers5Mask371)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0177 : QuadLayer := (.leaf certificateQuadLayers5Mask372)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0178 : QuadLayer := (.node layer5_1_part_0176 layer5_1_part_0177)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0179 : QuadLayer := (.node layer5_1_part_0175 layer5_1_part_0178)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0180 : QuadLayer := (.leaf (sunMask%
    ["8z1262/8z3012/4z3306/8z340/4z259/8z69/2z2538/4z472/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0181 : QuadLayer := (.leaf certificateQuadLayers5Mask373)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0182 : QuadLayer := (.node layer5_1_part_0180 layer5_1_part_0181)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0183 : QuadLayer := (.leaf certificateQuadLayers5Mask374)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0184 : QuadLayer := (.leaf (sunMask%
    ["4z895/2z954/4z9408/8z54/2z404/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0185 : QuadLayer := (.node layer5_1_part_0183 layer5_1_part_0184)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0186 : QuadLayer := (.node layer5_1_part_0182 layer5_1_part_0185)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0187 : QuadLayer := (.node layer5_1_part_0179 layer5_1_part_0186)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0188 : QuadLayer := (.node layer5_1_part_0172 layer5_1_part_0187)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0189 : QuadLayer := (.node layer5_1_part_0157 layer5_1_part_0188)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0190 : QuadLayer := (.leaf certificateQuadLayers5Mask375)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0191 : QuadLayer := (.leaf certificateQuadLayers5Mask376)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0192 : QuadLayer := (.node layer5_1_part_0190 layer5_1_part_0191)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0193 : QuadLayer := (.leaf certificateQuadLayers5Mask377)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0194 : QuadLayer := (.leaf certificateQuadLayers5Mask378)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0195 : QuadLayer := (.node layer5_1_part_0193 layer5_1_part_0194)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0196 : QuadLayer := (.node layer5_1_part_0192 layer5_1_part_0195)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0197 : QuadLayer := (.leaf (sunMask%
    ["2z83/8z398/8z14/8z1643/4z1015/2z3243/1z689/1z827/1z594/6z4163/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0198 : QuadLayer := (.leaf certificateQuadLayers5Mask379)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0199 : QuadLayer := (.node layer5_1_part_0197 layer5_1_part_0198)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0200 : QuadLayer := (.leaf certificateQuadLayers5Mask380)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0201 : QuadLayer := (.leaf certificateQuadLayers5Mask381)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0202 : QuadLayer := (.node layer5_1_part_0200 layer5_1_part_0201)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0203 : QuadLayer := (.node layer5_1_part_0199 layer5_1_part_0202)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0204 : QuadLayer := (.node layer5_1_part_0196 layer5_1_part_0203)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0205 : QuadLayer := (.leaf certificateQuadLayers5Mask382)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0206 : QuadLayer := (.leaf certificateQuadLayers5Mask383)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0207 : QuadLayer := (.node layer5_1_part_0205 layer5_1_part_0206)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0208 : QuadLayer := (.leaf certificateQuadLayers5Mask384)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0209 : QuadLayer := (.leaf certificateQuadLayers5Mask385)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0210 : QuadLayer := (.node layer5_1_part_0208 layer5_1_part_0209)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0211 : QuadLayer := (.node layer5_1_part_0207 layer5_1_part_0210)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0212 : QuadLayer := (.leaf certificateQuadLayers5Mask386)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0213 : QuadLayer := (.leaf certificateQuadLayers5Mask387)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0214 : QuadLayer := (.node layer5_1_part_0212 layer5_1_part_0213)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0215 : QuadLayer := (.leaf certificateQuadLayers5Mask388)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0216 : QuadLayer := (.leaf certificateQuadLayers5Mask389)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0217 : QuadLayer := (.node layer5_1_part_0215 layer5_1_part_0216)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0218 : QuadLayer := (.node layer5_1_part_0214 layer5_1_part_0217)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0219 : QuadLayer := (.node layer5_1_part_0211 layer5_1_part_0218)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0220 : QuadLayer := (.node layer5_1_part_0204 layer5_1_part_0219)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0221 : QuadLayer := (.leaf certificateQuadLayers5Mask390)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0222 : QuadLayer := (.leaf certificateQuadLayers5Mask391)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0223 : QuadLayer := (.node layer5_1_part_0221 layer5_1_part_0222)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0224 : QuadLayer := (.leaf certificateQuadLayers5Mask392)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0225 : QuadLayer := (.leaf certificateQuadLayers5Mask393)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0226 : QuadLayer := (.node layer5_1_part_0224 layer5_1_part_0225)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0227 : QuadLayer := (.node layer5_1_part_0223 layer5_1_part_0226)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0228 : QuadLayer := (.leaf certificateQuadLayers5Mask394)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0229 : QuadLayer := (.leaf certificateQuadLayers5Mask395)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0230 : QuadLayer := (.node layer5_1_part_0228 layer5_1_part_0229)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0231 : QuadLayer := (.leaf certificateQuadLayers5Mask396)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0232 : QuadLayer := (.leaf certificateQuadLayers5Mask397)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0233 : QuadLayer := (.node layer5_1_part_0231 layer5_1_part_0232)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0234 : QuadLayer := (.node layer5_1_part_0230 layer5_1_part_0233)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0235 : QuadLayer := (.node layer5_1_part_0227 layer5_1_part_0234)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0236 : QuadLayer := (.leaf certificateQuadLayers5Mask398)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0237 : QuadLayer := (.leaf certificateQuadLayers5Mask399)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0238 : QuadLayer := (.node layer5_1_part_0236 layer5_1_part_0237)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0239 : QuadLayer := (.leaf certificateQuadLayers5Mask400)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0240 : QuadLayer := (.leaf certificateQuadLayers5Mask401)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0241 : QuadLayer := (.node layer5_1_part_0239 layer5_1_part_0240)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0242 : QuadLayer := (.node layer5_1_part_0238 layer5_1_part_0241)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0243 : QuadLayer := (.leaf certificateQuadLayers5Mask402)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0244 : QuadLayer := (.leaf certificateQuadLayers5Mask403)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0245 : QuadLayer := (.node layer5_1_part_0243 layer5_1_part_0244)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0246 : QuadLayer := (.leaf certificateQuadLayers5Mask404)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0247 : QuadLayer := (.leaf certificateQuadLayers5Mask405)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0248 : QuadLayer := (.node layer5_1_part_0246 layer5_1_part_0247)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0249 : QuadLayer := (.node layer5_1_part_0245 layer5_1_part_0248)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0250 : QuadLayer := (.node layer5_1_part_0242 layer5_1_part_0249)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0251 : QuadLayer := (.node layer5_1_part_0235 layer5_1_part_0250)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0252 : QuadLayer := (.node layer5_1_part_0220 layer5_1_part_0251)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0253 : QuadLayer := (.node layer5_1_part_0189 layer5_1_part_0252)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0254 : QuadLayer := (.node layer5_1_part_0126 layer5_1_part_0253)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0255 : QuadLayer := (.leaf certificateQuadLayers5Mask406)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0256 : QuadLayer := (.leaf certificateQuadLayers5Mask407)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0257 : QuadLayer := (.node layer5_1_part_0255 layer5_1_part_0256)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0258 : QuadLayer := (.leaf certificateQuadLayers5Mask408)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0259 : QuadLayer := (.leaf certificateQuadLayers5Mask409)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0260 : QuadLayer := (.node layer5_1_part_0258 layer5_1_part_0259)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0261 : QuadLayer := (.node layer5_1_part_0257 layer5_1_part_0260)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0262 : QuadLayer := (.leaf certificateQuadLayers5Mask410)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0263 : QuadLayer := (.leaf certificateQuadLayers5Mask411)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0264 : QuadLayer := (.node layer5_1_part_0262 layer5_1_part_0263)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0265 : QuadLayer := (.leaf certificateQuadLayers5Mask412)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0266 : QuadLayer := (.leaf certificateQuadLayers5Mask413)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0267 : QuadLayer := (.node layer5_1_part_0265 layer5_1_part_0266)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0268 : QuadLayer := (.node layer5_1_part_0264 layer5_1_part_0267)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0269 : QuadLayer := (.node layer5_1_part_0261 layer5_1_part_0268)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0270 : QuadLayer := (.leaf certificateQuadLayers5Mask414)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0271 : QuadLayer := (.leaf certificateQuadLayers5Mask415)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0272 : QuadLayer := (.node layer5_1_part_0270 layer5_1_part_0271)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0273 : QuadLayer := (.leaf certificateQuadLayers5Mask416)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0274 : QuadLayer := (.leaf certificateQuadLayers5Mask417)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0275 : QuadLayer := (.node layer5_1_part_0273 layer5_1_part_0274)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0276 : QuadLayer := (.node layer5_1_part_0272 layer5_1_part_0275)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0277 : QuadLayer := (.leaf certificateQuadLayers5Mask418)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0278 : QuadLayer := (.leaf certificateQuadLayers5Mask419)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0279 : QuadLayer := (.node layer5_1_part_0277 layer5_1_part_0278)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0280 : QuadLayer := (.leaf certificateQuadLayers5Mask420)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0281 : QuadLayer := (.leaf certificateQuadLayers5Mask421)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0282 : QuadLayer := (.node layer5_1_part_0280 layer5_1_part_0281)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0283 : QuadLayer := (.node layer5_1_part_0279 layer5_1_part_0282)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0284 : QuadLayer := (.node layer5_1_part_0276 layer5_1_part_0283)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0285 : QuadLayer := (.node layer5_1_part_0269 layer5_1_part_0284)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0286 : QuadLayer := (.leaf certificateQuadLayers5Mask422)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0287 : QuadLayer := (.leaf certificateQuadLayers5Mask423)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0288 : QuadLayer := (.node layer5_1_part_0286 layer5_1_part_0287)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0289 : QuadLayer := (.leaf certificateQuadLayers5Mask424)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0290 : QuadLayer := (.leaf certificateQuadLayers5Mask425)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0291 : QuadLayer := (.node layer5_1_part_0289 layer5_1_part_0290)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0292 : QuadLayer := (.node layer5_1_part_0288 layer5_1_part_0291)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0293 : QuadLayer := (.leaf certificateQuadLayers5Mask426)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0294 : QuadLayer := (.leaf certificateQuadLayers5Mask427)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0295 : QuadLayer := (.node layer5_1_part_0293 layer5_1_part_0294)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0296 : QuadLayer := (.leaf certificateQuadLayers5Mask428)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0297 : QuadLayer := (.leaf certificateQuadLayers5Mask429)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0298 : QuadLayer := (.node layer5_1_part_0296 layer5_1_part_0297)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0299 : QuadLayer := (.node layer5_1_part_0295 layer5_1_part_0298)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0300 : QuadLayer := (.node layer5_1_part_0292 layer5_1_part_0299)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0301 : QuadLayer := (.leaf certificateQuadLayers5Mask430)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0302 : QuadLayer := (.leaf certificateQuadLayers5Mask431)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0303 : QuadLayer := (.node layer5_1_part_0301 layer5_1_part_0302)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0304 : QuadLayer := (.leaf certificateQuadLayers5Mask432)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0305 : QuadLayer := (.leaf certificateQuadLayers5Mask433)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0306 : QuadLayer := (.node layer5_1_part_0304 layer5_1_part_0305)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0307 : QuadLayer := (.node layer5_1_part_0303 layer5_1_part_0306)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0308 : QuadLayer := (.leaf certificateQuadLayers5Mask434)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0309 : QuadLayer := (.leaf certificateQuadLayers5Mask435)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0310 : QuadLayer := (.node layer5_1_part_0308 layer5_1_part_0309)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0311 : QuadLayer := (.leaf certificateQuadLayers5Mask436)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0312 : QuadLayer := (.leaf certificateQuadLayers5Mask437)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0313 : QuadLayer := (.node layer5_1_part_0311 layer5_1_part_0312)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0314 : QuadLayer := (.node layer5_1_part_0310 layer5_1_part_0313)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0315 : QuadLayer := (.node layer5_1_part_0307 layer5_1_part_0314)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0316 : QuadLayer := (.node layer5_1_part_0300 layer5_1_part_0315)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0317 : QuadLayer := (.node layer5_1_part_0285 layer5_1_part_0316)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0318 : QuadLayer := (.leaf certificateQuadLayers5Mask438)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0319 : QuadLayer := (.leaf certificateQuadLayers5Mask439)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0320 : QuadLayer := (.node layer5_1_part_0318 layer5_1_part_0319)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0321 : QuadLayer := (.leaf certificateQuadLayers5Mask440)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0322 : QuadLayer := (.leaf certificateQuadLayers5Mask441)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0323 : QuadLayer := (.node layer5_1_part_0321 layer5_1_part_0322)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0324 : QuadLayer := (.node layer5_1_part_0320 layer5_1_part_0323)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0325 : QuadLayer := (.leaf certificateQuadLayers5Mask442)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0326 : QuadLayer := (.leaf certificateQuadLayers5Mask443)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0327 : QuadLayer := (.node layer5_1_part_0325 layer5_1_part_0326)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0328 : QuadLayer := (.leaf certificateQuadLayers5Mask444)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0329 : QuadLayer := (.leaf certificateQuadLayers5Mask445)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0330 : QuadLayer := (.node layer5_1_part_0328 layer5_1_part_0329)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0331 : QuadLayer := (.node layer5_1_part_0327 layer5_1_part_0330)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0332 : QuadLayer := (.node layer5_1_part_0324 layer5_1_part_0331)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0333 : QuadLayer := (.leaf certificateQuadLayers5Mask446)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0334 : QuadLayer := (.leaf certificateQuadLayers5Mask447)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0335 : QuadLayer := (.node layer5_1_part_0333 layer5_1_part_0334)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0336 : QuadLayer := (.leaf certificateQuadLayers5Mask448)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0337 : QuadLayer := (.leaf certificateQuadLayers5Mask449)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0338 : QuadLayer := (.node layer5_1_part_0336 layer5_1_part_0337)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0339 : QuadLayer := (.node layer5_1_part_0335 layer5_1_part_0338)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0340 : QuadLayer := (.leaf certificateQuadLayers5Mask450)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0341 : QuadLayer := (.leaf certificateQuadLayers5Mask451)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0342 : QuadLayer := (.node layer5_1_part_0340 layer5_1_part_0341)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0343 : QuadLayer := (.leaf certificateQuadLayers5Mask452)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0344 : QuadLayer := (.leaf certificateQuadLayers5Mask453)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0345 : QuadLayer := (.node layer5_1_part_0343 layer5_1_part_0344)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0346 : QuadLayer := (.node layer5_1_part_0342 layer5_1_part_0345)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0347 : QuadLayer := (.node layer5_1_part_0339 layer5_1_part_0346)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0348 : QuadLayer := (.node layer5_1_part_0332 layer5_1_part_0347)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0349 : QuadLayer := (.leaf certificateQuadLayers5Mask454)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0350 : QuadLayer := (.leaf certificateQuadLayers5Mask455)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0351 : QuadLayer := (.node layer5_1_part_0349 layer5_1_part_0350)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0352 : QuadLayer := (.leaf certificateQuadLayers5Mask456)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0353 : QuadLayer := (.leaf (sunMask%
    ["4z5314/1z1243/1z620/2z1053/2z830/4z3282/4z138/2z168/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0354 : QuadLayer := (.node layer5_1_part_0352 layer5_1_part_0353)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0355 : QuadLayer := (.node layer5_1_part_0351 layer5_1_part_0354)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0356 : QuadLayer := (.leaf certificateQuadLayers5Mask457)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0357 : QuadLayer := (.leaf certificateQuadLayers5Mask458)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0358 : QuadLayer := (.node layer5_1_part_0356 layer5_1_part_0357)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0359 : QuadLayer := (.leaf certificateQuadLayers5Mask459)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0360 : QuadLayer := (.leaf certificateQuadLayers5Mask460)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0361 : QuadLayer := (.node layer5_1_part_0359 layer5_1_part_0360)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0362 : QuadLayer := (.node layer5_1_part_0358 layer5_1_part_0361)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0363 : QuadLayer := (.node layer5_1_part_0355 layer5_1_part_0362)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0364 : QuadLayer := (.leaf certificateQuadLayers5Mask461)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0365 : QuadLayer := (.leaf certificateQuadLayers5Mask462)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0366 : QuadLayer := (.node layer5_1_part_0364 layer5_1_part_0365)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0367 : QuadLayer := (.leaf certificateQuadLayers5Mask463)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0368 : QuadLayer := (.leaf certificateQuadLayers5Mask464)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0369 : QuadLayer := (.node layer5_1_part_0367 layer5_1_part_0368)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0370 : QuadLayer := (.node layer5_1_part_0366 layer5_1_part_0369)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0371 : QuadLayer := (.leaf certificateQuadLayers5Mask465)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0372 : QuadLayer := (.leaf certificateQuadLayers5Mask466)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0373 : QuadLayer := (.node layer5_1_part_0371 layer5_1_part_0372)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0374 : QuadLayer := (.leaf certificateQuadLayers5Mask467)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0375 : QuadLayer := (.leaf certificateQuadLayers5Mask468)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0376 : QuadLayer := (.node layer5_1_part_0374 layer5_1_part_0375)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0377 : QuadLayer := (.node layer5_1_part_0373 layer5_1_part_0376)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0378 : QuadLayer := (.node layer5_1_part_0370 layer5_1_part_0377)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0379 : QuadLayer := (.node layer5_1_part_0363 layer5_1_part_0378)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0380 : QuadLayer := (.node layer5_1_part_0348 layer5_1_part_0379)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0381 : QuadLayer := (.node layer5_1_part_0317 layer5_1_part_0380)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0382 : QuadLayer := (.leaf certificateQuadLayers5Mask469)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0383 : QuadLayer := (.leaf certificateQuadLayers5Mask470)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0384 : QuadLayer := (.node layer5_1_part_0382 layer5_1_part_0383)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0385 : QuadLayer := (.leaf certificateQuadLayers5Mask471)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0386 : QuadLayer := (.leaf certificateQuadLayers5Mask472)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0387 : QuadLayer := (.node layer5_1_part_0385 layer5_1_part_0386)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0388 : QuadLayer := (.node layer5_1_part_0384 layer5_1_part_0387)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0389 : QuadLayer := (.leaf certificateQuadLayers5Mask473)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0390 : QuadLayer := (.leaf certificateQuadLayers5Mask474)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0391 : QuadLayer := (.node layer5_1_part_0389 layer5_1_part_0390)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0392 : QuadLayer := (.leaf certificateQuadLayers5Mask475)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0393 : QuadLayer := (.leaf certificateQuadLayers5Mask476)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0394 : QuadLayer := (.node layer5_1_part_0392 layer5_1_part_0393)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0395 : QuadLayer := (.node layer5_1_part_0391 layer5_1_part_0394)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0396 : QuadLayer := (.node layer5_1_part_0388 layer5_1_part_0395)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0397 : QuadLayer := (.leaf certificateQuadLayers5Mask477)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0398 : QuadLayer := (.leaf certificateQuadLayers5Mask478)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0399 : QuadLayer := (.node layer5_1_part_0397 layer5_1_part_0398)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0400 : QuadLayer := (.leaf certificateQuadLayers5Mask479)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0401 : QuadLayer := (.leaf certificateQuadLayers5Mask480)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0402 : QuadLayer := (.node layer5_1_part_0400 layer5_1_part_0401)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0403 : QuadLayer := (.node layer5_1_part_0399 layer5_1_part_0402)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0404 : QuadLayer := (.leaf certificateQuadLayers5Mask481)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0405 : QuadLayer := (.leaf certificateQuadLayers5Mask482)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0406 : QuadLayer := (.node layer5_1_part_0404 layer5_1_part_0405)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0407 : QuadLayer := (.leaf certificateQuadLayers5Mask483)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0408 : QuadLayer := (.leaf certificateQuadLayers5Mask484)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0409 : QuadLayer := (.node layer5_1_part_0407 layer5_1_part_0408)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0410 : QuadLayer := (.node layer5_1_part_0406 layer5_1_part_0409)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0411 : QuadLayer := (.node layer5_1_part_0403 layer5_1_part_0410)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0412 : QuadLayer := (.node layer5_1_part_0396 layer5_1_part_0411)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0413 : QuadLayer := (.leaf certificateQuadLayers5Mask485)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0414 : QuadLayer := (.leaf certificateQuadLayers5Mask486)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0415 : QuadLayer := (.node layer5_1_part_0413 layer5_1_part_0414)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0416 : QuadLayer := (.leaf certificateQuadLayers5Mask487)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0417 : QuadLayer := (.leaf certificateQuadLayers5Mask488)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0418 : QuadLayer := (.node layer5_1_part_0416 layer5_1_part_0417)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0419 : QuadLayer := (.node layer5_1_part_0415 layer5_1_part_0418)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0420 : QuadLayer := (.leaf certificateQuadLayers5Mask489)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0421 : QuadLayer := (.leaf certificateQuadLayers5Mask490)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0422 : QuadLayer := (.node layer5_1_part_0420 layer5_1_part_0421)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0423 : QuadLayer := (.leaf certificateQuadLayers5Mask491)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0424 : QuadLayer := (.leaf certificateQuadLayers5Mask492)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0425 : QuadLayer := (.node layer5_1_part_0423 layer5_1_part_0424)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0426 : QuadLayer := (.node layer5_1_part_0422 layer5_1_part_0425)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0427 : QuadLayer := (.node layer5_1_part_0419 layer5_1_part_0426)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0428 : QuadLayer := (.leaf certificateQuadLayers5Mask493)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0429 : QuadLayer := (.leaf certificateQuadLayers5Mask494)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0430 : QuadLayer := (.node layer5_1_part_0428 layer5_1_part_0429)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0431 : QuadLayer := (.leaf certificateQuadLayers5Mask495)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0432 : QuadLayer := (.leaf certificateQuadLayers5Mask496)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0433 : QuadLayer := (.node layer5_1_part_0431 layer5_1_part_0432)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0434 : QuadLayer := (.node layer5_1_part_0430 layer5_1_part_0433)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0435 : QuadLayer := (.leaf certificateQuadLayers5Mask497)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0436 : QuadLayer := (.leaf certificateQuadLayers5Mask498)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0437 : QuadLayer := (.node layer5_1_part_0435 layer5_1_part_0436)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0438 : QuadLayer := (.leaf certificateQuadLayers5Mask499)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0439 : QuadLayer := (.leaf certificateQuadLayers5Mask500)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0440 : QuadLayer := (.node layer5_1_part_0438 layer5_1_part_0439)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0441 : QuadLayer := (.node layer5_1_part_0437 layer5_1_part_0440)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0442 : QuadLayer := (.node layer5_1_part_0434 layer5_1_part_0441)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0443 : QuadLayer := (.node layer5_1_part_0427 layer5_1_part_0442)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0444 : QuadLayer := (.node layer5_1_part_0412 layer5_1_part_0443)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0445 : QuadLayer := (.leaf certificateQuadLayers5Mask501)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0446 : QuadLayer := (.leaf certificateQuadLayers5Mask502)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0447 : QuadLayer := (.node layer5_1_part_0445 layer5_1_part_0446)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0448 : QuadLayer := (.leaf certificateQuadLayers5Mask503)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0449 : QuadLayer := (.leaf certificateQuadLayers5Mask504)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0450 : QuadLayer := (.node layer5_1_part_0448 layer5_1_part_0449)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0451 : QuadLayer := (.node layer5_1_part_0447 layer5_1_part_0450)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0452 : QuadLayer := (.leaf certificateQuadLayers5Mask505)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0453 : QuadLayer := (.leaf certificateQuadLayers5Mask506)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0454 : QuadLayer := (.node layer5_1_part_0452 layer5_1_part_0453)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0455 : QuadLayer := (.leaf certificateQuadLayers5Mask507)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0456 : QuadLayer := (.leaf certificateQuadLayers5Mask508)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0457 : QuadLayer := (.node layer5_1_part_0455 layer5_1_part_0456)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0458 : QuadLayer := (.node layer5_1_part_0454 layer5_1_part_0457)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0459 : QuadLayer := (.node layer5_1_part_0451 layer5_1_part_0458)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0460 : QuadLayer := (.leaf certificateQuadLayers5Mask509)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0461 : QuadLayer := (.leaf certificateQuadLayers5Mask510)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0462 : QuadLayer := (.node layer5_1_part_0460 layer5_1_part_0461)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0463 : QuadLayer := (.leaf certificateQuadLayers5Mask511)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0464 : QuadLayer := (.leaf certificateQuadLayers5Mask512)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0465 : QuadLayer := (.node layer5_1_part_0463 layer5_1_part_0464)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0466 : QuadLayer := (.node layer5_1_part_0462 layer5_1_part_0465)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0467 : QuadLayer := (.leaf certificateQuadLayers5Mask513)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0468 : QuadLayer := (.leaf certificateQuadLayers5Mask514)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0469 : QuadLayer := (.node layer5_1_part_0467 layer5_1_part_0468)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0470 : QuadLayer := (.leaf certificateQuadLayers5Mask515)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0471 : QuadLayer := (.leaf certificateQuadLayers5Mask516)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0472 : QuadLayer := (.node layer5_1_part_0470 layer5_1_part_0471)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0473 : QuadLayer := (.node layer5_1_part_0469 layer5_1_part_0472)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0474 : QuadLayer := (.node layer5_1_part_0466 layer5_1_part_0473)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0475 : QuadLayer := (.node layer5_1_part_0459 layer5_1_part_0474)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0476 : QuadLayer := (.leaf certificateQuadLayers5Mask517)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0477 : QuadLayer := (.leaf certificateQuadLayers5Mask518)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0478 : QuadLayer := (.node layer5_1_part_0476 layer5_1_part_0477)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0479 : QuadLayer := (.leaf certificateQuadLayers5Mask519)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0480 : QuadLayer := (.leaf certificateQuadLayers5Mask520)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0481 : QuadLayer := (.node layer5_1_part_0479 layer5_1_part_0480)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0482 : QuadLayer := (.node layer5_1_part_0478 layer5_1_part_0481)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0483 : QuadLayer := (.leaf certificateQuadLayers5Mask521)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0484 : QuadLayer := (.leaf certificateQuadLayers5Mask522)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0485 : QuadLayer := (.node layer5_1_part_0483 layer5_1_part_0484)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0486 : QuadLayer := (.leaf certificateQuadLayers5Mask523)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0487 : QuadLayer := (.leaf certificateQuadLayers5Mask524)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0488 : QuadLayer := (.node layer5_1_part_0486 layer5_1_part_0487)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0489 : QuadLayer := (.node layer5_1_part_0485 layer5_1_part_0488)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0490 : QuadLayer := (.node layer5_1_part_0482 layer5_1_part_0489)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0491 : QuadLayer := (.leaf certificateQuadLayers5Mask525)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0492 : QuadLayer := (.leaf certificateQuadLayers5Mask526)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0493 : QuadLayer := (.node layer5_1_part_0491 layer5_1_part_0492)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0494 : QuadLayer := (.leaf certificateQuadLayers5Mask527)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0495 : QuadLayer := (.leaf certificateQuadLayers5Mask528)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0496 : QuadLayer := (.node layer5_1_part_0494 layer5_1_part_0495)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0497 : QuadLayer := (.node layer5_1_part_0493 layer5_1_part_0496)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0498 : QuadLayer := (.leaf certificateQuadLayers5Mask529)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0499 : QuadLayer := (.leaf certificateQuadLayers5Mask530)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0500 : QuadLayer := (.node layer5_1_part_0498 layer5_1_part_0499)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0501 : QuadLayer := (.leaf certificateQuadLayers5Mask531)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0502 : QuadLayer := (.leaf certificateQuadLayers5Mask532)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0503 : QuadLayer := (.node layer5_1_part_0501 layer5_1_part_0502)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0504 : QuadLayer := (.node layer5_1_part_0500 layer5_1_part_0503)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0505 : QuadLayer := (.node layer5_1_part_0497 layer5_1_part_0504)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0506 : QuadLayer := (.node layer5_1_part_0490 layer5_1_part_0505)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0507 : QuadLayer := (.node layer5_1_part_0475 layer5_1_part_0506)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0508 : QuadLayer := (.node layer5_1_part_0444 layer5_1_part_0507)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0509 : QuadLayer := (.node layer5_1_part_0381 layer5_1_part_0508)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0510 : QuadLayer := (.node layer5_1_part_0254 layer5_1_part_0509)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0511 : QuadLayer := (.leaf certificateQuadLayers5Mask533)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0512 : QuadLayer := (.leaf certificateQuadLayers5Mask534)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0513 : QuadLayer := (.node layer5_1_part_0511 layer5_1_part_0512)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0514 : QuadLayer := (.leaf certificateQuadLayers5Mask535)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0515 : QuadLayer := (.leaf certificateQuadLayers5Mask536)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0516 : QuadLayer := (.node layer5_1_part_0514 layer5_1_part_0515)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0517 : QuadLayer := (.node layer5_1_part_0513 layer5_1_part_0516)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0518 : QuadLayer := (.leaf certificateQuadLayers5Mask537)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0519 : QuadLayer := (.leaf certificateQuadLayers5Mask538)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0520 : QuadLayer := (.node layer5_1_part_0518 layer5_1_part_0519)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0521 : QuadLayer := (.leaf certificateQuadLayers5Mask539)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0522 : QuadLayer := (.leaf certificateQuadLayers5Mask540)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0523 : QuadLayer := (.node layer5_1_part_0521 layer5_1_part_0522)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0524 : QuadLayer := (.node layer5_1_part_0520 layer5_1_part_0523)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0525 : QuadLayer := (.node layer5_1_part_0517 layer5_1_part_0524)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0526 : QuadLayer := (.leaf certificateQuadLayers5Mask541)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0527 : QuadLayer := (.leaf certificateQuadLayers5Mask542)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0528 : QuadLayer := (.node layer5_1_part_0526 layer5_1_part_0527)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0529 : QuadLayer := (.leaf certificateQuadLayers5Mask543)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0530 : QuadLayer := (.leaf certificateQuadLayers5Mask544)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0531 : QuadLayer := (.node layer5_1_part_0529 layer5_1_part_0530)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0532 : QuadLayer := (.node layer5_1_part_0528 layer5_1_part_0531)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0533 : QuadLayer := (.leaf certificateQuadLayers5Mask545)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0534 : QuadLayer := (.leaf certificateQuadLayers5Mask546)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0535 : QuadLayer := (.node layer5_1_part_0533 layer5_1_part_0534)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0536 : QuadLayer := (.leaf certificateQuadLayers5Mask547)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0537 : QuadLayer := (.leaf certificateQuadLayers5Mask548)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0538 : QuadLayer := (.node layer5_1_part_0536 layer5_1_part_0537)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0539 : QuadLayer := (.node layer5_1_part_0535 layer5_1_part_0538)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0540 : QuadLayer := (.node layer5_1_part_0532 layer5_1_part_0539)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0541 : QuadLayer := (.node layer5_1_part_0525 layer5_1_part_0540)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0542 : QuadLayer := (.leaf certificateQuadLayers5Mask549)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0543 : QuadLayer := (.leaf certificateQuadLayers5Mask550)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0544 : QuadLayer := (.node layer5_1_part_0542 layer5_1_part_0543)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0545 : QuadLayer := (.leaf certificateQuadLayers5Mask551)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0546 : QuadLayer := (.leaf certificateQuadLayers5Mask552)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0547 : QuadLayer := (.node layer5_1_part_0545 layer5_1_part_0546)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0548 : QuadLayer := (.node layer5_1_part_0544 layer5_1_part_0547)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0549 : QuadLayer := (.leaf certificateQuadLayers5Mask553)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0550 : QuadLayer := (.leaf certificateQuadLayers5Mask554)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0551 : QuadLayer := (.node layer5_1_part_0549 layer5_1_part_0550)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0552 : QuadLayer := (.leaf certificateQuadLayers5Mask555)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0553 : QuadLayer := (.leaf certificateQuadLayers5Mask556)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0554 : QuadLayer := (.node layer5_1_part_0552 layer5_1_part_0553)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0555 : QuadLayer := (.node layer5_1_part_0551 layer5_1_part_0554)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0556 : QuadLayer := (.node layer5_1_part_0548 layer5_1_part_0555)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0557 : QuadLayer := (.leaf certificateQuadLayers5Mask557)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0558 : QuadLayer := (.leaf certificateQuadLayers5Mask558)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0559 : QuadLayer := (.node layer5_1_part_0557 layer5_1_part_0558)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0560 : QuadLayer := (.leaf certificateQuadLayers5Mask559)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0561 : QuadLayer := (.leaf certificateQuadLayers5Mask560)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0562 : QuadLayer := (.node layer5_1_part_0560 layer5_1_part_0561)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0563 : QuadLayer := (.node layer5_1_part_0559 layer5_1_part_0562)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0564 : QuadLayer := (.leaf certificateQuadLayers5Mask561)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0565 : QuadLayer := (.leaf certificateQuadLayers5Mask562)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0566 : QuadLayer := (.node layer5_1_part_0564 layer5_1_part_0565)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0567 : QuadLayer := (.leaf certificateQuadLayers5Mask563)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0568 : QuadLayer := (.leaf certificateQuadLayers5Mask564)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0569 : QuadLayer := (.node layer5_1_part_0567 layer5_1_part_0568)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0570 : QuadLayer := (.node layer5_1_part_0566 layer5_1_part_0569)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0571 : QuadLayer := (.node layer5_1_part_0563 layer5_1_part_0570)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0572 : QuadLayer := (.node layer5_1_part_0556 layer5_1_part_0571)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0573 : QuadLayer := (.node layer5_1_part_0541 layer5_1_part_0572)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0575 : QuadLayer := (.node layer5_1_part_0573 layer5_1_part_0574)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0577 : QuadLayer := (.node layer5_1_part_0575 layer5_1_part_0576)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0579 : QuadLayer := (.node layer5_1_part_0577 layer5_1_part_0578)
/-- Generated certificate helper. -/
noncomputable def layer5_1_part_0580 : QuadLayer := (.node layer5_1_part_0510 layer5_1_part_0579)

/-- Generated certificate root. -/
noncomputable def L1 : QuadLayer := layer5_1_part_0580

end Sun273568.Quad.Prune5
