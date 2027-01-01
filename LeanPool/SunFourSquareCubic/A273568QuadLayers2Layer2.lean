/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers2 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite

/-- Four-prime pruning layer `L2` for the quad layers2layer2 case. -/
noncomputable def layer2_2_part_0000 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0001 : QuadLayer := (.leaf (sunMask%
    ["2z281/4z200/2z7934/2z1504/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0002 : QuadLayer := (.node layer2_2_part_0000 layer2_2_part_0001)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0003 : QuadLayer := (.leaf (sunMask% ["1z673/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0004 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0005 : QuadLayer := (.node layer2_2_part_0003 layer2_2_part_0004)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0006 : QuadLayer := (.node layer2_2_part_0002 layer2_2_part_0005)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0007 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0008 : QuadLayer := (.leaf (sunMask% ["1z6013/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0009 : QuadLayer := (.node layer2_2_part_0007 layer2_2_part_0008)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0010 : QuadLayer := (.leaf (sunMask% ["2z2901/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0011 : QuadLayer := (.leaf (sunMask% ["4z3632/2z459/4z2441/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0012 : QuadLayer := (.node layer2_2_part_0010 layer2_2_part_0011)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0013 : QuadLayer := (.node layer2_2_part_0009 layer2_2_part_0012)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0014 : QuadLayer := (.node layer2_2_part_0006 layer2_2_part_0013)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0015 : QuadLayer := (.leaf (sunMask%
    ["1z912/1z4098/4z2527/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0016 : QuadLayer := (.leaf (sunMask% ["1z6626/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0017 : QuadLayer := (.node layer2_2_part_0015 layer2_2_part_0016)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0018 : QuadLayer := (.leaf (sunMask%
    ["1z6981/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0019 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0020 : QuadLayer := (.node layer2_2_part_0018 layer2_2_part_0019)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0021 : QuadLayer := (.node layer2_2_part_0017 layer2_2_part_0020)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0022 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0023 : QuadLayer := (.leaf (sunMask% ["2z1506/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0024 : QuadLayer := (.node layer2_2_part_0022 layer2_2_part_0023)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0025 : QuadLayer := (.leaf (sunMask% ["2z68/2z201/4z8767/2z661/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0026 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0027 : QuadLayer := (.node layer2_2_part_0025 layer2_2_part_0026)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0028 : QuadLayer := (.node layer2_2_part_0024 layer2_2_part_0027)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0029 : QuadLayer := (.node layer2_2_part_0021 layer2_2_part_0028)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0030 : QuadLayer := (.node layer2_2_part_0014 layer2_2_part_0029)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0031 : QuadLayer := (.leaf (sunMask% ["1z6626/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0032 : QuadLayer := (.leaf (sunMask% ["1z6626/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0033 : QuadLayer := (.node layer2_2_part_0031 layer2_2_part_0032)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0034 : QuadLayer := (.leaf (sunMask%
    ["2z2901/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0035 : QuadLayer := (.leaf (sunMask% ["2z2901/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0036 : QuadLayer := (.node layer2_2_part_0034 layer2_2_part_0035)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0037 : QuadLayer := (.node layer2_2_part_0033 layer2_2_part_0036)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0038 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0039 : QuadLayer := (.leaf (sunMask%
    ["1z4277/1z4277/8z1735/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0040 : QuadLayer := (.node layer2_2_part_0038 layer2_2_part_0039)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0041 : QuadLayer := (.leaf (sunMask% ["1z3104/1z5244/2z1736/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0042 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0043 : QuadLayer := (.node layer2_2_part_0041 layer2_2_part_0042)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0044 : QuadLayer := (.node layer2_2_part_0040 layer2_2_part_0043)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0045 : QuadLayer := (.node layer2_2_part_0037 layer2_2_part_0044)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0046 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0047 : QuadLayer := (.leaf (sunMask% ["8z5896/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0048 : QuadLayer := (.node layer2_2_part_0046 layer2_2_part_0047)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0049 : QuadLayer := (.leaf (sunMask%
    ["8z742/4z1330/8z43/8z4509/8z2688/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0050 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0051 : QuadLayer := (.node layer2_2_part_0049 layer2_2_part_0050)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0052 : QuadLayer := (.node layer2_2_part_0048 layer2_2_part_0051)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0053 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0054 : QuadLayer := (.leaf (sunMask%
    ["4z622/4z1660/1z43/8z3242/8z4772/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0055 : QuadLayer := (.node layer2_2_part_0053 layer2_2_part_0054)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0056 : QuadLayer := (.leaf (sunMask%
    ["4z7767/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0057 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0058 : QuadLayer := (.node layer2_2_part_0056 layer2_2_part_0057)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0059 : QuadLayer := (.node layer2_2_part_0055 layer2_2_part_0058)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0060 : QuadLayer := (.node layer2_2_part_0052 layer2_2_part_0059)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0061 : QuadLayer := (.node layer2_2_part_0045 layer2_2_part_0060)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0062 : QuadLayer := (.node layer2_2_part_0030 layer2_2_part_0061)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0063 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0064 : QuadLayer := (.leaf (sunMask% ["1z2261/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0065 : QuadLayer := (.node layer2_2_part_0063 layer2_2_part_0064)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0066 : QuadLayer := (.leaf (sunMask%
    ["8z221/1z4756/4z29/2z1310/2z3805/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0067 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0068 : QuadLayer := (.node layer2_2_part_0066 layer2_2_part_0067)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0069 : QuadLayer := (.node layer2_2_part_0065 layer2_2_part_0068)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0070 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0071 : QuadLayer := (.leaf (sunMask%
    ["4z45/1z2408/2z2621/2z11/2z3747/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0072 : QuadLayer := (.node layer2_2_part_0070 layer2_2_part_0071)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0073 : QuadLayer := (.leaf (sunMask% ["2z3444/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0074 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0075 : QuadLayer := (.node layer2_2_part_0073 layer2_2_part_0074)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0076 : QuadLayer := (.node layer2_2_part_0072 layer2_2_part_0075)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0077 : QuadLayer := (.node layer2_2_part_0069 layer2_2_part_0076)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0078 : QuadLayer := (.leaf (sunMask% ["8z9322/4z60/800000004z13/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0079 : QuadLayer := (.leaf (sunMask%
    ["8z2158/2z7704/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0080 : QuadLayer := (.node layer2_2_part_0078 layer2_2_part_0079)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0081 : QuadLayer := (.leaf (sunMask% ["2z7434/8z2326/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0082 : QuadLayer := (.leaf (sunMask%
    ["2z9245/2z11/4z68/4z289/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0083 : QuadLayer := (.node layer2_2_part_0081 layer2_2_part_0082)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0084 : QuadLayer := (.node layer2_2_part_0080 layer2_2_part_0083)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0085 : QuadLayer := (.leaf (sunMask% ["8z8067/1z275/100008z21/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0086 : QuadLayer := (.leaf (sunMask% ["8z5173/1z3540/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0087 : QuadLayer := (.node layer2_2_part_0085 layer2_2_part_0086)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0088 : QuadLayer := (.leaf (sunMask% ["2z2897/1z5750/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0089 : QuadLayer := (.leaf (sunMask% ["2z8071/12z274/1z95/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0090 : QuadLayer := (.node layer2_2_part_0088 layer2_2_part_0089)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0091 : QuadLayer := (.node layer2_2_part_0087 layer2_2_part_0090)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0092 : QuadLayer := (.node layer2_2_part_0084 layer2_2_part_0091)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0093 : QuadLayer := (.node layer2_2_part_0077 layer2_2_part_0092)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0094 : QuadLayer := (.leaf (sunMask%
    ["4z3364/4z4049/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0095 : QuadLayer := (.leaf (sunMask% ["8z4213/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0096 : QuadLayer := (.node layer2_2_part_0094 layer2_2_part_0095)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0097 : QuadLayer := (.leaf (sunMask% ["2z6652/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0098 : QuadLayer := (.leaf (sunMask% ["8z385/8z5962/4z366/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0099 : QuadLayer := (.node layer2_2_part_0097 layer2_2_part_0098)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0100 : QuadLayer := (.node layer2_2_part_0096 layer2_2_part_0099)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0101 : QuadLayer := (.leaf (sunMask%
    ["8z2777/4z1541/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0102 : QuadLayer := (.leaf (sunMask% ["8z10146/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0103 : QuadLayer := (.node layer2_2_part_0101 layer2_2_part_0102)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0104 : QuadLayer := (.leaf (sunMask%
    ["4z4940/1z800/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0105 : QuadLayer := (.leaf (sunMask% ["4z9244/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0106 : QuadLayer := (.node layer2_2_part_0104 layer2_2_part_0105)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0107 : QuadLayer := (.node layer2_2_part_0103 layer2_2_part_0106)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0108 : QuadLayer := (.node layer2_2_part_0100 layer2_2_part_0107)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0109 : QuadLayer := (.leaf (sunMask%
    ["4z1710/2z5338/1z206/1z378/4z792/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0110 : QuadLayer := (.leaf (sunMask% ["8z557/2z4638/2z4949/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0111 : QuadLayer := (.node layer2_2_part_0109 layer2_2_part_0110)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0112 : QuadLayer := (.leaf (sunMask%
    ["2z7313/1z741/1z208/8z827/8z495/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0113 : QuadLayer := (.leaf (sunMask%
    ["4z815/4z4815/1z3612/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0114 : QuadLayer := (.node layer2_2_part_0112 layer2_2_part_0113)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0115 : QuadLayer := (.node layer2_2_part_0111 layer2_2_part_0114)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0116 : QuadLayer := (.leaf (sunMask% ["1z2437/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0117 : QuadLayer := (.leaf (sunMask%
    ["8z96/2z2056/4z90/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0118 : QuadLayer := (.node layer2_2_part_0116 layer2_2_part_0117)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0119 : QuadLayer := (.leaf (sunMask% ["2z2731/4z2685/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0120 : QuadLayer := (.leaf (sunMask%
    ["4z5726/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0121 : QuadLayer := (.node layer2_2_part_0119 layer2_2_part_0120)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0122 : QuadLayer := (.node layer2_2_part_0118 layer2_2_part_0121)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0123 : QuadLayer := (.node layer2_2_part_0115 layer2_2_part_0122)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0124 : QuadLayer := (.node layer2_2_part_0108 layer2_2_part_0123)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0125 : QuadLayer := (.node layer2_2_part_0093 layer2_2_part_0124)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0126 : QuadLayer := (.node layer2_2_part_0062 layer2_2_part_0125)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0127 : QuadLayer := (.leaf (sunMask% ["4z2617/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0128 : QuadLayer := (.leaf (sunMask%
    ["2z1815/8z1227/4z1594/2z4949/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0129 : QuadLayer := (.node layer2_2_part_0127 layer2_2_part_0128)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0130 : QuadLayer := (.leaf (sunMask%
    ["2z3116/2z850/az98/1z135/2z3743/2z175/1z1465/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0131 : QuadLayer := (.leaf (sunMask% ["2z5595/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0132 : QuadLayer := (.node layer2_2_part_0130 layer2_2_part_0131)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0133 : QuadLayer := (.node layer2_2_part_0129 layer2_2_part_0132)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0134 : QuadLayer := (.leaf (sunMask%
    ["4z4373/1z78/2z121/1z10/8z1713/8z1205/8z35/8z886/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0135 : QuadLayer := (.leaf (sunMask% ["1z3858/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0136 : QuadLayer := (.node layer2_2_part_0134 layer2_2_part_0135)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0137 : QuadLayer := (.leaf (sunMask% ["1z7363/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0138 : QuadLayer := (.leaf (sunMask%
    ["4z4815/1z762/1z876/1z1972/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0139 : QuadLayer := (.node layer2_2_part_0137 layer2_2_part_0138)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0140 : QuadLayer := (.node layer2_2_part_0136 layer2_2_part_0139)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0141 : QuadLayer := (.node layer2_2_part_0133 layer2_2_part_0140)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0142 : QuadLayer := (.leaf (sunMask% ["4z351/2z4425/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0143 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0144 : QuadLayer := (.node layer2_2_part_0142 layer2_2_part_0143)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0145 : QuadLayer := (.leaf (sunMask%
    ["4z1253/4z91/8z4552/28z2171/2z501/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0146 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0147 : QuadLayer := (.node layer2_2_part_0145 layer2_2_part_0146)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0148 : QuadLayer := (.node layer2_2_part_0144 layer2_2_part_0147)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0149 : QuadLayer := (.leaf (sunMask% ["8z2010/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0150 : QuadLayer := (.leaf (sunMask%
    ["8z301/4z1789/8z5278/8z2010/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0151 : QuadLayer := (.node layer2_2_part_0149 layer2_2_part_0150)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0152 : QuadLayer := (.leaf (sunMask%
    ["8z1951/2z360/1z4394/8z2673/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0153 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0154 : QuadLayer := (.node layer2_2_part_0152 layer2_2_part_0153)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0155 : QuadLayer := (.node layer2_2_part_0151 layer2_2_part_0154)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0156 : QuadLayer := (.node layer2_2_part_0148 layer2_2_part_0155)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0157 : QuadLayer := (.node layer2_2_part_0141 layer2_2_part_0156)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0158 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0159 : QuadLayer := (.leaf (sunMask% ["4z9079/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0160 : QuadLayer := (.node layer2_2_part_0158 layer2_2_part_0159)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0161 : QuadLayer := (.leaf (sunMask%
    ["8z1310/8z15/1z121/8z1990/8z544/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0162 : QuadLayer := (.leaf (sunMask%
    ["1z4165/1z2790/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0163 : QuadLayer := (.node layer2_2_part_0161 layer2_2_part_0162)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0164 : QuadLayer := (.node layer2_2_part_0160 layer2_2_part_0163)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0165 : QuadLayer := (.leaf (sunMask% ["8z335/1z1674/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0166 : QuadLayer := (.leaf (sunMask%
    ["8z2010/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0167 : QuadLayer := (.node layer2_2_part_0165 layer2_2_part_0166)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0168 : QuadLayer := (.leaf (sunMask% ["1z4394/8z2673/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0169 : QuadLayer := (.leaf (sunMask% ["8z221/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0170 : QuadLayer := (.node layer2_2_part_0168 layer2_2_part_0169)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0171 : QuadLayer := (.node layer2_2_part_0167 layer2_2_part_0170)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0172 : QuadLayer := (.node layer2_2_part_0164 layer2_2_part_0171)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0173 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0174 : QuadLayer := (.leaf (sunMask%
    ["8z1503/8z344/8z2294/2z337/1z728/4z4170/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0175 : QuadLayer := (.node layer2_2_part_0173 layer2_2_part_0174)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0176 : QuadLayer := (.leaf (sunMask%
    ["8z3936/4z2531/1z238/8z13/8z2659/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0177 : QuadLayer := (.leaf (sunMask% ["2z4144/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0178 : QuadLayer := (.node layer2_2_part_0176 layer2_2_part_0177)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0179 : QuadLayer := (.node layer2_2_part_0175 layer2_2_part_0178)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0180 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0181 : QuadLayer := (.leaf (sunMask% ["2z7607/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0182 : QuadLayer := (.node layer2_2_part_0180 layer2_2_part_0181)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0183 : QuadLayer := (.leaf (sunMask% ["4z2770/8z2673/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0184 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0185 : QuadLayer := (.node layer2_2_part_0183 layer2_2_part_0184)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0186 : QuadLayer := (.node layer2_2_part_0182 layer2_2_part_0185)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0187 : QuadLayer := (.node layer2_2_part_0179 layer2_2_part_0186)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0188 : QuadLayer := (.node layer2_2_part_0172 layer2_2_part_0187)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0189 : QuadLayer := (.node layer2_2_part_0157 layer2_2_part_0188)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0190 : QuadLayer := (.leaf (sunMask%
    ["1z607/8z143/8z11/2z1164/4z547/8z1911/5z3560/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0191 : QuadLayer := (.leaf (sunMask%
    ["2z555/108z1320/4z2478/1000002z879/2z1450/8z84/4z1119/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0192 : QuadLayer := (.node layer2_2_part_0190 layer2_2_part_0191)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0193 : QuadLayer := (.leaf (sunMask%
    ["1z508/4z3820/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0194 : QuadLayer := (.leaf (sunMask%
    ["8z619/20400000006z18/4z1778/2z621/8z235/4z275/4z2483/4z344/4z2891/2z1108/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0195 : QuadLayer := (.node layer2_2_part_0193 layer2_2_part_0194)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0196 : QuadLayer := (.node layer2_2_part_0192 layer2_2_part_0195)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0197 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0198 : QuadLayer := (.leaf (sunMask%
    ["8z465/8z4043/8z3326/8z2419/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0199 : QuadLayer := (.node layer2_2_part_0197 layer2_2_part_0198)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0200 : QuadLayer := (.leaf (sunMask% ["8z10256/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0201 : QuadLayer := (.leaf (sunMask% ["8z4777/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0202 : QuadLayer := (.node layer2_2_part_0200 layer2_2_part_0201)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0203 : QuadLayer := (.node layer2_2_part_0199 layer2_2_part_0202)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0204 : QuadLayer := (.node layer2_2_part_0196 layer2_2_part_0203)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0205 : QuadLayer := (.leaf (sunMask% ["8z6614/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0206 : QuadLayer := (.leaf (sunMask% ["4z1696/2z2944/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0207 : QuadLayer := (.node layer2_2_part_0205 layer2_2_part_0206)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0208 : QuadLayer := (.leaf (sunMask%
    ["8z8061/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0209 : QuadLayer := (.leaf (sunMask%
    ["81z27/2z21/1z289/4z4671/8z3916/2z714/1z145/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0210 : QuadLayer := (.node layer2_2_part_0208 layer2_2_part_0209)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0211 : QuadLayer := (.node layer2_2_part_0207 layer2_2_part_0210)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0212 : QuadLayer := (.leaf (sunMask% ["4z4058/2z1175/2z57/4z727/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0213 : QuadLayer := (.leaf (sunMask%
    ["8z4155/2z79/4z3043/8z2976/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0214 : QuadLayer := (.node layer2_2_part_0212 layer2_2_part_0213)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0215 : QuadLayer := (.leaf (sunMask% ["8z654/2z176/4z9424/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0216 : QuadLayer := (.leaf (sunMask% ["1z7786/4z1030/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0217 : QuadLayer := (.node layer2_2_part_0215 layer2_2_part_0216)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0218 : QuadLayer := (.node layer2_2_part_0214 layer2_2_part_0217)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0219 : QuadLayer := (.node layer2_2_part_0211 layer2_2_part_0218)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0220 : QuadLayer := (.node layer2_2_part_0204 layer2_2_part_0219)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0221 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0222 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0223 : QuadLayer := (.node layer2_2_part_0221 layer2_2_part_0222)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0224 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0225 : QuadLayer := (.leaf (sunMask% ["1z4978/4z3314/4z1030/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0226 : QuadLayer := (.node layer2_2_part_0224 layer2_2_part_0225)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0227 : QuadLayer := (.node layer2_2_part_0223 layer2_2_part_0226)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0228 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0229 : QuadLayer := (.leaf (sunMask% ["2z6100/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0230 : QuadLayer := (.node layer2_2_part_0228 layer2_2_part_0229)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0231 : QuadLayer := (.leaf (sunMask% ["8z4050/8z1554/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0232 : QuadLayer := (.leaf (sunMask%
    ["1z145/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0233 : QuadLayer := (.node layer2_2_part_0231 layer2_2_part_0232)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0234 : QuadLayer := (.node layer2_2_part_0230 layer2_2_part_0233)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0235 : QuadLayer := (.node layer2_2_part_0227 layer2_2_part_0234)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0236 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0237 : QuadLayer := (.leaf (sunMask%
    ["8z323/4z1062/4z3423/2z736/1z143/2z35/1z856/1z211/1z49/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0238 : QuadLayer := (.node layer2_2_part_0236 layer2_2_part_0237)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0239 : QuadLayer := (.leaf
    0x200080000000000000010800000000000000000000000000000002000000000000000)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0240 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0241 : QuadLayer := (.node layer2_2_part_0239 layer2_2_part_0240)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0242 : QuadLayer := (.node layer2_2_part_0238 layer2_2_part_0241)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0243 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0244 : QuadLayer := (.leaf
    0x411000200000000000000000000000000000000000000020000)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0245 : QuadLayer := (.node layer2_2_part_0243 layer2_2_part_0244)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0246 : QuadLayer := (.leaf (sunMask%
    ["2z2781/2z557/4z807/4z2308/2z103/8z26/1z522/4z135/1z49/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0247 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0248 : QuadLayer := (.node layer2_2_part_0246 layer2_2_part_0247)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0249 : QuadLayer := (.node layer2_2_part_0245 layer2_2_part_0248)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0250 : QuadLayer := (.node layer2_2_part_0242 layer2_2_part_0249)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0251 : QuadLayer := (.node layer2_2_part_0235 layer2_2_part_0250)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0252 : QuadLayer := (.node layer2_2_part_0220 layer2_2_part_0251)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0253 : QuadLayer := (.node layer2_2_part_0189 layer2_2_part_0252)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0254 : QuadLayer := (.node layer2_2_part_0126 layer2_2_part_0253)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0255 : QuadLayer := (.leaf (sunMask%
    ["2z7929/4z597/4z843/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0256 : QuadLayer := (.leaf (sunMask% ["8z156/1z5889/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0257 : QuadLayer := (.node layer2_2_part_0255 layer2_2_part_0256)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0258 : QuadLayer := (.leaf (sunMask%
    ["1z1426/8z735/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0259 : QuadLayer := (.leaf (sunMask% ["8z2759/8z1414/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0260 : QuadLayer := (.node layer2_2_part_0258 layer2_2_part_0259)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0261 : QuadLayer := (.node layer2_2_part_0257 layer2_2_part_0260)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0262 : QuadLayer := (.leaf (sunMask%
    ["1z8899/1z104/2z1283/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0263 : QuadLayer := (.leaf (sunMask% ["2z2169/1z1118/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0264 : QuadLayer := (.node layer2_2_part_0262 layer2_2_part_0263)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0265 : QuadLayer := (.leaf (sunMask%
    ["1z370/4z7760/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0266 : QuadLayer := (.leaf (sunMask% ["8z5312/8z1414/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0267 : QuadLayer := (.node layer2_2_part_0265 layer2_2_part_0266)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0268 : QuadLayer := (.node layer2_2_part_0264 layer2_2_part_0267)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0269 : QuadLayer := (.node layer2_2_part_0261 layer2_2_part_0268)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0270 : QuadLayer := (.leaf (sunMask% ["8z7618/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0271 : QuadLayer := (.leaf (sunMask% ["8z2757/2z3288/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0272 : QuadLayer := (.node layer2_2_part_0270 layer2_2_part_0271)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0273 : QuadLayer := (.leaf (sunMask%
    ["4z7877/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0274 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0275 : QuadLayer := (.node layer2_2_part_0273 layer2_2_part_0274)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0276 : QuadLayer := (.node layer2_2_part_0272 layer2_2_part_0275)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0277 : QuadLayer := (.leaf (sunMask% ["8z5820/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0278 : QuadLayer := (.leaf (sunMask%
    ["2z6256/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0279 : QuadLayer := (.node layer2_2_part_0277 layer2_2_part_0278)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0280 : QuadLayer := (.leaf (sunMask% ["1z5968/1z2162/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0281 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0282 : QuadLayer := (.node layer2_2_part_0280 layer2_2_part_0281)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0283 : QuadLayer := (.node layer2_2_part_0279 layer2_2_part_0282)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0284 : QuadLayer := (.node layer2_2_part_0276 layer2_2_part_0283)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0285 : QuadLayer := (.node layer2_2_part_0269 layer2_2_part_0284)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0286 : QuadLayer := (.leaf (sunMask% ["8z2421/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0287 : QuadLayer := (.leaf (sunMask% ["1z5277/8z4101/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0288 : QuadLayer := (.node layer2_2_part_0286 layer2_2_part_0287)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0289 : QuadLayer := (.leaf (sunMask% ["2z1946/1z1509/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0290 : QuadLayer := (.leaf (sunMask% ["12z30/102z3456/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0291 : QuadLayer := (.node layer2_2_part_0289 layer2_2_part_0290)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0292 : QuadLayer := (.node layer2_2_part_0288 layer2_2_part_0291)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0293 : QuadLayer := (.leaf (sunMask% ["1z8117/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0294 : QuadLayer := (.leaf (sunMask% ["2z2207/2z802/8z4101/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0295 : QuadLayer := (.node layer2_2_part_0293 layer2_2_part_0294)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0296 : QuadLayer := (.leaf (sunMask% ["1z3774/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0297 : QuadLayer := (.leaf (sunMask% ["4z2114/1z68/1z3650/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0298 : QuadLayer := (.node layer2_2_part_0296 layer2_2_part_0297)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0299 : QuadLayer := (.node layer2_2_part_0295 layer2_2_part_0298)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0300 : QuadLayer := (.node layer2_2_part_0292 layer2_2_part_0299)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0301 : QuadLayer := (.leaf (sunMask% ["2z915/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0302 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0303 : QuadLayer := (.node layer2_2_part_0301 layer2_2_part_0302)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0304 : QuadLayer := (.leaf (sunMask% ["1z1509/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0305 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0306 : QuadLayer := (.node layer2_2_part_0304 layer2_2_part_0305)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0307 : QuadLayer := (.node layer2_2_part_0303 layer2_2_part_0306)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0308 : QuadLayer := (.leaf (sunMask% ["1z4184/2z915/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0309 : QuadLayer := (.leaf (sunMask%
    ["10000400802z5090/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0310 : QuadLayer := (.node layer2_2_part_0308 layer2_2_part_0309)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0311 : QuadLayer := (.leaf (sunMask% ["8z6692/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0312 : QuadLayer := (.leaf (sunMask%
    ["8z4209/4z5834/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0313 : QuadLayer := (.node layer2_2_part_0311 layer2_2_part_0312)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0314 : QuadLayer := (.node layer2_2_part_0310 layer2_2_part_0313)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0315 : QuadLayer := (.node layer2_2_part_0307 layer2_2_part_0314)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0316 : QuadLayer := (.node layer2_2_part_0300 layer2_2_part_0315)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0317 : QuadLayer := (.node layer2_2_part_0285 layer2_2_part_0316)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0318 : QuadLayer := (.leaf (sunMask%
    ["1z4303/4z195/1z5100/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0319 : QuadLayer := (.leaf (sunMask%
    ["4z617/1z431/1z2343/8z149/4z156/2z1416/1000002z10/1z170/800000002z21/4z3025/cz1856/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0320 : QuadLayer := (.node layer2_2_part_0318 layer2_2_part_0319)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0321 : QuadLayer := (.leaf (sunMask% ["1z3945/8z5654/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0322 : QuadLayer := (.leaf (sunMask% ["8z10044/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0323 : QuadLayer := (.node layer2_2_part_0321 layer2_2_part_0322)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0324 : QuadLayer := (.node layer2_2_part_0320 layer2_2_part_0323)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0325 : QuadLayer := (.leaf (sunMask% ["1z4494/8z3822/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0326 : QuadLayer := (.leaf (sunMask% ["1z9379/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0327 : QuadLayer := (.node layer2_2_part_0325 layer2_2_part_0326)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0328 : QuadLayer := (.leaf (sunMask%
    ["1z3037/1z1822/2z3456/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0329 : QuadLayer := (.leaf (sunMask%
    ["2z1059/8z714/1z4666/1z24/4z70/1z96/420001z1026/2z141/4z303/8z178/48z1799/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0330 : QuadLayer := (.node layer2_2_part_0328 layer2_2_part_0329)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0331 : QuadLayer := (.node layer2_2_part_0327 layer2_2_part_0330)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0332 : QuadLayer := (.node layer2_2_part_0324 layer2_2_part_0331)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0333 : QuadLayer := (.leaf (sunMask%
    ["4z97/1z157/4z19/40000000004z57/8z410/8z4112/2z28/1z185/2z2918/1z97/8z136/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0334 : QuadLayer := (.leaf (sunMask% ["8z4483/2z3844/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0335 : QuadLayer := (.node layer2_2_part_0333 layer2_2_part_0334)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0336 : QuadLayer := (.leaf (sunMask% ["c0000000810004z7476/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0337 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0338 : QuadLayer := (.node layer2_2_part_0336 layer2_2_part_0337)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0339 : QuadLayer := (.node layer2_2_part_0335 layer2_2_part_0338)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0340 : QuadLayer := (.leaf (sunMask% ["4z3170/4z4779/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0341 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0342 : QuadLayer := (.node layer2_2_part_0340 layer2_2_part_0341)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0343 : QuadLayer := (.leaf (sunMask% ["8z4721/4z4089/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0344 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0345 : QuadLayer := (.node layer2_2_part_0343 layer2_2_part_0344)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0346 : QuadLayer := (.node layer2_2_part_0342 layer2_2_part_0345)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0347 : QuadLayer := (.node layer2_2_part_0339 layer2_2_part_0346)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0348 : QuadLayer := (.node layer2_2_part_0332 layer2_2_part_0347)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0349 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0350 : QuadLayer := (.leaf (sunMask%
    ["12z44/4z367/1z5795/1z1531/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0351 : QuadLayer := (.node layer2_2_part_0349 layer2_2_part_0350)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0352 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0353 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0354 : QuadLayer := (.node layer2_2_part_0352 layer2_2_part_0353)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0355 : QuadLayer := (.node layer2_2_part_0351 layer2_2_part_0354)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0356 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0357 : QuadLayer := (.leaf (sunMask%
    ["4z651/4z707/12z1192/2z1842/8z620/4z3518/4z1247/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0358 : QuadLayer := (.node layer2_2_part_0356 layer2_2_part_0357)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0359 : QuadLayer := (.leaf (sunMask% ["4z58/1z4559/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0360 : QuadLayer := (.leaf (sunMask% ["2z473/2z4738/8z3684/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0361 : QuadLayer := (.node layer2_2_part_0359 layer2_2_part_0360)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0362 : QuadLayer := (.node layer2_2_part_0358 layer2_2_part_0361)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0363 : QuadLayer := (.node layer2_2_part_0355 layer2_2_part_0362)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0364 : QuadLayer := (.leaf (sunMask% ["4z482/4z4416/2z4054/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0365 : QuadLayer := (.leaf (sunMask%
    ["2z3525/4z1957/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0366 : QuadLayer := (.node layer2_2_part_0364 layer2_2_part_0365)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0367 : QuadLayer := (.leaf (sunMask% ["1z495/8z2363/2z2319/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0368 : QuadLayer := (.leaf (sunMask%
    ["4z2988/8z391/2z62/az3552/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0369 : QuadLayer := (.node layer2_2_part_0367 layer2_2_part_0368)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0370 : QuadLayer := (.node layer2_2_part_0366 layer2_2_part_0369)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0371 : QuadLayer := (.leaf (sunMask%
    ["2z13/8z676/1z1127/4z481/12z344/2z200/8z1650/2z1606/2z168/2002002z4048/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0372 : QuadLayer := (.leaf (sunMask%
    ["4z6882/8z2901/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0373 : QuadLayer := (.node layer2_2_part_0371 layer2_2_part_0372)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0374 : QuadLayer := (.leaf (sunMask%
    ["2z1300/4z858/1z687/8z6808/2z672/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0375 : QuadLayer := (.leaf (sunMask% ["2z27/4z4431/8z5869/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0376 : QuadLayer := (.node layer2_2_part_0374 layer2_2_part_0375)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0377 : QuadLayer := (.node layer2_2_part_0373 layer2_2_part_0376)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0378 : QuadLayer := (.node layer2_2_part_0370 layer2_2_part_0377)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0379 : QuadLayer := (.node layer2_2_part_0363 layer2_2_part_0378)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0380 : QuadLayer := (.node layer2_2_part_0348 layer2_2_part_0379)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0381 : QuadLayer := (.node layer2_2_part_0317 layer2_2_part_0380)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0382 : QuadLayer := (.leaf (sunMask% ["4z1819/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0383 : QuadLayer := (.leaf (sunMask% ["8z17/1z4072/1z4496/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0384 : QuadLayer := (.node layer2_2_part_0382 layer2_2_part_0383)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0385 : QuadLayer := (.leaf (sunMask%
    ["2z5546/8z1092/4z591/1z1227/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0386 : QuadLayer := (.leaf (sunMask%
    ["8z4968/8z17/1z187/8z1897/1z1227/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0387 : QuadLayer := (.node layer2_2_part_0385 layer2_2_part_0386)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0388 : QuadLayer := (.node layer2_2_part_0384 layer2_2_part_0387)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0389 : QuadLayer := (.leaf (sunMask%
    ["8z1549/1z961/1z6960/2z616/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0390 : QuadLayer := (.leaf (sunMask%
    ["1z2347/4z198/2z70/8z482/8z40/4z2640/1z3103/2z616/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0391 : QuadLayer := (.node layer2_2_part_0389 layer2_2_part_0390)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0392 : QuadLayer := (.leaf (sunMask%
    ["2z252/1z6221/8z1684/1z1227/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0393 : QuadLayer := (.leaf (sunMask%
    ["4z566/2z695/2z264/4z3137/8z1679/2z11/4z790/1z1227/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0394 : QuadLayer := (.node layer2_2_part_0392 layer2_2_part_0393)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0395 : QuadLayer := (.node layer2_2_part_0391 layer2_2_part_0394)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0396 : QuadLayer := (.node layer2_2_part_0388 layer2_2_part_0395)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0397 : QuadLayer := (.leaf (sunMask% ["1z1630/8z206/8z6701/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0398 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0399 : QuadLayer := (.node layer2_2_part_0397 layer2_2_part_0398)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0400 : QuadLayer := (.leaf (sunMask%
    ["2z1528/1z5588/1z2269/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0401 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0402 : QuadLayer := (.node layer2_2_part_0400 layer2_2_part_0401)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0403 : QuadLayer := (.node layer2_2_part_0399 layer2_2_part_0402)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0404 : QuadLayer := (.leaf (sunMask%
    ["8z1953/1z5757/4z1202/2z616/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0405 : QuadLayer := (.leaf (sunMask%
    ["4z4829/4z213/20000000001z3969/2z616/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0406 : QuadLayer := (.node layer2_2_part_0404 layer2_2_part_0405)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0407 : QuadLayer := (.leaf (sunMask% ["4z1819/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0408 : QuadLayer := (.leaf (sunMask% ["4001z3623/4z6232/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0409 : QuadLayer := (.node layer2_2_part_0407 layer2_2_part_0408)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0410 : QuadLayer := (.node layer2_2_part_0406 layer2_2_part_0409)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0411 : QuadLayer := (.node layer2_2_part_0403 layer2_2_part_0410)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0412 : QuadLayer := (.node layer2_2_part_0396 layer2_2_part_0411)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0413 : QuadLayer := (.leaf (sunMask%
    ["2z274/1z2680/8z295/1z301/8z299/1z4632/1z999/8z377/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0414 : QuadLayer := (.leaf (sunMask%
    ["2z18/4z1034/1z4496/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0415 : QuadLayer := (.node layer2_2_part_0413 layer2_2_part_0414)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0416 : QuadLayer := (.leaf (sunMask% ["8z7381/2z1367/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0417 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0418 : QuadLayer := (.node layer2_2_part_0416 layer2_2_part_0417)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0419 : QuadLayer := (.node layer2_2_part_0415 layer2_2_part_0418)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0420 : QuadLayer := (.leaf (sunMask% ["1z8344/2z1323/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0421 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0422 : QuadLayer := (.node layer2_2_part_0420 layer2_2_part_0421)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0423 : QuadLayer := (.leaf (sunMask%
    ["4z135/8z388/2z182/1z5509/2z150/1z861/2z1242/1z92/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0424 : QuadLayer := (.leaf (sunMask%
    ["4z2265/8002z3963/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0425 : QuadLayer := (.node layer2_2_part_0423 layer2_2_part_0424)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0426 : QuadLayer := (.node layer2_2_part_0422 layer2_2_part_0425)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0427 : QuadLayer := (.node layer2_2_part_0419 layer2_2_part_0426)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0428 : QuadLayer := (.leaf (sunMask% ["8z581/8z2962/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0429 : QuadLayer := (.leaf (sunMask% ["1z4833/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0430 : QuadLayer := (.node layer2_2_part_0428 layer2_2_part_0429)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0431 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0432 : QuadLayer := (.leaf (sunMask% ["4z1668/4z1849/4z1278/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0433 : QuadLayer := (.node layer2_2_part_0431 layer2_2_part_0432)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0434 : QuadLayer := (.node layer2_2_part_0430 layer2_2_part_0433)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0435 : QuadLayer := (.leaf (sunMask%
    ["2z493/8z1575/1z579/4z7524/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0436 : QuadLayer := (.leaf (sunMask% [
    "4z689/4z1103/4z137/4z511/1z759/4z1023/8z410/4z228/8z251/2040081z15/4z711/2z3314/80000",
    "0004z1371/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0437 : QuadLayer := (.node layer2_2_part_0435 layer2_2_part_0436)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0438 : QuadLayer := (.leaf (sunMask%
    ["8z1575/1z7117/8z344/4z641/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0439 : QuadLayer := (.leaf (sunMask%
      ["40900000008z16/20002z558/2z2169/8z335/20000000004z5000/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0440 : QuadLayer := (.node layer2_2_part_0438 layer2_2_part_0439)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0441 : QuadLayer := (.node layer2_2_part_0437 layer2_2_part_0440)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0442 : QuadLayer := (.node layer2_2_part_0434 layer2_2_part_0441)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0443 : QuadLayer := (.node layer2_2_part_0427 layer2_2_part_0442)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0444 : QuadLayer := (.node layer2_2_part_0412 layer2_2_part_0443)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0445 : QuadLayer := (.leaf (sunMask% ["8z2321/2z7358/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0446 : QuadLayer := (.leaf (sunMask% ["4z8000/1z753/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0447 : QuadLayer := (.node layer2_2_part_0445 layer2_2_part_0446)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0448 : QuadLayer := (.leaf (sunMask% ["488z10/2000008z9662/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0449 : QuadLayer := (.leaf (sunMask% ["8z4600/8z65/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0450 : QuadLayer := (.node layer2_2_part_0448 layer2_2_part_0449)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0451 : QuadLayer := (.node layer2_2_part_0447 layer2_2_part_0450)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0452 : QuadLayer := (.leaf (sunMask% ["2z7358/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0453 : QuadLayer := (.leaf (sunMask% ["2z4291/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0454 : QuadLayer := (.node layer2_2_part_0452 layer2_2_part_0453)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0455 : QuadLayer := (.leaf (sunMask% ["4z680/4z136/1z501/1z5416/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0456 : QuadLayer := (.leaf (sunMask%
      ["20002z4183/8z563/2z2081/1z1784/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0457 : QuadLayer := (.node layer2_2_part_0455 layer2_2_part_0456)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0458 : QuadLayer := (.node layer2_2_part_0454 layer2_2_part_0457)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0459 : QuadLayer := (.node layer2_2_part_0451 layer2_2_part_0458)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0460 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0461 : QuadLayer := (.leaf (sunMask%
      ["2z1631/1z753/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0462 : QuadLayer := (.node layer2_2_part_0460 layer2_2_part_0461)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0463 : QuadLayer := (.leaf (sunMask% ["1z6028/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0464 : QuadLayer := (.leaf (sunMask%
      ["2z4036/4z2192/4z1195/1z1784/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0465 : QuadLayer := (.node layer2_2_part_0463 layer2_2_part_0464)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0466 : QuadLayer := (.node layer2_2_part_0462 layer2_2_part_0465)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0467 : QuadLayer := (.leaf (sunMask% ["1z2815/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0468 : QuadLayer := (.leaf (sunMask%
    ["8z963/4z790/2z25/8z10/41z17/4z553/1z541/2z4291/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0469 : QuadLayer := (.node layer2_2_part_0467 layer2_2_part_0468)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0470 : QuadLayer := (.leaf (sunMask%
      ["1z6514/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0471 : QuadLayer := (.leaf (sunMask% ["4z981/4z3699/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0472 : QuadLayer := (.node layer2_2_part_0470 layer2_2_part_0471)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0473 : QuadLayer := (.node layer2_2_part_0469 layer2_2_part_0472)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0474 : QuadLayer := (.node layer2_2_part_0466 layer2_2_part_0473)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0475 : QuadLayer := (.node layer2_2_part_0459 layer2_2_part_0474)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0476 : QuadLayer := (.leaf (sunMask% ["1z5104/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0477 : QuadLayer := (.leaf (sunMask% ["8z632/1z9458/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0478 : QuadLayer := (.node layer2_2_part_0476 layer2_2_part_0477)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0479 : QuadLayer := (.leaf (sunMask%
      ["8z2476/4z1386/8z6512/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0480 : QuadLayer := (.leaf (sunMask% ["4z8200/1z1394/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0481 : QuadLayer := (.node layer2_2_part_0479 layer2_2_part_0480)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0482 : QuadLayer := (.node layer2_2_part_0478 layer2_2_part_0481)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0483 : QuadLayer := (.leaf (sunMask% ["8z420/2z8525/8z805/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0484 : QuadLayer := (.leaf (sunMask% ["8z10091/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0485 : QuadLayer := (.node layer2_2_part_0483 layer2_2_part_0484)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0486 : QuadLayer := (.leaf (sunMask%
    ["8z3700/4z117/1z2105/2z1075/2z2447/1z27/4z899/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0487 : QuadLayer := (.leaf (sunMask%
      ["8z4456/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0488 : QuadLayer := (.node layer2_2_part_0486 layer2_2_part_0487)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0489 : QuadLayer := (.node layer2_2_part_0485 layer2_2_part_0488)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0490 : QuadLayer := (.node layer2_2_part_0482 layer2_2_part_0489)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0491 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0492 : QuadLayer := (.leaf (sunMask% ["4z1116/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0493 : QuadLayer := (.node layer2_2_part_0491 layer2_2_part_0492)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0494 : QuadLayer := (.leaf (sunMask%
    ["8z5625/2z385/4z3039/4z375/1z740/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0495 : QuadLayer := (.leaf (sunMask%
      ["4z1378/4z3683/4z472/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0496 : QuadLayer := (.node layer2_2_part_0494 layer2_2_part_0495)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0497 : QuadLayer := (.node layer2_2_part_0493 layer2_2_part_0496)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0498 : QuadLayer := (.leaf (sunMask%
      ["2z554/1z2173/204z20/4z192/2z1326/4z66/4z684/2z635/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0499 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0500 : QuadLayer := (.node layer2_2_part_0498 layer2_2_part_0499)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0501 : QuadLayer := (.leaf (sunMask% ["8z2519/1z38/4z919/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0502 : QuadLayer := (.leaf (sunMask% ["4z2928/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0503 : QuadLayer := (.node layer2_2_part_0501 layer2_2_part_0502)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0504 : QuadLayer := (.node layer2_2_part_0500 layer2_2_part_0503)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0505 : QuadLayer := (.node layer2_2_part_0497 layer2_2_part_0504)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0506 : QuadLayer := (.node layer2_2_part_0490 layer2_2_part_0505)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0507 : QuadLayer := (.node layer2_2_part_0475 layer2_2_part_0506)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0508 : QuadLayer := (.node layer2_2_part_0444 layer2_2_part_0507)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0509 : QuadLayer := (.node layer2_2_part_0381 layer2_2_part_0508)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0510 : QuadLayer := (.node layer2_2_part_0254 layer2_2_part_0509)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0511 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0512 : QuadLayer := (.leaf (sunMask% ["4z1116/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0513 : QuadLayer := (.node layer2_2_part_0511 layer2_2_part_0512)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0514 : QuadLayer := (.leaf (sunMask% ["8z2793/4z1116/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0515 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0516 : QuadLayer := (.node layer2_2_part_0514 layer2_2_part_0515)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0517 : QuadLayer := (.node layer2_2_part_0513 layer2_2_part_0516)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0518 : QuadLayer := (.leaf (sunMask%
      ["1z3933/8z201/2z3226/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0519 : QuadLayer := (.leaf (sunMask% ["1z569/4z5696/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0520 : QuadLayer := (.node layer2_2_part_0518 layer2_2_part_0519)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0521 : QuadLayer := (.leaf (sunMask%
      ["4z3742/4z3415/1z740/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0522 : QuadLayer := (.leaf (sunMask% ["8z299/4z3683/4z327/8z144/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0523 : QuadLayer := (.node layer2_2_part_0521 layer2_2_part_0522)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0524 : QuadLayer := (.node layer2_2_part_0520 layer2_2_part_0523)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0525 : QuadLayer := (.node layer2_2_part_0517 layer2_2_part_0524)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0526 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0527 : QuadLayer := (.leaf (sunMask% ["2z1495/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0528 : QuadLayer := (.node layer2_2_part_0526 layer2_2_part_0527)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0529 : QuadLayer := (.leaf (sunMask%
      ["2z9526/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0530 : QuadLayer := (.leaf (sunMask% ["1z3003/2z2923/1z371/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0531 : QuadLayer := (.node layer2_2_part_0529 layer2_2_part_0530)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0532 : QuadLayer := (.node layer2_2_part_0528 layer2_2_part_0531)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0533 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0534 : QuadLayer := (.leaf (sunMask% ["2z8555/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0535 : QuadLayer := (.node layer2_2_part_0533 layer2_2_part_0534)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0536 : QuadLayer := (.leaf (sunMask% ["4z1529/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0537 : QuadLayer := (.leaf (sunMask%
      ["4z1785/1z1784/4z358/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0538 : QuadLayer := (.node layer2_2_part_0536 layer2_2_part_0537)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0539 : QuadLayer := (.node layer2_2_part_0535 layer2_2_part_0538)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0540 : QuadLayer := (.node layer2_2_part_0532 layer2_2_part_0539)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0541 : QuadLayer := (.node layer2_2_part_0525 layer2_2_part_0540)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0542 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0543 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0544 : QuadLayer := (.node layer2_2_part_0542 layer2_2_part_0543)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0545 : QuadLayer := (.leaf (sunMask% ["2z353/4z141/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0546 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0547 : QuadLayer := (.node layer2_2_part_0545 layer2_2_part_0546)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0548 : QuadLayer := (.node layer2_2_part_0544 layer2_2_part_0547)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0549 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0550 : QuadLayer := (.leaf (sunMask% ["2z206/8z268/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0551 : QuadLayer := (.node layer2_2_part_0549 layer2_2_part_0550)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0552 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0553 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0554 : QuadLayer := (.node layer2_2_part_0552 layer2_2_part_0553)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0555 : QuadLayer := (.node layer2_2_part_0551 layer2_2_part_0554)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0556 : QuadLayer := (.node layer2_2_part_0548 layer2_2_part_0555)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0557 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0558 : QuadLayer := (.leaf (sunMask% ["1z8182/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0559 : QuadLayer := (.node layer2_2_part_0557 layer2_2_part_0558)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0560 : QuadLayer := (.leaf (sunMask% ["1z247/1z7934/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0561 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0562 : QuadLayer := (.node layer2_2_part_0560 layer2_2_part_0561)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0563 : QuadLayer := (.node layer2_2_part_0559 layer2_2_part_0562)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0564 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0565 : QuadLayer := (.leaf (sunMask% ["1z1971/4z6210/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0566 : QuadLayer := (.node layer2_2_part_0564 layer2_2_part_0565)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0567 : QuadLayer := (.leaf (sunMask% ["1z8182/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0568 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0569 : QuadLayer := (.node layer2_2_part_0567 layer2_2_part_0568)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0570 : QuadLayer := (.node layer2_2_part_0566 layer2_2_part_0569)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0571 : QuadLayer := (.node layer2_2_part_0563 layer2_2_part_0570)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0572 : QuadLayer := (.node layer2_2_part_0556 layer2_2_part_0571)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0573 : QuadLayer := (.node layer2_2_part_0541 layer2_2_part_0572)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0575 : QuadLayer := (.node layer2_2_part_0573 layer2_2_part_0574)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0577 : QuadLayer := (.node layer2_2_part_0575 layer2_2_part_0576)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0579 : QuadLayer := (.node layer2_2_part_0577 layer2_2_part_0578)
/-- Generated certificate helper. -/
noncomputable def layer2_2_part_0580 : QuadLayer := (.node layer2_2_part_0510 layer2_2_part_0579)

/-- Generated certificate root. -/
noncomputable def L2 : QuadLayer := layer2_2_part_0580

end Sun273568.Quad.Prune2
