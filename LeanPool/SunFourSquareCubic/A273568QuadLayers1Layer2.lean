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

/-- Four-prime pruning layer `L2` for the quad layers1layer2 case. -/
noncomputable def layer1x2Part0000 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0001 : QuadLayer := (.leaf (sunMask%
    ["1z5475/40000001z100/2z823/1z226/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0002 : QuadLayer := (.node layer1x2Part0000 layer1x2Part0001)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0003 : QuadLayer := (.leaf (sunMask% ["4z1544/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0004 : QuadLayer := (.leaf (sunMask% ["8z3840/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0005 : QuadLayer := (.node layer1x2Part0003 layer1x2Part0004)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0006 : QuadLayer := (.node layer1x2Part0002 layer1x2Part0005)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0007 : QuadLayer := (.leaf (sunMask% ["8z1451/az4001/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0008 : QuadLayer := (.leaf (sunMask% ["1z421/2z387/1z4668/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0009 : QuadLayer := (.node layer1x2Part0007 layer1x2Part0008)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0010 : QuadLayer := (.leaf (sunMask% ["8z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0011 : QuadLayer := (.leaf (sunMask%
    ["8z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0012 : QuadLayer := (.node layer1x2Part0010 layer1x2Part0011)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0013 : QuadLayer := (.node layer1x2Part0009 layer1x2Part0012)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0014 : QuadLayer := (.node layer1x2Part0006 layer1x2Part0013)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0015 : QuadLayer := (.leaf (sunMask% ["8z4602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0016 : QuadLayer := (.leaf (sunMask%
    ["8z4602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0017 : QuadLayer := (.node layer1x2Part0015 layer1x2Part0016)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0018 : QuadLayer := (.leaf (sunMask% ["1z2182/1z461/8z1447/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0019 : QuadLayer := (.leaf (sunMask%
    ["8z2351/az2385/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0020 : QuadLayer := (.node layer1x2Part0018 layer1x2Part0019)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0021 : QuadLayer := (.node layer1x2Part0017 layer1x2Part0020)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0022 : QuadLayer := (.leaf (sunMask% ["2z2221/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0023 : QuadLayer := (.leaf (sunMask%
    ["4z5339/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0024 : QuadLayer := (.node layer1x2Part0022 layer1x2Part0023)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0025 : QuadLayer := (.leaf (sunMask%
    ["1z6117/2z70/1z12/2z212/4z88/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0026 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0027 : QuadLayer := (.node layer1x2Part0025 layer1x2Part0026)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0028 : QuadLayer := (.node layer1x2Part0024 layer1x2Part0027)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0029 : QuadLayer := (.node layer1x2Part0021 layer1x2Part0028)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0030 : QuadLayer := (.node layer1x2Part0014 layer1x2Part0029)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0031 : QuadLayer := (.leaf (sunMask% ["8z4602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0032 : QuadLayer := (.leaf (sunMask% ["8z4602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0033 : QuadLayer := (.node layer1x2Part0031 layer1x2Part0032)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0034 : QuadLayer := (.leaf (sunMask% ["8z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0035 : QuadLayer := (.leaf (sunMask% ["8z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0036 : QuadLayer := (.node layer1x2Part0034 layer1x2Part0035)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0037 : QuadLayer := (.node layer1x2Part0033 layer1x2Part0036)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0038 : QuadLayer := (.leaf (sunMask%
    ["8z669/4z284/5z496/2z929/2z282/1z901/1z1886/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0039 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0040 : QuadLayer := (.node layer1x2Part0038 layer1x2Part0039)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0041 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0042 : QuadLayer := (.leaf (sunMask%
    ["8z138/1z58/8z368/4z1186/4z795/8z628/5z1756/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0043 : QuadLayer := (.node layer1x2Part0041 layer1x2Part0042)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0044 : QuadLayer := (.node layer1x2Part0040 layer1x2Part0043)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0045 : QuadLayer := (.node layer1x2Part0037 layer1x2Part0044)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0046 : QuadLayer := (.leaf (sunMask% ["2z3009/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0047 : QuadLayer := (.leaf (sunMask%
    ["2z1153/2z141/88z2420/2z428/8z34/4z99/8z206/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0048 : QuadLayer := (.node layer1x2Part0046 layer1x2Part0047)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0049 : QuadLayer := (.leaf certificateQuadLayers1Mask474)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0050 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0051 : QuadLayer := (.node layer1x2Part0049 layer1x2Part0050)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0052 : QuadLayer := (.node layer1x2Part0048 layer1x2Part0051)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0053 : QuadLayer := (.leaf (sunMask% ["4z4832/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0054 : QuadLayer := (.leaf certificateQuadLayers1Mask475)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0055 : QuadLayer := (.node layer1x2Part0053 layer1x2Part0054)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0056 : QuadLayer := (.leaf (sunMask%
    ["2z837/2z188/12z1233/1z123/4z66/2z214/4z82/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0057 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0058 : QuadLayer := (.node layer1x2Part0056 layer1x2Part0057)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0059 : QuadLayer := (.node layer1x2Part0055 layer1x2Part0058)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0060 : QuadLayer := (.node layer1x2Part0052 layer1x2Part0059)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0061 : QuadLayer := (.node layer1x2Part0045 layer1x2Part0060)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0062 : QuadLayer := (.node layer1x2Part0030 layer1x2Part0061)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0063 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0064 : QuadLayer := (.leaf (sunMask%
    ["8z189/9z1259/2z2064/8z10/1z273/1z634/1z229/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0065 : QuadLayer := (.node layer1x2Part0063 layer1x2Part0064)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0066 : QuadLayer := (.leaf certificateQuadLayers1Mask476)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0067 : QuadLayer := (.leaf (sunMask% ["4z4171/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0068 : QuadLayer := (.node layer1x2Part0066 layer1x2Part0067)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0069 : QuadLayer := (.node layer1x2Part0065 layer1x2Part0068)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0070 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0071 : QuadLayer := (.leaf certificateQuadLayers1Mask477)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0072 : QuadLayer := (.node layer1x2Part0070 layer1x2Part0071)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0073 : QuadLayer := (.leaf (sunMask%
    ["8z236/22z988/8z564/4z59/2z523/8z505/2z75/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0074 : QuadLayer := (.leaf (sunMask% ["2z5585/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0075 : QuadLayer := (.node layer1x2Part0073 layer1x2Part0074)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0076 : QuadLayer := (.node layer1x2Part0072 layer1x2Part0075)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0077 : QuadLayer := (.node layer1x2Part0069 layer1x2Part0076)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0078 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0079 : QuadLayer := (.leaf (sunMask%
    ["2z1103/4z142/2z46/48z435/1z494/4z227/4z895/1z535/4z602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0080 : QuadLayer := (.node layer1x2Part0078 layer1x2Part0079)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0081 : QuadLayer := (.leaf (sunMask%
    ["4z796/1z658/2z230/4z188/24z46/8z939/8z924/1z440/4z364/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0082 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0083 : QuadLayer := (.node layer1x2Part0081 layer1x2Part0082)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0084 : QuadLayer := (.node layer1x2Part0080 layer1x2Part0083)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0085 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0086 : QuadLayer := (.leaf (sunMask%
    ["4z439/4z93/44z140/1z1120/2z299/1z1149/2z1263/2z193/4z306/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0087 : QuadLayer := (.node layer1x2Part0085 layer1x2Part0086)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0088 : QuadLayer := (.leaf (sunMask%
    ["4z1016/4z649/2z744/4z142/1z141/44z226/4z326/4z288/8z876/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0089 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0090 : QuadLayer := (.node layer1x2Part0088 layer1x2Part0089)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0091 : QuadLayer := (.node layer1x2Part0087 layer1x2Part0090)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0092 : QuadLayer := (.node layer1x2Part0084 layer1x2Part0091)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0093 : QuadLayer := (.node layer1x2Part0077 layer1x2Part0092)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0094 : QuadLayer := (.leaf (sunMask%
    ["1z28/1z47/4z20/2z287/4z85/2z775/1z3966/1z1203/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0095 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0096 : QuadLayer := (.node layer1x2Part0094 layer1x2Part0095)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0097 : QuadLayer := (.leaf (sunMask%
    ["8z4875/24z30/1z1438/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0098 : QuadLayer := (.leaf (sunMask%
    ["1z17/4z12/2408z58/8z80/1z4182/4z142/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0099 : QuadLayer := (.node layer1x2Part0097 layer1x2Part0098)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0100 : QuadLayer := (.node layer1x2Part0096 layer1x2Part0099)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0101 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0102 : QuadLayer := (.leaf (sunMask%
    ["8z653/1z3802/8z375/8z778/8z1227/10000000002z177/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0103 : QuadLayer := (.node layer1x2Part0101 layer1x2Part0102)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0104 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0105 : QuadLayer := (.leaf (sunMask%
    ["8z505/8z785/2z1167/1z1193/4z3027/1004z166/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0106 : QuadLayer := (.node layer1x2Part0104 layer1x2Part0105)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0107 : QuadLayer := (.node layer1x2Part0103 layer1x2Part0106)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0108 : QuadLayer := (.node layer1x2Part0100 layer1x2Part0107)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0109 : QuadLayer := (.leaf (sunMask%
    ["108z22/1z3620/2z1939/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0110 : QuadLayer := (.leaf (sunMask% ["8z7027/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0111 : QuadLayer := (.node layer1x2Part0109 layer1x2Part0110)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0112 : QuadLayer := (.leaf (sunMask%
    ["4z2682/24z38/4z2569/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0113 : QuadLayer := (.leaf (sunMask% ["8z6345/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0114 : QuadLayer := (.node layer1x2Part0112 layer1x2Part0113)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0115 : QuadLayer := (.node layer1x2Part0111 layer1x2Part0114)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0116 : QuadLayer := (.leaf (sunMask%
    ["2z2583/81z19/8z4424/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0117 : QuadLayer := (.leaf (sunMask%
    ["1z74/4z40/40000002z18/142z1183/2z149/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0118 : QuadLayer := (.node layer1x2Part0116 layer1x2Part0117)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0119 : QuadLayer := (.leaf (sunMask%
    ["2z28/4z94/1z18/8z69/1z99/2z4974/8z769/2z959/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0120 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0121 : QuadLayer := (.node layer1x2Part0119 layer1x2Part0120)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0122 : QuadLayer := (.node layer1x2Part0118 layer1x2Part0121)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0123 : QuadLayer := (.node layer1x2Part0115 layer1x2Part0122)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0124 : QuadLayer := (.node layer1x2Part0108 layer1x2Part0123)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0125 : QuadLayer := (.node layer1x2Part0093 layer1x2Part0124)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0126 : QuadLayer := (.node layer1x2Part0062 layer1x2Part0125)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0127 : QuadLayer := (.leaf (sunMask% ["2z1428/2z39/1z5560/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0128 : QuadLayer := (.leaf (sunMask%
    ["4z379/4z16/2z1406/4z49/20400000000041z3756/8z1575/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0129 : QuadLayer := (.node layer1x2Part0127 layer1x2Part0128)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0130 : QuadLayer := (.leaf (sunMask%
    ["2z718/4z841/4z2306/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0131 : QuadLayer := (.leaf (sunMask%
    ["8z897/1z814/2z110/1z1159/2z472/1z2767/2z626/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0132 : QuadLayer := (.node layer1x2Part0130 layer1x2Part0131)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0133 : QuadLayer := (.node layer1x2Part0129 layer1x2Part0132)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0134 : QuadLayer := (.leaf (sunMask%
    ["4z526/4z356/8z2295/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0135 : QuadLayer := (.leaf (sunMask%
    ["8z427/1z3720/4z141/8z637/8z149/1z712/1z1009/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0136 : QuadLayer := (.node layer1x2Part0134 layer1x2Part0135)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0137 : QuadLayer := (.leaf (sunMask%
    ["8z3753/8z22/4z2569/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0138 : QuadLayer := (.leaf (sunMask%
    ["4z189/4z28/4z1158/1z125/1z2683/48z18/200000008z1955/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0139 : QuadLayer := (.node layer1x2Part0137 layer1x2Part0138)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0140 : QuadLayer := (.node layer1x2Part0136 layer1x2Part0139)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0141 : QuadLayer := (.node layer1x2Part0133 layer1x2Part0140)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0142 : QuadLayer := (.leaf (sunMask%
    ["4z229/2z101/1z259/8z371/8z80/4z13/8z4565/4z729/8z81/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0143 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0144 : QuadLayer := (.node layer1x2Part0142 layer1x2Part0143)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0145 : QuadLayer := (.leaf certificateQuadLayers1Mask478)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0146 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0147 : QuadLayer := (.node layer1x2Part0145 layer1x2Part0146)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0148 : QuadLayer := (.node layer1x2Part0144 layer1x2Part0147)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0149 : QuadLayer := (.leaf (sunMask%
    ["4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0150 : QuadLayer := (.leaf (sunMask% ["1z4806/4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0151 : QuadLayer := (.node layer1x2Part0149 layer1x2Part0150)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0152 : QuadLayer := (.leaf (sunMask%
    ["2z32/8z109/8z563/8z2618/1z68/100020102z92/4z1158/2z583/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0153 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0154 : QuadLayer := (.node layer1x2Part0152 layer1x2Part0153)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0155 : QuadLayer := (.node layer1x2Part0151 layer1x2Part0154)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0156 : QuadLayer := (.node layer1x2Part0148 layer1x2Part0155)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0157 : QuadLayer := (.node layer1x2Part0141 layer1x2Part0156)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0158 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0159 : QuadLayer := (.leaf (sunMask% ["1z160/8z5704/8z57/1z303/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0160 : QuadLayer := (.node layer1x2Part0158 layer1x2Part0159)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0161 : QuadLayer := (.leaf (sunMask%
    ["1z1320/1z241/1102z11/4z10/2z29/2z130/4z1238/8z412/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0162 : QuadLayer := (.leaf (sunMask%
    ["4z5765/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0163 : QuadLayer := (.node layer1x2Part0161 layer1x2Part0162)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0164 : QuadLayer := (.node layer1x2Part0160 layer1x2Part0163)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0165 : QuadLayer := (.leaf (sunMask% ["4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0166 : QuadLayer := (.leaf (sunMask% ["4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0167 : QuadLayer := (.node layer1x2Part0165 layer1x2Part0166)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0168 : QuadLayer := (.leaf (sunMask%
    ["8z229/2z1457/1z1563/10002z1833/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0169 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0170 : QuadLayer := (.node layer1x2Part0168 layer1x2Part0169)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0171 : QuadLayer := (.node layer1x2Part0167 layer1x2Part0170)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0172 : QuadLayer := (.node layer1x2Part0164 layer1x2Part0171)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0173 : QuadLayer := (.leaf (sunMask% ["8z5761/48z81/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0174 : QuadLayer := (.leaf (sunMask% ["8z41/1z2598/8z266/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0175 : QuadLayer := (.node layer1x2Part0173 layer1x2Part0174)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0176 : QuadLayer := (.leaf (sunMask%
    ["4z1051/2z695/2z189/100020000000004z1687/4z135/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0177 : QuadLayer := (.leaf (sunMask%
    ["108z1351/4z1495/2z538/4z864/1z134/4z2109/1z620/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0178 : QuadLayer := (.node layer1x2Part0176 layer1x2Part0177)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0179 : QuadLayer := (.node layer1x2Part0175 layer1x2Part0178)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0180 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0181 : QuadLayer := (.leaf (sunMask% ["8z7239/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0182 : QuadLayer := (.node layer1x2Part0180 layer1x2Part0181)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0183 : QuadLayer := (.leaf (sunMask%
    ["102z1715/2z1885/1000001z18/2z166/4z1048/1z10/4z591/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0184 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0185 : QuadLayer := (.node layer1x2Part0183 layer1x2Part0184)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0186 : QuadLayer := (.node layer1x2Part0182 layer1x2Part0185)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0187 : QuadLayer := (.node layer1x2Part0179 layer1x2Part0186)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0188 : QuadLayer := (.node layer1x2Part0172 layer1x2Part0187)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0189 : QuadLayer := (.node layer1x2Part0157 layer1x2Part0188)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0190 : QuadLayer := (.leaf (sunMask%
    ["1z980/8z678/1z555/8z2132/8z2442/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0191 : QuadLayer := (.leaf (sunMask%
    ["1z94/1z243/2z1748/8z54/1z1341/2z1018/1z26/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0192 : QuadLayer := (.node layer1x2Part0190 layer1x2Part0191)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0193 : QuadLayer := (.leaf (sunMask% ["2z174/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0194 : QuadLayer := (.leaf (sunMask% ["1z1677/2z3562/4z1491/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0195 : QuadLayer := (.node layer1x2Part0193 layer1x2Part0194)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0196 : QuadLayer := (.node layer1x2Part0192 layer1x2Part0195)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0197 : QuadLayer := (.leaf (sunMask%
    ["4z12/8z2977/1z3654/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0198 : QuadLayer := (.leaf (sunMask% ["1z7037/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0199 : QuadLayer := (.node layer1x2Part0197 layer1x2Part0198)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0200 : QuadLayer := (.leaf (sunMask%
    ["1z7037/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0201 : QuadLayer := (.leaf (sunMask% ["2z3246/2z2240/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0202 : QuadLayer := (.node layer1x2Part0200 layer1x2Part0201)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0203 : QuadLayer := (.node layer1x2Part0199 layer1x2Part0202)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0204 : QuadLayer := (.node layer1x2Part0196 layer1x2Part0203)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0205 : QuadLayer := (.leaf (sunMask%
    ["2080000000008z433/1z3018/4z635/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0206 : QuadLayer := (.leaf (sunMask% ["8z4098/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0207 : QuadLayer := (.node layer1x2Part0205 layer1x2Part0206)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0208 : QuadLayer := (.leaf (sunMask%
    ["4z411/10080001z3467/8z451/2z174/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0209 : QuadLayer := (.leaf certificateQuadLayers1Mask479)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0210 : QuadLayer := (.node layer1x2Part0208 layer1x2Part0209)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0211 : QuadLayer := (.node layer1x2Part0207 layer1x2Part0210)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0212 : QuadLayer := (.leaf (sunMask%
    ["4z102/8z598/8z555/1z4205/8z1271/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0213 : QuadLayer := (.leaf (sunMask%
    ["1z2821/2z4215/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0214 : QuadLayer := (.node layer1x2Part0212 layer1x2Part0213)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0215 : QuadLayer := (.leaf (sunMask% ["1z6220/4z816/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0216 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0217 : QuadLayer := (.node layer1x2Part0215 layer1x2Part0216)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0218 : QuadLayer := (.node layer1x2Part0214 layer1x2Part0217)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0219 : QuadLayer := (.node layer1x2Part0211 layer1x2Part0218)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0220 : QuadLayer := (.node layer1x2Part0204 layer1x2Part0219)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0221 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0222 : QuadLayer := (.leaf (sunMask% ["2z4552/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0223 : QuadLayer := (.node layer1x2Part0221 layer1x2Part0222)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0224 : QuadLayer := (.leaf (sunMask%
    ["4z816/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0225 : QuadLayer := (.leaf (sunMask% ["2z5784/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0226 : QuadLayer := (.node layer1x2Part0224 layer1x2Part0225)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0227 : QuadLayer := (.node layer1x2Part0223 layer1x2Part0226)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0228 : QuadLayer := (.leaf (sunMask%
    ["2z1543/2z1482/4z250/1z33/400100000008z47/8z1779/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0229 : QuadLayer := (.leaf (sunMask%
    ["2z475/1z491/4z2117/4z1129/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0230 : QuadLayer := (.node layer1x2Part0228 layer1x2Part0229)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0231 : QuadLayer := (.leaf (sunMask%
    ["8z1544/1z1537/4z272/1z190/1z1225/4z191/1z437/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0232 : QuadLayer := (.leaf (sunMask%
    ["4z476/1z2836/4z993/4z116/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0233 : QuadLayer := (.node layer1x2Part0231 layer1x2Part0232)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0234 : QuadLayer := (.node layer1x2Part0230 layer1x2Part0233)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0235 : QuadLayer := (.node layer1x2Part0227 layer1x2Part0234)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0236 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0237 : QuadLayer := (.leaf (sunMask%
    ["8z3673/1z31/82z767/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0238 : QuadLayer := (.node layer1x2Part0236 layer1x2Part0237)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0239 : QuadLayer := (.leaf (sunMask% ["1z1994/1z1980/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0240 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0241 : QuadLayer := (.node layer1x2Part0239 layer1x2Part0240)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0242 : QuadLayer := (.node layer1x2Part0238 layer1x2Part0241)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0243 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0244 : QuadLayer := (.leaf (sunMask% ["2z1852/8z3441/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0245 : QuadLayer := (.node layer1x2Part0243 layer1x2Part0244)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0246 : QuadLayer := (.leaf (sunMask%
    ["2z2217/4z18/3z483/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0247 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0248 : QuadLayer := (.node layer1x2Part0246 layer1x2Part0247)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0249 : QuadLayer := (.node layer1x2Part0245 layer1x2Part0248)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0250 : QuadLayer := (.node layer1x2Part0242 layer1x2Part0249)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0251 : QuadLayer := (.node layer1x2Part0235 layer1x2Part0250)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0252 : QuadLayer := (.node layer1x2Part0220 layer1x2Part0251)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0253 : QuadLayer := (.node layer1x2Part0189 layer1x2Part0252)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0254 : QuadLayer := (.node layer1x2Part0126 layer1x2Part0253)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0255 : QuadLayer := (.leaf (sunMask%
    ["4000040000002000000002z5241/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0256 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0257 : QuadLayer := (.node layer1x2Part0255 layer1x2Part0256)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0258 : QuadLayer := (.leaf (sunMask%
    ["1z1159/2z2311/84z502/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0259 : QuadLayer := (.leaf (sunMask% ["8z1992/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0260 : QuadLayer := (.node layer1x2Part0258 layer1x2Part0259)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0261 : QuadLayer := (.node layer1x2Part0257 layer1x2Part0260)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0262 : QuadLayer := (.leaf (sunMask%
    ["9z23/800001z4006/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0263 : QuadLayer := (.leaf (sunMask% ["2z771/2z3721/5z800/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0264 : QuadLayer := (.node layer1x2Part0262 layer1x2Part0263)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0265 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0266 : QuadLayer := (.leaf (sunMask% ["1z3445/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0267 : QuadLayer := (.node layer1x2Part0265 layer1x2Part0266)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0268 : QuadLayer := (.node layer1x2Part0264 layer1x2Part0267)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0269 : QuadLayer := (.node layer1x2Part0261 layer1x2Part0268)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0270 : QuadLayer := (.leaf (sunMask% ["2z4878/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0271 : QuadLayer := (.leaf (sunMask% ["4z7047/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0272 : QuadLayer := (.node layer1x2Part0270 layer1x2Part0271)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0273 : QuadLayer := (.leaf (sunMask% ["2z1742/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0274 : QuadLayer := (.leaf (sunMask%
    ["4z3994/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0275 : QuadLayer := (.node layer1x2Part0273 layer1x2Part0274)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0276 : QuadLayer := (.node layer1x2Part0272 layer1x2Part0275)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0277 : QuadLayer := (.leaf (sunMask% ["2z4878/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0278 : QuadLayer := (.leaf (sunMask% ["4z3204/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0279 : QuadLayer := (.node layer1x2Part0277 layer1x2Part0278)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0280 : QuadLayer := (.leaf (sunMask% ["8z6161/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0281 : QuadLayer := (.leaf (sunMask% ["4z5229/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0282 : QuadLayer := (.node layer1x2Part0280 layer1x2Part0281)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0283 : QuadLayer := (.node layer1x2Part0279 layer1x2Part0282)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0284 : QuadLayer := (.node layer1x2Part0276 layer1x2Part0283)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0285 : QuadLayer := (.node layer1x2Part0269 layer1x2Part0284)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0286 : QuadLayer := (.leaf (sunMask% ["2z1018/4z2350/1z3195/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0287 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0288 : QuadLayer := (.node layer1x2Part0286 layer1x2Part0287)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0289 : QuadLayer := (.leaf certificateQuadLayers1Mask480)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0290 : QuadLayer := (.leaf (sunMask% ["1z1702/1z2571/1z1056/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0291 : QuadLayer := (.node layer1x2Part0289 layer1x2Part0290)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0292 : QuadLayer := (.node layer1x2Part0288 layer1x2Part0291)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0293 : QuadLayer := (.leaf (sunMask% ["8z2002/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0294 : QuadLayer := (.leaf (sunMask% ["82z1449/8z1712/1z250/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0295 : QuadLayer := (.node layer1x2Part0293 layer1x2Part0294)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0296 : QuadLayer := (.leaf (sunMask% ["1z5190/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0297 : QuadLayer := (.leaf (sunMask% ["1z2838/44z2435/2z55/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0298 : QuadLayer := (.node layer1x2Part0296 layer1x2Part0297)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0299 : QuadLayer := (.node layer1x2Part0295 layer1x2Part0298)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0300 : QuadLayer := (.node layer1x2Part0292 layer1x2Part0299)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0301 : QuadLayer := (.leaf (sunMask%
    ["2z3324/2z222/8z1992/2z119/1z676/4z104/2z517/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0302 : QuadLayer := (.leaf (sunMask%
    ["4z3198/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0303 : QuadLayer := (.node layer1x2Part0301 layer1x2Part0302)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0304 : QuadLayer := (.leaf (sunMask%
    ["1z1898/2z760/1z1153/1z1329/4z163/2z301/4z696/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0305 : QuadLayer := (.leaf (sunMask% ["1z2201/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0306 : QuadLayer := (.node layer1x2Part0304 layer1x2Part0305)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0307 : QuadLayer := (.node layer1x2Part0303 layer1x2Part0306)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0308 : QuadLayer := (.leaf certificateQuadLayers1Mask481)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0309 : QuadLayer := (.leaf (sunMask% ["1z1676/8z1424/8z538/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0310 : QuadLayer := (.node layer1x2Part0308 layer1x2Part0309)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0311 : QuadLayer := (.leaf (sunMask% ["4z1651/2z1964/8z2192/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0312 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0313 : QuadLayer := (.node layer1x2Part0311 layer1x2Part0312)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0314 : QuadLayer := (.node layer1x2Part0310 layer1x2Part0313)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0315 : QuadLayer := (.node layer1x2Part0307 layer1x2Part0314)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0316 : QuadLayer := (.node layer1x2Part0300 layer1x2Part0315)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0317 : QuadLayer := (.node layer1x2Part0285 layer1x2Part0316)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0318 : QuadLayer := (.leaf (sunMask%
    ["2z64/4z2856/3z332/4z996/2z134/1z943/1z1234/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0319 : QuadLayer := (.leaf (sunMask%
    ["4z1187/4z1057/200028z2246/4z1167/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0320 : QuadLayer := (.node layer1x2Part0318 layer1x2Part0319)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0321 : QuadLayer := (.leaf (sunMask% ["4z696/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0322 : QuadLayer := (.leaf (sunMask% ["1z3346/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0323 : QuadLayer := (.node layer1x2Part0321 layer1x2Part0322)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0324 : QuadLayer := (.node layer1x2Part0320 layer1x2Part0323)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0325 : QuadLayer := (.leaf (sunMask% ["1z1299/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0326 : QuadLayer := (.leaf (sunMask%
    ["8z2460/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0327 : QuadLayer := (.node layer1x2Part0325 layer1x2Part0326)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0328 : QuadLayer := (.leaf (sunMask%
    ["8z54/4z2157/200000001z343/8z122/2z1005/4z1173/4z996/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0329 : QuadLayer := (.leaf (sunMask%
    ["20800004z394/2z759/8z818/4z518/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0330 : QuadLayer := (.node layer1x2Part0328 layer1x2Part0329)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0331 : QuadLayer := (.node layer1x2Part0327 layer1x2Part0330)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0332 : QuadLayer := (.node layer1x2Part0324 layer1x2Part0331)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0333 : QuadLayer := (.leaf (sunMask%
    ["44z389/2z5102/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0334 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0335 : QuadLayer := (.node layer1x2Part0333 layer1x2Part0334)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0336 : QuadLayer := (.leaf (sunMask% ["1z189/1z6683/4z248/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0337 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0338 : QuadLayer := (.node layer1x2Part0336 layer1x2Part0337)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0339 : QuadLayer := (.node layer1x2Part0335 layer1x2Part0338)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0340 : QuadLayer := (.leaf (sunMask% ["4z1662/2z3634/8z194/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0341 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0342 : QuadLayer := (.node layer1x2Part0340 layer1x2Part0341)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0343 : QuadLayer := (.leaf (sunMask%
    ["202z20/404z2401/1z332/4z156/1z902/4z1076/1z1029/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0344 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0345 : QuadLayer := (.node layer1x2Part0343 layer1x2Part0344)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0346 : QuadLayer := (.node layer1x2Part0342 layer1x2Part0345)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0347 : QuadLayer := (.node layer1x2Part0339 layer1x2Part0346)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0348 : QuadLayer := (.node layer1x2Part0332 layer1x2Part0347)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0349 : QuadLayer := (.leaf (sunMask% ["2z6115/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0350 : QuadLayer := (.leaf (sunMask%
    ["2z539/2z415/2z4990/1z95/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0351 : QuadLayer := (.node layer1x2Part0349 layer1x2Part0350)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0352 : QuadLayer := (.leaf (sunMask% ["1z4219/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0353 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0354 : QuadLayer := (.node layer1x2Part0352 layer1x2Part0353)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0355 : QuadLayer := (.node layer1x2Part0351 layer1x2Part0354)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0356 : QuadLayer := (.leaf (sunMask% ["2z1613/4z4782/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0357 : QuadLayer := (.leaf certificateQuadLayers1Mask482)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0358 : QuadLayer := (.node layer1x2Part0356 layer1x2Part0357)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0359 : QuadLayer := (.leaf certificateQuadLayers1Mask483)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0360 : QuadLayer := (.leaf (sunMask%
    ["2z335/4z1020/4z15/2z1769/1z423/4z2572/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0361 : QuadLayer := (.node layer1x2Part0359 layer1x2Part0360)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0362 : QuadLayer := (.node layer1x2Part0358 layer1x2Part0361)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0363 : QuadLayer := (.node layer1x2Part0355 layer1x2Part0362)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0364 : QuadLayer := (.leaf (sunMask%
    ["8z978/2z461/4z1052/8z2757/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0365 : QuadLayer := (.leaf certificateQuadLayers1Mask484)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0366 : QuadLayer := (.node layer1x2Part0364 layer1x2Part0365)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0367 : QuadLayer := (.leaf certificateQuadLayers1Mask485)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0368 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0369 : QuadLayer := (.node layer1x2Part0367 layer1x2Part0368)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0370 : QuadLayer := (.node layer1x2Part0366 layer1x2Part0369)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0371 : QuadLayer := (.leaf (sunMask%
    ["4z1113/8z1242/2z19/18z2757/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0372 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0373 : QuadLayer := (.node layer1x2Part0371 layer1x2Part0372)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0374 : QuadLayer := (.leaf (sunMask%
    ["1z45/1z276/4z1272/2z1476/2z49/8z1484/4z1932/808z435/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0375 : QuadLayer := (.leaf (sunMask%
    ["1z2996/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0376 : QuadLayer := (.node layer1x2Part0374 layer1x2Part0375)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0377 : QuadLayer := (.node layer1x2Part0373 layer1x2Part0376)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0378 : QuadLayer := (.node layer1x2Part0370 layer1x2Part0377)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0379 : QuadLayer := (.node layer1x2Part0363 layer1x2Part0378)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0380 : QuadLayer := (.node layer1x2Part0348 layer1x2Part0379)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0381 : QuadLayer := (.node layer1x2Part0317 layer1x2Part0380)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0382 : QuadLayer := (.leaf (sunMask%
    ["2z5950/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0383 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0384 : QuadLayer := (.node layer1x2Part0382 layer1x2Part0383)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0385 : QuadLayer := (.leaf (sunMask% ["1z760/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0386 : QuadLayer := (.leaf (sunMask%
    ["4z274/1z1510/4z819/4z1183/2z1739/2z646/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0387 : QuadLayer := (.node layer1x2Part0385 layer1x2Part0386)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0388 : QuadLayer := (.node layer1x2Part0384 layer1x2Part0387)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0389 : QuadLayer := (.leaf (sunMask%
    ["8z1575/8z3793/4z1407/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0390 : QuadLayer := (.leaf (sunMask% ["2z173/1z372/2z1042/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0391 : QuadLayer := (.node layer1x2Part0389 layer1x2Part0390)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0392 : QuadLayer := (.leaf (sunMask% ["8z1519/1z2358/1z2029/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0393 : QuadLayer := (.leaf (sunMask% ["1z288/4z3760/2z646/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0394 : QuadLayer := (.node layer1x2Part0392 layer1x2Part0393)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0395 : QuadLayer := (.node layer1x2Part0391 layer1x2Part0394)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0396 : QuadLayer := (.node layer1x2Part0388 layer1x2Part0395)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0397 : QuadLayer := (.leaf (sunMask% ["82z1692/1z792/1z2268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0398 : QuadLayer := (.leaf (sunMask% ["1z6353/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0399 : QuadLayer := (.node layer1x2Part0397 layer1x2Part0398)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0400 : QuadLayer := (.leaf (sunMask% ["2z273/3z2116/8z3252/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0401 : QuadLayer := (.leaf (sunMask% ["2z7005/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0402 : QuadLayer := (.node layer1x2Part0400 layer1x2Part0401)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0403 : QuadLayer := (.node layer1x2Part0399 layer1x2Part0402)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0404 : QuadLayer := (.leaf (sunMask% ["8z3932/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0405 : QuadLayer := (.leaf (sunMask%
    ["2z272/2z1286/2z1997/1z2059/2z373/2z1042/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0406 : QuadLayer := (.node layer1x2Part0404 layer1x2Part0405)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0407 : QuadLayer := (.leaf (sunMask% ["8z4887/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0408 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0409 : QuadLayer := (.node layer1x2Part0407 layer1x2Part0408)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0410 : QuadLayer := (.node layer1x2Part0406 layer1x2Part0409)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0411 : QuadLayer := (.node layer1x2Part0403 layer1x2Part0410)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0412 : QuadLayer := (.node layer1x2Part0396 layer1x2Part0411)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0413 : QuadLayer := (.leaf (sunMask%
    ["2z170/4z822/2z1469/8z107/4z1585/1z3061/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0414 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0415 : QuadLayer := (.node layer1x2Part0413 layer1x2Part0414)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0416 : QuadLayer := (.leaf certificateQuadLayers1Mask486)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0417 : QuadLayer := (.leaf (sunMask% ["2z7005/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0418 : QuadLayer := (.node layer1x2Part0416 layer1x2Part0417)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0419 : QuadLayer := (.node layer1x2Part0415 layer1x2Part0418)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0420 : QuadLayer := (.leaf certificateQuadLayers1Mask487)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0421 : QuadLayer := (.leaf (sunMask% ["1z6353/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0422 : QuadLayer := (.node layer1x2Part0420 layer1x2Part0421)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0423 : QuadLayer := (.leaf (sunMask%
    ["4z875/4z50/8z512/2z273/2z3829/8z1539/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0424 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0425 : QuadLayer := (.node layer1x2Part0423 layer1x2Part0424)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0426 : QuadLayer := (.node layer1x2Part0422 layer1x2Part0425)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0427 : QuadLayer := (.node layer1x2Part0419 layer1x2Part0426)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0428 : QuadLayer := (.leaf (sunMask% ["2z294/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0429 : QuadLayer := (.leaf (sunMask% ["8z2105/4z1226/4z2138/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0430 : QuadLayer := (.node layer1x2Part0428 layer1x2Part0429)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0431 : QuadLayer := (.leaf (sunMask%
    ["8z4270/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0432 : QuadLayer := (.leaf (sunMask%
    ["8z1280/2z1145/1z311/8z2107/10001800000001z33/1z855/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0433 : QuadLayer := (.node layer1x2Part0431 layer1x2Part0432)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0434 : QuadLayer := (.node layer1x2Part0430 layer1x2Part0433)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0435 : QuadLayer := (.leaf (sunMask%
    ["8001z1472/4z1207/1z870/2z2221/2z996/8z218/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0436 : QuadLayer := (.leaf (sunMask% ["4z1838/8z3731/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0437 : QuadLayer := (.node layer1x2Part0435 layer1x2Part0436)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0438 : QuadLayer := (.leaf (sunMask%
    ["8z1278/8z179/2z1691/4z2845/40004z449/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0439 : QuadLayer := (.leaf certificateQuadLayers1Mask488)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0440 : QuadLayer := (.node layer1x2Part0438 layer1x2Part0439)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0441 : QuadLayer := (.node layer1x2Part0437 layer1x2Part0440)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0442 : QuadLayer := (.node layer1x2Part0434 layer1x2Part0441)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0443 : QuadLayer := (.node layer1x2Part0427 layer1x2Part0442)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0444 : QuadLayer := (.node layer1x2Part0412 layer1x2Part0443)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0445 : QuadLayer := (.leaf certificateQuadLayers1Mask489)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0446 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0447 : QuadLayer := (.node layer1x2Part0445 layer1x2Part0446)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0448 : QuadLayer := (.leaf (sunMask%
    ["1z1097/2z569/2z2165/8z2825/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0449 : QuadLayer := (.leaf (sunMask% ["4z1212/2z1733/1z751/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0450 : QuadLayer := (.node layer1x2Part0448 layer1x2Part0449)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0451 : QuadLayer := (.node layer1x2Part0447 layer1x2Part0450)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0452 : QuadLayer := (.leaf (sunMask%
    ["1z1951/8z484/4z887/1z3400/2z294/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0453 : QuadLayer := (.leaf (sunMask%
    ["4z4702/2z167/8z174/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0454 : QuadLayer := (.node layer1x2Part0452 layer1x2Part0453)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0455 : QuadLayer := (.leaf (sunMask%
    ["8z18/2z179/1z222/4z262/8z3078/8z899/24z325/8z490/8z179/4z1059/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0456 : QuadLayer := (.leaf (sunMask%
    ["4z1810/8z78/2z445/2z541/1z721/8z1221/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0457 : QuadLayer := (.node layer1x2Part0455 layer1x2Part0456)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0458 : QuadLayer := (.node layer1x2Part0454 layer1x2Part0457)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0459 : QuadLayer := (.node layer1x2Part0451 layer1x2Part0458)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0460 : QuadLayer := (.leaf (sunMask%
    ["1z5741/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0461 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0462 : QuadLayer := (.node layer1x2Part0460 layer1x2Part0461)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0463 : QuadLayer := (.leaf certificateQuadLayers1Mask490)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0464 : QuadLayer := (.leaf (sunMask%
    ["8z1677/4z2849/8z927/2z293/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0465 : QuadLayer := (.node layer1x2Part0463 layer1x2Part0464)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0466 : QuadLayer := (.node layer1x2Part0462 layer1x2Part0465)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0467 : QuadLayer := (.leaf (sunMask% ["4z2426/1z1991/4z2316/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0468 : QuadLayer := (.leaf certificateQuadLayers1Mask491)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0469 : QuadLayer := (.node layer1x2Part0467 layer1x2Part0468)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0470 : QuadLayer := (.leaf (sunMask%
    ["4z1897/1z94/1z597/1z1451/4z542/1z1773/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0471 : QuadLayer := (.leaf (sunMask% ["8z4108/4z2022/2z293/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0472 : QuadLayer := (.node layer1x2Part0470 layer1x2Part0471)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0473 : QuadLayer := (.node layer1x2Part0469 layer1x2Part0472)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0474 : QuadLayer := (.node layer1x2Part0466 layer1x2Part0473)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0475 : QuadLayer := (.node layer1x2Part0459 layer1x2Part0474)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0476 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0477 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0478 : QuadLayer := (.node layer1x2Part0476 layer1x2Part0477)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0479 : QuadLayer := (.leaf (sunMask%
    ["200008z89/1z2800/2z4272/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0480 : QuadLayer := (.leaf (sunMask%
    ["21z188/49z36/8z118/8z4162/4z2469/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0481 : QuadLayer := (.node layer1x2Part0479 layer1x2Part0480)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0482 : QuadLayer := (.node layer1x2Part0478 layer1x2Part0481)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0483 : QuadLayer := (.leaf certificateQuadLayers1Mask492)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0484 : QuadLayer := (.leaf (sunMask%
    ["8z1782/2z2965/1z120/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0485 : QuadLayer := (.node layer1x2Part0483 layer1x2Part0484)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0486 : QuadLayer := (.leaf (sunMask%
    ["8z89/1z2568/4z2339/4z1898/4z265/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0487 : QuadLayer := (.leaf (sunMask%
    ["1z964/8z1354/1z151/8z368/4z60/2z47/8z2426/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0488 : QuadLayer := (.node layer1x2Part0486 layer1x2Part0487)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0489 : QuadLayer := (.node layer1x2Part0485 layer1x2Part0488)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0490 : QuadLayer := (.node layer1x2Part0482 layer1x2Part0489)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0491 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0492 : QuadLayer := (.leaf (sunMask% ["4z774/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0493 : QuadLayer := (.node layer1x2Part0491 layer1x2Part0492)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0494 : QuadLayer := (.leaf (sunMask% ["4z251/1z522/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0495 : QuadLayer := (.leaf (sunMask%
    ["4z2868/8z45/2z381/10000000001z1092/2z2711/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0496 : QuadLayer := (.node layer1x2Part0494 layer1x2Part0495)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0497 : QuadLayer := (.node layer1x2Part0493 layer1x2Part0496)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0498 : QuadLayer := (.leaf certificateQuadLayers1Mask493)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0499 : QuadLayer := (.leaf (sunMask% ["2z206/2z2715/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0500 : QuadLayer := (.node layer1x2Part0498 layer1x2Part0499)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0501 : QuadLayer := (.leaf (sunMask%
    ["1z82/8z11/1z117/8z96/200001000000008z31/2z641/4z1446/2z349/4z276/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0502 : QuadLayer := (.leaf (sunMask%
    ["8z1749/8z975/2z719/20000008z674/1z2033/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0503 : QuadLayer := (.node layer1x2Part0501 layer1x2Part0502)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0504 : QuadLayer := (.node layer1x2Part0500 layer1x2Part0503)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0505 : QuadLayer := (.node layer1x2Part0497 layer1x2Part0504)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0506 : QuadLayer := (.node layer1x2Part0490 layer1x2Part0505)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0507 : QuadLayer := (.node layer1x2Part0475 layer1x2Part0506)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0508 : QuadLayer := (.node layer1x2Part0444 layer1x2Part0507)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0509 : QuadLayer := (.node layer1x2Part0381 layer1x2Part0508)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0510 : QuadLayer := (.node layer1x2Part0254 layer1x2Part0509)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0511 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0512 : QuadLayer := (.leaf (sunMask% ["4z774/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0513 : QuadLayer := (.node layer1x2Part0511 layer1x2Part0512)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0514 : QuadLayer := (.leaf (sunMask%
    ["4z1389/4z774/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0515 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0516 : QuadLayer := (.node layer1x2Part0514 layer1x2Part0515)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0517 : QuadLayer := (.node layer1x2Part0513 layer1x2Part0516)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0518 : QuadLayer := (.leaf (sunMask%
    ["1z664/1z22/1z146/2z19/2z491/4z1771/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0519 : QuadLayer := (.leaf (sunMask%
    ["1000000008z462/1z698/1z18/1z470/1z3252/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0520 : QuadLayer := (.node layer1x2Part0518 layer1x2Part0519)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0521 : QuadLayer := (.leaf (sunMask% ["1z1769/1z522/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0522 : QuadLayer := (.leaf (sunMask% ["1z1392/2z1663/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0523 : QuadLayer := (.node layer1x2Part0521 layer1x2Part0522)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0524 : QuadLayer := (.node layer1x2Part0520 layer1x2Part0523)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0525 : QuadLayer := (.node layer1x2Part0517 layer1x2Part0524)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0526 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0527 : QuadLayer := (.leaf (sunMask%
    ["1z425/4z4345/2z1519/2z22/1z366/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0528 : QuadLayer := (.node layer1x2Part0526 layer1x2Part0527)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0529 : QuadLayer := (.leaf (sunMask%
    ["1z684/208z11/1z175/2z2833/2z971/2z943/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0530 : QuadLayer := (.leaf (sunMask%
    ["2z29/800008z151/1502z16/2z11/1z57/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0531 : QuadLayer := (.node layer1x2Part0529 layer1x2Part0530)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0532 : QuadLayer := (.node layer1x2Part0528 layer1x2Part0531)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0533 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0534 : QuadLayer := (.leaf (sunMask%
    ["2z2301/4z225/4z46/110008z2367/4z693/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0535 : QuadLayer := (.node layer1x2Part0533 layer1x2Part0534)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0536 : QuadLayer := (.leaf (sunMask%
    ["2z1252/8z2571/2z2897/8z107/1z331/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0537 : QuadLayer := (.leaf (sunMask%
    ["8z13/8z10/2z14/84001802z14/2z201/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0538 : QuadLayer := (.node layer1x2Part0536 layer1x2Part0537)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0539 : QuadLayer := (.node layer1x2Part0535 layer1x2Part0538)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0540 : QuadLayer := (.node layer1x2Part0532 layer1x2Part0539)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0541 : QuadLayer := (.node layer1x2Part0525 layer1x2Part0540)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0542 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0543 : QuadLayer := (.leaf (sunMask% ["4z4632/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0544 : QuadLayer := (.node layer1x2Part0542 layer1x2Part0543)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0545 : QuadLayer := (.leaf (sunMask% ["2z1915/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0546 : QuadLayer := (.leaf (sunMask%
    ["2z5605/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0547 : QuadLayer := (.node layer1x2Part0545 layer1x2Part0546)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0548 : QuadLayer := (.node layer1x2Part0544 layer1x2Part0547)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0549 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0550 : QuadLayer := (.leaf (sunMask% ["4z3339/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0551 : QuadLayer := (.node layer1x2Part0549 layer1x2Part0550)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0552 : QuadLayer := (.leaf (sunMask% ["2z2895/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0553 : QuadLayer := (.leaf (sunMask% ["2z5605/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0554 : QuadLayer := (.node layer1x2Part0552 layer1x2Part0553)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0555 : QuadLayer := (.node layer1x2Part0551 layer1x2Part0554)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0556 : QuadLayer := (.node layer1x2Part0548 layer1x2Part0555)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0557 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0558 : QuadLayer := (.leaf (sunMask% ["2z5651/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0559 : QuadLayer := (.node layer1x2Part0557 layer1x2Part0558)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0560 : QuadLayer := (.leaf (sunMask% ["2z2755/2z2895/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0561 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0562 : QuadLayer := (.node layer1x2Part0560 layer1x2Part0561)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0563 : QuadLayer := (.node layer1x2Part0559 layer1x2Part0562)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0564 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0565 : QuadLayer := (.leaf (sunMask% ["2z1018/4z4632/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0566 : QuadLayer := (.node layer1x2Part0564 layer1x2Part0565)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0567 : QuadLayer := (.leaf (sunMask%
    ["2z5651/"]))
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0568 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0569 : QuadLayer := (.node layer1x2Part0567 layer1x2Part0568)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0570 : QuadLayer := (.node layer1x2Part0566 layer1x2Part0569)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0571 : QuadLayer := (.node layer1x2Part0563 layer1x2Part0570)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0572 : QuadLayer := (.node layer1x2Part0556 layer1x2Part0571)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0573 : QuadLayer := (.node layer1x2Part0541 layer1x2Part0572)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0575 : QuadLayer := (.node layer1x2Part0573 layer1x2Part0574)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0577 : QuadLayer := (.node layer1x2Part0575 layer1x2Part0576)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0579 : QuadLayer := (.node layer1x2Part0577 layer1x2Part0578)
/-- Generated certificate helper. -/
noncomputable def layer1x2Part0580 : QuadLayer := (.node layer1x2Part0510 layer1x2Part0579)

/-- Generated certificate root. -/
noncomputable def L2 : QuadLayer := layer1x2Part0580

end Sun273568.Quad.Prune1
