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
noncomputable def layer1_2_part_0000 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0001 : QuadLayer := (.leaf (sunMask%
    ["1z5475/40000001z100/2z823/1z226/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0002 : QuadLayer := (.node layer1_2_part_0000 layer1_2_part_0001)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0003 : QuadLayer := (.leaf (sunMask% ["4z1544/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0004 : QuadLayer := (.leaf (sunMask% ["8z3840/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0005 : QuadLayer := (.node layer1_2_part_0003 layer1_2_part_0004)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0006 : QuadLayer := (.node layer1_2_part_0002 layer1_2_part_0005)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0007 : QuadLayer := (.leaf (sunMask% ["8z1451/az4001/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0008 : QuadLayer := (.leaf (sunMask% ["1z421/2z387/1z4668/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0009 : QuadLayer := (.node layer1_2_part_0007 layer1_2_part_0008)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0010 : QuadLayer := (.leaf (sunMask% ["8z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0011 : QuadLayer := (.leaf (sunMask%
    ["8z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0012 : QuadLayer := (.node layer1_2_part_0010 layer1_2_part_0011)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0013 : QuadLayer := (.node layer1_2_part_0009 layer1_2_part_0012)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0014 : QuadLayer := (.node layer1_2_part_0006 layer1_2_part_0013)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0015 : QuadLayer := (.leaf (sunMask% ["8z4602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0016 : QuadLayer := (.leaf (sunMask%
    ["8z4602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0017 : QuadLayer := (.node layer1_2_part_0015 layer1_2_part_0016)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0018 : QuadLayer := (.leaf (sunMask% ["1z2182/1z461/8z1447/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0019 : QuadLayer := (.leaf (sunMask%
    ["8z2351/az2385/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0020 : QuadLayer := (.node layer1_2_part_0018 layer1_2_part_0019)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0021 : QuadLayer := (.node layer1_2_part_0017 layer1_2_part_0020)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0022 : QuadLayer := (.leaf (sunMask% ["2z2221/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0023 : QuadLayer := (.leaf (sunMask%
    ["4z5339/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0024 : QuadLayer := (.node layer1_2_part_0022 layer1_2_part_0023)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0025 : QuadLayer := (.leaf (sunMask%
    ["1z6117/2z70/1z12/2z212/4z88/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0026 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0027 : QuadLayer := (.node layer1_2_part_0025 layer1_2_part_0026)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0028 : QuadLayer := (.node layer1_2_part_0024 layer1_2_part_0027)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0029 : QuadLayer := (.node layer1_2_part_0021 layer1_2_part_0028)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0030 : QuadLayer := (.node layer1_2_part_0014 layer1_2_part_0029)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0031 : QuadLayer := (.leaf (sunMask% ["8z4602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0032 : QuadLayer := (.leaf (sunMask% ["8z4602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0033 : QuadLayer := (.node layer1_2_part_0031 layer1_2_part_0032)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0034 : QuadLayer := (.leaf (sunMask% ["8z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0035 : QuadLayer := (.leaf (sunMask% ["8z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0036 : QuadLayer := (.node layer1_2_part_0034 layer1_2_part_0035)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0037 : QuadLayer := (.node layer1_2_part_0033 layer1_2_part_0036)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0038 : QuadLayer := (.leaf (sunMask%
    ["8z669/4z284/5z496/2z929/2z282/1z901/1z1886/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0039 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0040 : QuadLayer := (.node layer1_2_part_0038 layer1_2_part_0039)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0041 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0042 : QuadLayer := (.leaf (sunMask%
    ["8z138/1z58/8z368/4z1186/4z795/8z628/5z1756/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0043 : QuadLayer := (.node layer1_2_part_0041 layer1_2_part_0042)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0044 : QuadLayer := (.node layer1_2_part_0040 layer1_2_part_0043)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0045 : QuadLayer := (.node layer1_2_part_0037 layer1_2_part_0044)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0046 : QuadLayer := (.leaf (sunMask% ["2z3009/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0047 : QuadLayer := (.leaf (sunMask%
    ["2z1153/2z141/88z2420/2z428/8z34/4z99/8z206/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0048 : QuadLayer := (.node layer1_2_part_0046 layer1_2_part_0047)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0049 : QuadLayer := (.leaf certificateQuadLayers1Mask474)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0050 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0051 : QuadLayer := (.node layer1_2_part_0049 layer1_2_part_0050)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0052 : QuadLayer := (.node layer1_2_part_0048 layer1_2_part_0051)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0053 : QuadLayer := (.leaf (sunMask% ["4z4832/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0054 : QuadLayer := (.leaf certificateQuadLayers1Mask475)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0055 : QuadLayer := (.node layer1_2_part_0053 layer1_2_part_0054)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0056 : QuadLayer := (.leaf (sunMask%
    ["2z837/2z188/12z1233/1z123/4z66/2z214/4z82/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0057 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0058 : QuadLayer := (.node layer1_2_part_0056 layer1_2_part_0057)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0059 : QuadLayer := (.node layer1_2_part_0055 layer1_2_part_0058)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0060 : QuadLayer := (.node layer1_2_part_0052 layer1_2_part_0059)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0061 : QuadLayer := (.node layer1_2_part_0045 layer1_2_part_0060)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0062 : QuadLayer := (.node layer1_2_part_0030 layer1_2_part_0061)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0063 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0064 : QuadLayer := (.leaf (sunMask%
    ["8z189/9z1259/2z2064/8z10/1z273/1z634/1z229/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0065 : QuadLayer := (.node layer1_2_part_0063 layer1_2_part_0064)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0066 : QuadLayer := (.leaf certificateQuadLayers1Mask476)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0067 : QuadLayer := (.leaf (sunMask% ["4z4171/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0068 : QuadLayer := (.node layer1_2_part_0066 layer1_2_part_0067)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0069 : QuadLayer := (.node layer1_2_part_0065 layer1_2_part_0068)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0070 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0071 : QuadLayer := (.leaf certificateQuadLayers1Mask477)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0072 : QuadLayer := (.node layer1_2_part_0070 layer1_2_part_0071)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0073 : QuadLayer := (.leaf (sunMask%
    ["8z236/22z988/8z564/4z59/2z523/8z505/2z75/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0074 : QuadLayer := (.leaf (sunMask% ["2z5585/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0075 : QuadLayer := (.node layer1_2_part_0073 layer1_2_part_0074)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0076 : QuadLayer := (.node layer1_2_part_0072 layer1_2_part_0075)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0077 : QuadLayer := (.node layer1_2_part_0069 layer1_2_part_0076)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0078 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0079 : QuadLayer := (.leaf (sunMask%
    ["2z1103/4z142/2z46/48z435/1z494/4z227/4z895/1z535/4z602/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0080 : QuadLayer := (.node layer1_2_part_0078 layer1_2_part_0079)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0081 : QuadLayer := (.leaf (sunMask%
    ["4z796/1z658/2z230/4z188/24z46/8z939/8z924/1z440/4z364/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0082 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0083 : QuadLayer := (.node layer1_2_part_0081 layer1_2_part_0082)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0084 : QuadLayer := (.node layer1_2_part_0080 layer1_2_part_0083)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0085 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0086 : QuadLayer := (.leaf (sunMask%
    ["4z439/4z93/44z140/1z1120/2z299/1z1149/2z1263/2z193/4z306/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0087 : QuadLayer := (.node layer1_2_part_0085 layer1_2_part_0086)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0088 : QuadLayer := (.leaf (sunMask%
    ["4z1016/4z649/2z744/4z142/1z141/44z226/4z326/4z288/8z876/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0089 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0090 : QuadLayer := (.node layer1_2_part_0088 layer1_2_part_0089)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0091 : QuadLayer := (.node layer1_2_part_0087 layer1_2_part_0090)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0092 : QuadLayer := (.node layer1_2_part_0084 layer1_2_part_0091)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0093 : QuadLayer := (.node layer1_2_part_0077 layer1_2_part_0092)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0094 : QuadLayer := (.leaf (sunMask%
    ["1z28/1z47/4z20/2z287/4z85/2z775/1z3966/1z1203/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0095 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0096 : QuadLayer := (.node layer1_2_part_0094 layer1_2_part_0095)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0097 : QuadLayer := (.leaf (sunMask%
    ["8z4875/24z30/1z1438/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0098 : QuadLayer := (.leaf (sunMask%
    ["1z17/4z12/2408z58/8z80/1z4182/4z142/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0099 : QuadLayer := (.node layer1_2_part_0097 layer1_2_part_0098)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0100 : QuadLayer := (.node layer1_2_part_0096 layer1_2_part_0099)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0101 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0102 : QuadLayer := (.leaf (sunMask%
    ["8z653/1z3802/8z375/8z778/8z1227/10000000002z177/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0103 : QuadLayer := (.node layer1_2_part_0101 layer1_2_part_0102)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0104 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0105 : QuadLayer := (.leaf (sunMask%
    ["8z505/8z785/2z1167/1z1193/4z3027/1004z166/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0106 : QuadLayer := (.node layer1_2_part_0104 layer1_2_part_0105)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0107 : QuadLayer := (.node layer1_2_part_0103 layer1_2_part_0106)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0108 : QuadLayer := (.node layer1_2_part_0100 layer1_2_part_0107)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0109 : QuadLayer := (.leaf (sunMask%
    ["108z22/1z3620/2z1939/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0110 : QuadLayer := (.leaf (sunMask% ["8z7027/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0111 : QuadLayer := (.node layer1_2_part_0109 layer1_2_part_0110)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0112 : QuadLayer := (.leaf (sunMask%
    ["4z2682/24z38/4z2569/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0113 : QuadLayer := (.leaf (sunMask% ["8z6345/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0114 : QuadLayer := (.node layer1_2_part_0112 layer1_2_part_0113)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0115 : QuadLayer := (.node layer1_2_part_0111 layer1_2_part_0114)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0116 : QuadLayer := (.leaf (sunMask%
    ["2z2583/81z19/8z4424/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0117 : QuadLayer := (.leaf (sunMask%
    ["1z74/4z40/40000002z18/142z1183/2z149/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0118 : QuadLayer := (.node layer1_2_part_0116 layer1_2_part_0117)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0119 : QuadLayer := (.leaf (sunMask%
    ["2z28/4z94/1z18/8z69/1z99/2z4974/8z769/2z959/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0120 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0121 : QuadLayer := (.node layer1_2_part_0119 layer1_2_part_0120)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0122 : QuadLayer := (.node layer1_2_part_0118 layer1_2_part_0121)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0123 : QuadLayer := (.node layer1_2_part_0115 layer1_2_part_0122)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0124 : QuadLayer := (.node layer1_2_part_0108 layer1_2_part_0123)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0125 : QuadLayer := (.node layer1_2_part_0093 layer1_2_part_0124)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0126 : QuadLayer := (.node layer1_2_part_0062 layer1_2_part_0125)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0127 : QuadLayer := (.leaf (sunMask% ["2z1428/2z39/1z5560/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0128 : QuadLayer := (.leaf (sunMask%
    ["4z379/4z16/2z1406/4z49/20400000000041z3756/8z1575/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0129 : QuadLayer := (.node layer1_2_part_0127 layer1_2_part_0128)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0130 : QuadLayer := (.leaf (sunMask%
    ["2z718/4z841/4z2306/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0131 : QuadLayer := (.leaf (sunMask%
    ["8z897/1z814/2z110/1z1159/2z472/1z2767/2z626/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0132 : QuadLayer := (.node layer1_2_part_0130 layer1_2_part_0131)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0133 : QuadLayer := (.node layer1_2_part_0129 layer1_2_part_0132)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0134 : QuadLayer := (.leaf (sunMask%
    ["4z526/4z356/8z2295/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0135 : QuadLayer := (.leaf (sunMask%
    ["8z427/1z3720/4z141/8z637/8z149/1z712/1z1009/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0136 : QuadLayer := (.node layer1_2_part_0134 layer1_2_part_0135)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0137 : QuadLayer := (.leaf (sunMask%
    ["8z3753/8z22/4z2569/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0138 : QuadLayer := (.leaf (sunMask%
    ["4z189/4z28/4z1158/1z125/1z2683/48z18/200000008z1955/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0139 : QuadLayer := (.node layer1_2_part_0137 layer1_2_part_0138)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0140 : QuadLayer := (.node layer1_2_part_0136 layer1_2_part_0139)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0141 : QuadLayer := (.node layer1_2_part_0133 layer1_2_part_0140)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0142 : QuadLayer := (.leaf (sunMask%
    ["4z229/2z101/1z259/8z371/8z80/4z13/8z4565/4z729/8z81/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0143 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0144 : QuadLayer := (.node layer1_2_part_0142 layer1_2_part_0143)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0145 : QuadLayer := (.leaf certificateQuadLayers1Mask478)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0146 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0147 : QuadLayer := (.node layer1_2_part_0145 layer1_2_part_0146)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0148 : QuadLayer := (.node layer1_2_part_0144 layer1_2_part_0147)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0149 : QuadLayer := (.leaf (sunMask%
    ["4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0150 : QuadLayer := (.leaf (sunMask% ["1z4806/4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0151 : QuadLayer := (.node layer1_2_part_0149 layer1_2_part_0150)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0152 : QuadLayer := (.leaf (sunMask%
    ["2z32/8z109/8z563/8z2618/1z68/100020102z92/4z1158/2z583/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0153 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0154 : QuadLayer := (.node layer1_2_part_0152 layer1_2_part_0153)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0155 : QuadLayer := (.node layer1_2_part_0151 layer1_2_part_0154)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0156 : QuadLayer := (.node layer1_2_part_0148 layer1_2_part_0155)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0157 : QuadLayer := (.node layer1_2_part_0141 layer1_2_part_0156)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0158 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0159 : QuadLayer := (.leaf (sunMask% ["1z160/8z5704/8z57/1z303/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0160 : QuadLayer := (.node layer1_2_part_0158 layer1_2_part_0159)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0161 : QuadLayer := (.leaf (sunMask%
    ["1z1320/1z241/1102z11/4z10/2z29/2z130/4z1238/8z412/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0162 : QuadLayer := (.leaf (sunMask%
    ["4z5765/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0163 : QuadLayer := (.node layer1_2_part_0161 layer1_2_part_0162)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0164 : QuadLayer := (.node layer1_2_part_0160 layer1_2_part_0163)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0165 : QuadLayer := (.leaf (sunMask% ["4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0166 : QuadLayer := (.leaf (sunMask% ["4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0167 : QuadLayer := (.node layer1_2_part_0165 layer1_2_part_0166)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0168 : QuadLayer := (.leaf (sunMask%
    ["8z229/2z1457/1z1563/10002z1833/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0169 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0170 : QuadLayer := (.node layer1_2_part_0168 layer1_2_part_0169)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0171 : QuadLayer := (.node layer1_2_part_0167 layer1_2_part_0170)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0172 : QuadLayer := (.node layer1_2_part_0164 layer1_2_part_0171)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0173 : QuadLayer := (.leaf (sunMask% ["8z5761/48z81/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0174 : QuadLayer := (.leaf (sunMask% ["8z41/1z2598/8z266/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0175 : QuadLayer := (.node layer1_2_part_0173 layer1_2_part_0174)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0176 : QuadLayer := (.leaf (sunMask%
    ["4z1051/2z695/2z189/100020000000004z1687/4z135/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0177 : QuadLayer := (.leaf (sunMask%
    ["108z1351/4z1495/2z538/4z864/1z134/4z2109/1z620/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0178 : QuadLayer := (.node layer1_2_part_0176 layer1_2_part_0177)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0179 : QuadLayer := (.node layer1_2_part_0175 layer1_2_part_0178)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0180 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0181 : QuadLayer := (.leaf (sunMask% ["8z7239/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0182 : QuadLayer := (.node layer1_2_part_0180 layer1_2_part_0181)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0183 : QuadLayer := (.leaf (sunMask%
    ["102z1715/2z1885/1000001z18/2z166/4z1048/1z10/4z591/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0184 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0185 : QuadLayer := (.node layer1_2_part_0183 layer1_2_part_0184)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0186 : QuadLayer := (.node layer1_2_part_0182 layer1_2_part_0185)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0187 : QuadLayer := (.node layer1_2_part_0179 layer1_2_part_0186)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0188 : QuadLayer := (.node layer1_2_part_0172 layer1_2_part_0187)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0189 : QuadLayer := (.node layer1_2_part_0157 layer1_2_part_0188)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0190 : QuadLayer := (.leaf (sunMask%
    ["1z980/8z678/1z555/8z2132/8z2442/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0191 : QuadLayer := (.leaf (sunMask%
    ["1z94/1z243/2z1748/8z54/1z1341/2z1018/1z26/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0192 : QuadLayer := (.node layer1_2_part_0190 layer1_2_part_0191)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0193 : QuadLayer := (.leaf (sunMask% ["2z174/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0194 : QuadLayer := (.leaf (sunMask% ["1z1677/2z3562/4z1491/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0195 : QuadLayer := (.node layer1_2_part_0193 layer1_2_part_0194)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0196 : QuadLayer := (.node layer1_2_part_0192 layer1_2_part_0195)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0197 : QuadLayer := (.leaf (sunMask%
    ["4z12/8z2977/1z3654/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0198 : QuadLayer := (.leaf (sunMask% ["1z7037/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0199 : QuadLayer := (.node layer1_2_part_0197 layer1_2_part_0198)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0200 : QuadLayer := (.leaf (sunMask%
    ["1z7037/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0201 : QuadLayer := (.leaf (sunMask% ["2z3246/2z2240/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0202 : QuadLayer := (.node layer1_2_part_0200 layer1_2_part_0201)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0203 : QuadLayer := (.node layer1_2_part_0199 layer1_2_part_0202)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0204 : QuadLayer := (.node layer1_2_part_0196 layer1_2_part_0203)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0205 : QuadLayer := (.leaf (sunMask%
    ["2080000000008z433/1z3018/4z635/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0206 : QuadLayer := (.leaf (sunMask% ["8z4098/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0207 : QuadLayer := (.node layer1_2_part_0205 layer1_2_part_0206)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0208 : QuadLayer := (.leaf (sunMask%
    ["4z411/10080001z3467/8z451/2z174/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0209 : QuadLayer := (.leaf certificateQuadLayers1Mask479)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0210 : QuadLayer := (.node layer1_2_part_0208 layer1_2_part_0209)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0211 : QuadLayer := (.node layer1_2_part_0207 layer1_2_part_0210)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0212 : QuadLayer := (.leaf (sunMask%
    ["4z102/8z598/8z555/1z4205/8z1271/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0213 : QuadLayer := (.leaf (sunMask%
    ["1z2821/2z4215/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0214 : QuadLayer := (.node layer1_2_part_0212 layer1_2_part_0213)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0215 : QuadLayer := (.leaf (sunMask% ["1z6220/4z816/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0216 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0217 : QuadLayer := (.node layer1_2_part_0215 layer1_2_part_0216)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0218 : QuadLayer := (.node layer1_2_part_0214 layer1_2_part_0217)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0219 : QuadLayer := (.node layer1_2_part_0211 layer1_2_part_0218)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0220 : QuadLayer := (.node layer1_2_part_0204 layer1_2_part_0219)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0221 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0222 : QuadLayer := (.leaf (sunMask% ["2z4552/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0223 : QuadLayer := (.node layer1_2_part_0221 layer1_2_part_0222)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0224 : QuadLayer := (.leaf (sunMask%
    ["4z816/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0225 : QuadLayer := (.leaf (sunMask% ["2z5784/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0226 : QuadLayer := (.node layer1_2_part_0224 layer1_2_part_0225)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0227 : QuadLayer := (.node layer1_2_part_0223 layer1_2_part_0226)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0228 : QuadLayer := (.leaf (sunMask%
    ["2z1543/2z1482/4z250/1z33/400100000008z47/8z1779/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0229 : QuadLayer := (.leaf (sunMask%
    ["2z475/1z491/4z2117/4z1129/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0230 : QuadLayer := (.node layer1_2_part_0228 layer1_2_part_0229)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0231 : QuadLayer := (.leaf (sunMask%
    ["8z1544/1z1537/4z272/1z190/1z1225/4z191/1z437/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0232 : QuadLayer := (.leaf (sunMask%
    ["4z476/1z2836/4z993/4z116/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0233 : QuadLayer := (.node layer1_2_part_0231 layer1_2_part_0232)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0234 : QuadLayer := (.node layer1_2_part_0230 layer1_2_part_0233)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0235 : QuadLayer := (.node layer1_2_part_0227 layer1_2_part_0234)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0236 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0237 : QuadLayer := (.leaf (sunMask%
    ["8z3673/1z31/82z767/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0238 : QuadLayer := (.node layer1_2_part_0236 layer1_2_part_0237)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0239 : QuadLayer := (.leaf (sunMask% ["1z1994/1z1980/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0240 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0241 : QuadLayer := (.node layer1_2_part_0239 layer1_2_part_0240)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0242 : QuadLayer := (.node layer1_2_part_0238 layer1_2_part_0241)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0243 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0244 : QuadLayer := (.leaf (sunMask% ["2z1852/8z3441/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0245 : QuadLayer := (.node layer1_2_part_0243 layer1_2_part_0244)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0246 : QuadLayer := (.leaf (sunMask%
    ["2z2217/4z18/3z483/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0247 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0248 : QuadLayer := (.node layer1_2_part_0246 layer1_2_part_0247)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0249 : QuadLayer := (.node layer1_2_part_0245 layer1_2_part_0248)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0250 : QuadLayer := (.node layer1_2_part_0242 layer1_2_part_0249)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0251 : QuadLayer := (.node layer1_2_part_0235 layer1_2_part_0250)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0252 : QuadLayer := (.node layer1_2_part_0220 layer1_2_part_0251)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0253 : QuadLayer := (.node layer1_2_part_0189 layer1_2_part_0252)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0254 : QuadLayer := (.node layer1_2_part_0126 layer1_2_part_0253)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0255 : QuadLayer := (.leaf (sunMask%
    ["4000040000002000000002z5241/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0256 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0257 : QuadLayer := (.node layer1_2_part_0255 layer1_2_part_0256)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0258 : QuadLayer := (.leaf (sunMask%
    ["1z1159/2z2311/84z502/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0259 : QuadLayer := (.leaf (sunMask% ["8z1992/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0260 : QuadLayer := (.node layer1_2_part_0258 layer1_2_part_0259)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0261 : QuadLayer := (.node layer1_2_part_0257 layer1_2_part_0260)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0262 : QuadLayer := (.leaf (sunMask%
    ["9z23/800001z4006/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0263 : QuadLayer := (.leaf (sunMask% ["2z771/2z3721/5z800/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0264 : QuadLayer := (.node layer1_2_part_0262 layer1_2_part_0263)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0265 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0266 : QuadLayer := (.leaf (sunMask% ["1z3445/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0267 : QuadLayer := (.node layer1_2_part_0265 layer1_2_part_0266)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0268 : QuadLayer := (.node layer1_2_part_0264 layer1_2_part_0267)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0269 : QuadLayer := (.node layer1_2_part_0261 layer1_2_part_0268)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0270 : QuadLayer := (.leaf (sunMask% ["2z4878/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0271 : QuadLayer := (.leaf (sunMask% ["4z7047/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0272 : QuadLayer := (.node layer1_2_part_0270 layer1_2_part_0271)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0273 : QuadLayer := (.leaf (sunMask% ["2z1742/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0274 : QuadLayer := (.leaf (sunMask%
    ["4z3994/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0275 : QuadLayer := (.node layer1_2_part_0273 layer1_2_part_0274)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0276 : QuadLayer := (.node layer1_2_part_0272 layer1_2_part_0275)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0277 : QuadLayer := (.leaf (sunMask% ["2z4878/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0278 : QuadLayer := (.leaf (sunMask% ["4z3204/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0279 : QuadLayer := (.node layer1_2_part_0277 layer1_2_part_0278)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0280 : QuadLayer := (.leaf (sunMask% ["8z6161/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0281 : QuadLayer := (.leaf (sunMask% ["4z5229/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0282 : QuadLayer := (.node layer1_2_part_0280 layer1_2_part_0281)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0283 : QuadLayer := (.node layer1_2_part_0279 layer1_2_part_0282)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0284 : QuadLayer := (.node layer1_2_part_0276 layer1_2_part_0283)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0285 : QuadLayer := (.node layer1_2_part_0269 layer1_2_part_0284)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0286 : QuadLayer := (.leaf (sunMask% ["2z1018/4z2350/1z3195/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0287 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0288 : QuadLayer := (.node layer1_2_part_0286 layer1_2_part_0287)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0289 : QuadLayer := (.leaf certificateQuadLayers1Mask480)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0290 : QuadLayer := (.leaf (sunMask% ["1z1702/1z2571/1z1056/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0291 : QuadLayer := (.node layer1_2_part_0289 layer1_2_part_0290)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0292 : QuadLayer := (.node layer1_2_part_0288 layer1_2_part_0291)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0293 : QuadLayer := (.leaf (sunMask% ["8z2002/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0294 : QuadLayer := (.leaf (sunMask% ["82z1449/8z1712/1z250/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0295 : QuadLayer := (.node layer1_2_part_0293 layer1_2_part_0294)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0296 : QuadLayer := (.leaf (sunMask% ["1z5190/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0297 : QuadLayer := (.leaf (sunMask% ["1z2838/44z2435/2z55/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0298 : QuadLayer := (.node layer1_2_part_0296 layer1_2_part_0297)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0299 : QuadLayer := (.node layer1_2_part_0295 layer1_2_part_0298)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0300 : QuadLayer := (.node layer1_2_part_0292 layer1_2_part_0299)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0301 : QuadLayer := (.leaf (sunMask%
    ["2z3324/2z222/8z1992/2z119/1z676/4z104/2z517/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0302 : QuadLayer := (.leaf (sunMask%
    ["4z3198/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0303 : QuadLayer := (.node layer1_2_part_0301 layer1_2_part_0302)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0304 : QuadLayer := (.leaf (sunMask%
    ["1z1898/2z760/1z1153/1z1329/4z163/2z301/4z696/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0305 : QuadLayer := (.leaf (sunMask% ["1z2201/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0306 : QuadLayer := (.node layer1_2_part_0304 layer1_2_part_0305)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0307 : QuadLayer := (.node layer1_2_part_0303 layer1_2_part_0306)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0308 : QuadLayer := (.leaf certificateQuadLayers1Mask481)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0309 : QuadLayer := (.leaf (sunMask% ["1z1676/8z1424/8z538/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0310 : QuadLayer := (.node layer1_2_part_0308 layer1_2_part_0309)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0311 : QuadLayer := (.leaf (sunMask% ["4z1651/2z1964/8z2192/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0312 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0313 : QuadLayer := (.node layer1_2_part_0311 layer1_2_part_0312)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0314 : QuadLayer := (.node layer1_2_part_0310 layer1_2_part_0313)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0315 : QuadLayer := (.node layer1_2_part_0307 layer1_2_part_0314)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0316 : QuadLayer := (.node layer1_2_part_0300 layer1_2_part_0315)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0317 : QuadLayer := (.node layer1_2_part_0285 layer1_2_part_0316)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0318 : QuadLayer := (.leaf (sunMask%
    ["2z64/4z2856/3z332/4z996/2z134/1z943/1z1234/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0319 : QuadLayer := (.leaf (sunMask%
    ["4z1187/4z1057/200028z2246/4z1167/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0320 : QuadLayer := (.node layer1_2_part_0318 layer1_2_part_0319)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0321 : QuadLayer := (.leaf (sunMask% ["4z696/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0322 : QuadLayer := (.leaf (sunMask% ["1z3346/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0323 : QuadLayer := (.node layer1_2_part_0321 layer1_2_part_0322)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0324 : QuadLayer := (.node layer1_2_part_0320 layer1_2_part_0323)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0325 : QuadLayer := (.leaf (sunMask% ["1z1299/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0326 : QuadLayer := (.leaf (sunMask%
    ["8z2460/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0327 : QuadLayer := (.node layer1_2_part_0325 layer1_2_part_0326)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0328 : QuadLayer := (.leaf (sunMask%
    ["8z54/4z2157/200000001z343/8z122/2z1005/4z1173/4z996/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0329 : QuadLayer := (.leaf (sunMask%
    ["20800004z394/2z759/8z818/4z518/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0330 : QuadLayer := (.node layer1_2_part_0328 layer1_2_part_0329)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0331 : QuadLayer := (.node layer1_2_part_0327 layer1_2_part_0330)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0332 : QuadLayer := (.node layer1_2_part_0324 layer1_2_part_0331)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0333 : QuadLayer := (.leaf (sunMask%
    ["44z389/2z5102/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0334 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0335 : QuadLayer := (.node layer1_2_part_0333 layer1_2_part_0334)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0336 : QuadLayer := (.leaf (sunMask% ["1z189/1z6683/4z248/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0337 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0338 : QuadLayer := (.node layer1_2_part_0336 layer1_2_part_0337)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0339 : QuadLayer := (.node layer1_2_part_0335 layer1_2_part_0338)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0340 : QuadLayer := (.leaf (sunMask% ["4z1662/2z3634/8z194/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0341 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0342 : QuadLayer := (.node layer1_2_part_0340 layer1_2_part_0341)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0343 : QuadLayer := (.leaf (sunMask%
    ["202z20/404z2401/1z332/4z156/1z902/4z1076/1z1029/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0344 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0345 : QuadLayer := (.node layer1_2_part_0343 layer1_2_part_0344)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0346 : QuadLayer := (.node layer1_2_part_0342 layer1_2_part_0345)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0347 : QuadLayer := (.node layer1_2_part_0339 layer1_2_part_0346)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0348 : QuadLayer := (.node layer1_2_part_0332 layer1_2_part_0347)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0349 : QuadLayer := (.leaf (sunMask% ["2z6115/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0350 : QuadLayer := (.leaf (sunMask%
    ["2z539/2z415/2z4990/1z95/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0351 : QuadLayer := (.node layer1_2_part_0349 layer1_2_part_0350)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0352 : QuadLayer := (.leaf (sunMask% ["1z4219/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0353 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0354 : QuadLayer := (.node layer1_2_part_0352 layer1_2_part_0353)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0355 : QuadLayer := (.node layer1_2_part_0351 layer1_2_part_0354)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0356 : QuadLayer := (.leaf (sunMask% ["2z1613/4z4782/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0357 : QuadLayer := (.leaf certificateQuadLayers1Mask482)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0358 : QuadLayer := (.node layer1_2_part_0356 layer1_2_part_0357)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0359 : QuadLayer := (.leaf certificateQuadLayers1Mask483)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0360 : QuadLayer := (.leaf (sunMask%
    ["2z335/4z1020/4z15/2z1769/1z423/4z2572/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0361 : QuadLayer := (.node layer1_2_part_0359 layer1_2_part_0360)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0362 : QuadLayer := (.node layer1_2_part_0358 layer1_2_part_0361)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0363 : QuadLayer := (.node layer1_2_part_0355 layer1_2_part_0362)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0364 : QuadLayer := (.leaf (sunMask%
    ["8z978/2z461/4z1052/8z2757/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0365 : QuadLayer := (.leaf certificateQuadLayers1Mask484)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0366 : QuadLayer := (.node layer1_2_part_0364 layer1_2_part_0365)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0367 : QuadLayer := (.leaf certificateQuadLayers1Mask485)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0368 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0369 : QuadLayer := (.node layer1_2_part_0367 layer1_2_part_0368)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0370 : QuadLayer := (.node layer1_2_part_0366 layer1_2_part_0369)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0371 : QuadLayer := (.leaf (sunMask%
    ["4z1113/8z1242/2z19/18z2757/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0372 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0373 : QuadLayer := (.node layer1_2_part_0371 layer1_2_part_0372)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0374 : QuadLayer := (.leaf (sunMask%
    ["1z45/1z276/4z1272/2z1476/2z49/8z1484/4z1932/808z435/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0375 : QuadLayer := (.leaf (sunMask%
    ["1z2996/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0376 : QuadLayer := (.node layer1_2_part_0374 layer1_2_part_0375)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0377 : QuadLayer := (.node layer1_2_part_0373 layer1_2_part_0376)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0378 : QuadLayer := (.node layer1_2_part_0370 layer1_2_part_0377)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0379 : QuadLayer := (.node layer1_2_part_0363 layer1_2_part_0378)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0380 : QuadLayer := (.node layer1_2_part_0348 layer1_2_part_0379)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0381 : QuadLayer := (.node layer1_2_part_0317 layer1_2_part_0380)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0382 : QuadLayer := (.leaf (sunMask%
    ["2z5950/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0383 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0384 : QuadLayer := (.node layer1_2_part_0382 layer1_2_part_0383)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0385 : QuadLayer := (.leaf (sunMask% ["1z760/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0386 : QuadLayer := (.leaf (sunMask%
    ["4z274/1z1510/4z819/4z1183/2z1739/2z646/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0387 : QuadLayer := (.node layer1_2_part_0385 layer1_2_part_0386)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0388 : QuadLayer := (.node layer1_2_part_0384 layer1_2_part_0387)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0389 : QuadLayer := (.leaf (sunMask%
    ["8z1575/8z3793/4z1407/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0390 : QuadLayer := (.leaf (sunMask% ["2z173/1z372/2z1042/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0391 : QuadLayer := (.node layer1_2_part_0389 layer1_2_part_0390)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0392 : QuadLayer := (.leaf (sunMask% ["8z1519/1z2358/1z2029/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0393 : QuadLayer := (.leaf (sunMask% ["1z288/4z3760/2z646/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0394 : QuadLayer := (.node layer1_2_part_0392 layer1_2_part_0393)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0395 : QuadLayer := (.node layer1_2_part_0391 layer1_2_part_0394)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0396 : QuadLayer := (.node layer1_2_part_0388 layer1_2_part_0395)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0397 : QuadLayer := (.leaf (sunMask% ["82z1692/1z792/1z2268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0398 : QuadLayer := (.leaf (sunMask% ["1z6353/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0399 : QuadLayer := (.node layer1_2_part_0397 layer1_2_part_0398)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0400 : QuadLayer := (.leaf (sunMask% ["2z273/3z2116/8z3252/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0401 : QuadLayer := (.leaf (sunMask% ["2z7005/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0402 : QuadLayer := (.node layer1_2_part_0400 layer1_2_part_0401)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0403 : QuadLayer := (.node layer1_2_part_0399 layer1_2_part_0402)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0404 : QuadLayer := (.leaf (sunMask% ["8z3932/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0405 : QuadLayer := (.leaf (sunMask%
    ["2z272/2z1286/2z1997/1z2059/2z373/2z1042/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0406 : QuadLayer := (.node layer1_2_part_0404 layer1_2_part_0405)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0407 : QuadLayer := (.leaf (sunMask% ["8z4887/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0408 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0409 : QuadLayer := (.node layer1_2_part_0407 layer1_2_part_0408)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0410 : QuadLayer := (.node layer1_2_part_0406 layer1_2_part_0409)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0411 : QuadLayer := (.node layer1_2_part_0403 layer1_2_part_0410)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0412 : QuadLayer := (.node layer1_2_part_0396 layer1_2_part_0411)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0413 : QuadLayer := (.leaf (sunMask%
    ["2z170/4z822/2z1469/8z107/4z1585/1z3061/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0414 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0415 : QuadLayer := (.node layer1_2_part_0413 layer1_2_part_0414)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0416 : QuadLayer := (.leaf certificateQuadLayers1Mask486)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0417 : QuadLayer := (.leaf (sunMask% ["2z7005/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0418 : QuadLayer := (.node layer1_2_part_0416 layer1_2_part_0417)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0419 : QuadLayer := (.node layer1_2_part_0415 layer1_2_part_0418)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0420 : QuadLayer := (.leaf certificateQuadLayers1Mask487)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0421 : QuadLayer := (.leaf (sunMask% ["1z6353/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0422 : QuadLayer := (.node layer1_2_part_0420 layer1_2_part_0421)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0423 : QuadLayer := (.leaf (sunMask%
    ["4z875/4z50/8z512/2z273/2z3829/8z1539/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0424 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0425 : QuadLayer := (.node layer1_2_part_0423 layer1_2_part_0424)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0426 : QuadLayer := (.node layer1_2_part_0422 layer1_2_part_0425)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0427 : QuadLayer := (.node layer1_2_part_0419 layer1_2_part_0426)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0428 : QuadLayer := (.leaf (sunMask% ["2z294/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0429 : QuadLayer := (.leaf (sunMask% ["8z2105/4z1226/4z2138/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0430 : QuadLayer := (.node layer1_2_part_0428 layer1_2_part_0429)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0431 : QuadLayer := (.leaf (sunMask%
    ["8z4270/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0432 : QuadLayer := (.leaf (sunMask%
    ["8z1280/2z1145/1z311/8z2107/10001800000001z33/1z855/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0433 : QuadLayer := (.node layer1_2_part_0431 layer1_2_part_0432)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0434 : QuadLayer := (.node layer1_2_part_0430 layer1_2_part_0433)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0435 : QuadLayer := (.leaf (sunMask%
    ["8001z1472/4z1207/1z870/2z2221/2z996/8z218/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0436 : QuadLayer := (.leaf (sunMask% ["4z1838/8z3731/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0437 : QuadLayer := (.node layer1_2_part_0435 layer1_2_part_0436)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0438 : QuadLayer := (.leaf (sunMask%
    ["8z1278/8z179/2z1691/4z2845/40004z449/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0439 : QuadLayer := (.leaf certificateQuadLayers1Mask488)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0440 : QuadLayer := (.node layer1_2_part_0438 layer1_2_part_0439)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0441 : QuadLayer := (.node layer1_2_part_0437 layer1_2_part_0440)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0442 : QuadLayer := (.node layer1_2_part_0434 layer1_2_part_0441)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0443 : QuadLayer := (.node layer1_2_part_0427 layer1_2_part_0442)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0444 : QuadLayer := (.node layer1_2_part_0412 layer1_2_part_0443)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0445 : QuadLayer := (.leaf certificateQuadLayers1Mask489)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0446 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0447 : QuadLayer := (.node layer1_2_part_0445 layer1_2_part_0446)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0448 : QuadLayer := (.leaf (sunMask%
    ["1z1097/2z569/2z2165/8z2825/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0449 : QuadLayer := (.leaf (sunMask% ["4z1212/2z1733/1z751/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0450 : QuadLayer := (.node layer1_2_part_0448 layer1_2_part_0449)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0451 : QuadLayer := (.node layer1_2_part_0447 layer1_2_part_0450)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0452 : QuadLayer := (.leaf (sunMask%
    ["1z1951/8z484/4z887/1z3400/2z294/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0453 : QuadLayer := (.leaf (sunMask%
    ["4z4702/2z167/8z174/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0454 : QuadLayer := (.node layer1_2_part_0452 layer1_2_part_0453)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0455 : QuadLayer := (.leaf (sunMask%
    ["8z18/2z179/1z222/4z262/8z3078/8z899/24z325/8z490/8z179/4z1059/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0456 : QuadLayer := (.leaf (sunMask%
    ["4z1810/8z78/2z445/2z541/1z721/8z1221/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0457 : QuadLayer := (.node layer1_2_part_0455 layer1_2_part_0456)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0458 : QuadLayer := (.node layer1_2_part_0454 layer1_2_part_0457)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0459 : QuadLayer := (.node layer1_2_part_0451 layer1_2_part_0458)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0460 : QuadLayer := (.leaf (sunMask%
    ["1z5741/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0461 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0462 : QuadLayer := (.node layer1_2_part_0460 layer1_2_part_0461)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0463 : QuadLayer := (.leaf certificateQuadLayers1Mask490)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0464 : QuadLayer := (.leaf (sunMask%
    ["8z1677/4z2849/8z927/2z293/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0465 : QuadLayer := (.node layer1_2_part_0463 layer1_2_part_0464)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0466 : QuadLayer := (.node layer1_2_part_0462 layer1_2_part_0465)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0467 : QuadLayer := (.leaf (sunMask% ["4z2426/1z1991/4z2316/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0468 : QuadLayer := (.leaf certificateQuadLayers1Mask491)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0469 : QuadLayer := (.node layer1_2_part_0467 layer1_2_part_0468)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0470 : QuadLayer := (.leaf (sunMask%
    ["4z1897/1z94/1z597/1z1451/4z542/1z1773/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0471 : QuadLayer := (.leaf (sunMask% ["8z4108/4z2022/2z293/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0472 : QuadLayer := (.node layer1_2_part_0470 layer1_2_part_0471)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0473 : QuadLayer := (.node layer1_2_part_0469 layer1_2_part_0472)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0474 : QuadLayer := (.node layer1_2_part_0466 layer1_2_part_0473)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0475 : QuadLayer := (.node layer1_2_part_0459 layer1_2_part_0474)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0476 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0477 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0478 : QuadLayer := (.node layer1_2_part_0476 layer1_2_part_0477)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0479 : QuadLayer := (.leaf (sunMask%
    ["200008z89/1z2800/2z4272/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0480 : QuadLayer := (.leaf (sunMask%
    ["21z188/49z36/8z118/8z4162/4z2469/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0481 : QuadLayer := (.node layer1_2_part_0479 layer1_2_part_0480)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0482 : QuadLayer := (.node layer1_2_part_0478 layer1_2_part_0481)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0483 : QuadLayer := (.leaf certificateQuadLayers1Mask492)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0484 : QuadLayer := (.leaf (sunMask%
    ["8z1782/2z2965/1z120/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0485 : QuadLayer := (.node layer1_2_part_0483 layer1_2_part_0484)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0486 : QuadLayer := (.leaf (sunMask%
    ["8z89/1z2568/4z2339/4z1898/4z265/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0487 : QuadLayer := (.leaf (sunMask%
    ["1z964/8z1354/1z151/8z368/4z60/2z47/8z2426/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0488 : QuadLayer := (.node layer1_2_part_0486 layer1_2_part_0487)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0489 : QuadLayer := (.node layer1_2_part_0485 layer1_2_part_0488)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0490 : QuadLayer := (.node layer1_2_part_0482 layer1_2_part_0489)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0491 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0492 : QuadLayer := (.leaf (sunMask% ["4z774/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0493 : QuadLayer := (.node layer1_2_part_0491 layer1_2_part_0492)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0494 : QuadLayer := (.leaf (sunMask% ["4z251/1z522/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0495 : QuadLayer := (.leaf (sunMask%
    ["4z2868/8z45/2z381/10000000001z1092/2z2711/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0496 : QuadLayer := (.node layer1_2_part_0494 layer1_2_part_0495)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0497 : QuadLayer := (.node layer1_2_part_0493 layer1_2_part_0496)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0498 : QuadLayer := (.leaf certificateQuadLayers1Mask493)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0499 : QuadLayer := (.leaf (sunMask% ["2z206/2z2715/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0500 : QuadLayer := (.node layer1_2_part_0498 layer1_2_part_0499)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0501 : QuadLayer := (.leaf (sunMask%
    ["1z82/8z11/1z117/8z96/200001000000008z31/2z641/4z1446/2z349/4z276/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0502 : QuadLayer := (.leaf (sunMask%
    ["8z1749/8z975/2z719/20000008z674/1z2033/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0503 : QuadLayer := (.node layer1_2_part_0501 layer1_2_part_0502)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0504 : QuadLayer := (.node layer1_2_part_0500 layer1_2_part_0503)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0505 : QuadLayer := (.node layer1_2_part_0497 layer1_2_part_0504)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0506 : QuadLayer := (.node layer1_2_part_0490 layer1_2_part_0505)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0507 : QuadLayer := (.node layer1_2_part_0475 layer1_2_part_0506)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0508 : QuadLayer := (.node layer1_2_part_0444 layer1_2_part_0507)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0509 : QuadLayer := (.node layer1_2_part_0381 layer1_2_part_0508)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0510 : QuadLayer := (.node layer1_2_part_0254 layer1_2_part_0509)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0511 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0512 : QuadLayer := (.leaf (sunMask% ["4z774/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0513 : QuadLayer := (.node layer1_2_part_0511 layer1_2_part_0512)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0514 : QuadLayer := (.leaf (sunMask%
    ["4z1389/4z774/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0515 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0516 : QuadLayer := (.node layer1_2_part_0514 layer1_2_part_0515)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0517 : QuadLayer := (.node layer1_2_part_0513 layer1_2_part_0516)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0518 : QuadLayer := (.leaf (sunMask%
    ["1z664/1z22/1z146/2z19/2z491/4z1771/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0519 : QuadLayer := (.leaf (sunMask%
    ["1000000008z462/1z698/1z18/1z470/1z3252/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0520 : QuadLayer := (.node layer1_2_part_0518 layer1_2_part_0519)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0521 : QuadLayer := (.leaf (sunMask% ["1z1769/1z522/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0522 : QuadLayer := (.leaf (sunMask% ["1z1392/2z1663/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0523 : QuadLayer := (.node layer1_2_part_0521 layer1_2_part_0522)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0524 : QuadLayer := (.node layer1_2_part_0520 layer1_2_part_0523)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0525 : QuadLayer := (.node layer1_2_part_0517 layer1_2_part_0524)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0526 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0527 : QuadLayer := (.leaf (sunMask%
    ["1z425/4z4345/2z1519/2z22/1z366/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0528 : QuadLayer := (.node layer1_2_part_0526 layer1_2_part_0527)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0529 : QuadLayer := (.leaf (sunMask%
    ["1z684/208z11/1z175/2z2833/2z971/2z943/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0530 : QuadLayer := (.leaf (sunMask%
    ["2z29/800008z151/1502z16/2z11/1z57/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0531 : QuadLayer := (.node layer1_2_part_0529 layer1_2_part_0530)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0532 : QuadLayer := (.node layer1_2_part_0528 layer1_2_part_0531)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0533 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0534 : QuadLayer := (.leaf (sunMask%
    ["2z2301/4z225/4z46/110008z2367/4z693/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0535 : QuadLayer := (.node layer1_2_part_0533 layer1_2_part_0534)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0536 : QuadLayer := (.leaf (sunMask%
    ["2z1252/8z2571/2z2897/8z107/1z331/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0537 : QuadLayer := (.leaf (sunMask%
    ["8z13/8z10/2z14/84001802z14/2z201/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0538 : QuadLayer := (.node layer1_2_part_0536 layer1_2_part_0537)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0539 : QuadLayer := (.node layer1_2_part_0535 layer1_2_part_0538)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0540 : QuadLayer := (.node layer1_2_part_0532 layer1_2_part_0539)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0541 : QuadLayer := (.node layer1_2_part_0525 layer1_2_part_0540)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0542 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0543 : QuadLayer := (.leaf (sunMask% ["4z4632/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0544 : QuadLayer := (.node layer1_2_part_0542 layer1_2_part_0543)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0545 : QuadLayer := (.leaf (sunMask% ["2z1915/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0546 : QuadLayer := (.leaf (sunMask%
    ["2z5605/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0547 : QuadLayer := (.node layer1_2_part_0545 layer1_2_part_0546)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0548 : QuadLayer := (.node layer1_2_part_0544 layer1_2_part_0547)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0549 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0550 : QuadLayer := (.leaf (sunMask% ["4z3339/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0551 : QuadLayer := (.node layer1_2_part_0549 layer1_2_part_0550)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0552 : QuadLayer := (.leaf (sunMask% ["2z2895/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0553 : QuadLayer := (.leaf (sunMask% ["2z5605/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0554 : QuadLayer := (.node layer1_2_part_0552 layer1_2_part_0553)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0555 : QuadLayer := (.node layer1_2_part_0551 layer1_2_part_0554)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0556 : QuadLayer := (.node layer1_2_part_0548 layer1_2_part_0555)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0557 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0558 : QuadLayer := (.leaf (sunMask% ["2z5651/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0559 : QuadLayer := (.node layer1_2_part_0557 layer1_2_part_0558)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0560 : QuadLayer := (.leaf (sunMask% ["2z2755/2z2895/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0561 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0562 : QuadLayer := (.node layer1_2_part_0560 layer1_2_part_0561)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0563 : QuadLayer := (.node layer1_2_part_0559 layer1_2_part_0562)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0564 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0565 : QuadLayer := (.leaf (sunMask% ["2z1018/4z4632/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0566 : QuadLayer := (.node layer1_2_part_0564 layer1_2_part_0565)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0567 : QuadLayer := (.leaf (sunMask%
    ["2z5651/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0568 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0569 : QuadLayer := (.node layer1_2_part_0567 layer1_2_part_0568)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0570 : QuadLayer := (.node layer1_2_part_0566 layer1_2_part_0569)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0571 : QuadLayer := (.node layer1_2_part_0563 layer1_2_part_0570)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0572 : QuadLayer := (.node layer1_2_part_0556 layer1_2_part_0571)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0573 : QuadLayer := (.node layer1_2_part_0541 layer1_2_part_0572)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0575 : QuadLayer := (.node layer1_2_part_0573 layer1_2_part_0574)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0577 : QuadLayer := (.node layer1_2_part_0575 layer1_2_part_0576)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0579 : QuadLayer := (.node layer1_2_part_0577 layer1_2_part_0578)
/-- Generated certificate helper. -/
noncomputable def layer1_2_part_0580 : QuadLayer := (.node layer1_2_part_0510 layer1_2_part_0579)

/-- Generated certificate root. -/
noncomputable def L2 : QuadLayer := layer1_2_part_0580

end Sun273568.Quad.Prune1
