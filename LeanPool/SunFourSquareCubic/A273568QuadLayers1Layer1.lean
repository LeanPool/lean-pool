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

/-- Four-prime pruning layer `L1` for the quad layers1layer1 case. -/
noncomputable def layer1_1Part0000 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0001 : QuadLayer := (.leaf certificateQuadLayers1Mask288)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0002 : QuadLayer := (.node layer1_1Part0000 layer1_1Part0001)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0003 : QuadLayer := (.leaf certificateQuadLayers1Mask289)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0004 : QuadLayer := (.leaf (sunMask%
    ["1z2447/1z540/8z2072/1z122/4z1297/8z123/1z222/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0005 : QuadLayer := (.node layer1_1Part0003 layer1_1Part0004)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0006 : QuadLayer := (.node layer1_1Part0002 layer1_1Part0005)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0007 : QuadLayer := (.leaf certificateQuadLayers1Mask290)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0008 : QuadLayer := (.leaf (sunMask%
    ["1z231/2z189/2z387/1z762/80001z145/1z3755/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0009 : QuadLayer := (.node layer1_1Part0007 layer1_1Part0008)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0010 : QuadLayer := (.leaf (sunMask%
    ["1z963/1z3757/8z936/8z36/1z1052/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0011 : QuadLayer := (.leaf (sunMask% ["1z47/8z660/8z2953/8z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0012 : QuadLayer := (.node layer1_1Part0010 layer1_1Part0011)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0013 : QuadLayer := (.node layer1_1Part0009 layer1_1Part0012)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0014 : QuadLayer := (.node layer1_1Part0006 layer1_1Part0013)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0015 : QuadLayer := (.leaf (sunMask% ["8z2000/2z43/8z426/4z2130/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0016 : QuadLayer := (.leaf (sunMask%
    ["4z864/4z1232/8z4189/8z16/4z395/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0017 : QuadLayer := (.node layer1_1Part0015 layer1_1Part0016)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0018 : QuadLayer := (.leaf (sunMask%
    ["1z1610/20000000004z232/2z328/1z271/8z189/8z1447/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0019 : QuadLayer := (.leaf certificateQuadLayers1Mask291)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0020 : QuadLayer := (.node layer1_1Part0018 layer1_1Part0019)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0021 : QuadLayer := (.node layer1_1Part0017 layer1_1Part0020)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0022 : QuadLayer := (.leaf (sunMask%
    ["4z1439/8z819/1z2208/2z399/2z720/8z1006/1z93/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0023 : QuadLayer := (.leaf certificateQuadLayers1Mask292)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0024 : QuadLayer := (.node layer1_1Part0022 layer1_1Part0023)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0025 : QuadLayer := (.leaf certificateQuadLayers1Mask293)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0026 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0027 : QuadLayer := (.node layer1_1Part0025 layer1_1Part0026)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0028 : QuadLayer := (.node layer1_1Part0024 layer1_1Part0027)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0029 : QuadLayer := (.node layer1_1Part0021 layer1_1Part0028)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0030 : QuadLayer := (.node layer1_1Part0014 layer1_1Part0029)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0031 : QuadLayer := (.leaf (sunMask% ["8z201/2z4400/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0032 : QuadLayer := (.leaf (sunMask%
    ["4z217/1z2165/8z1747/1z2324/2z529/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0033 : QuadLayer := (.node layer1_1Part0031 layer1_1Part0032)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0034 : QuadLayer := (.leaf (sunMask%
    ["1z315/4z3293/1z1397/8z1218/4z807/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0035 : QuadLayer := (.leaf (sunMask% ["8z176/2z1849/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0036 : QuadLayer := (.node layer1_1Part0034 layer1_1Part0035)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0037 : QuadLayer := (.node layer1_1Part0033 layer1_1Part0036)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0038 : QuadLayer := (.leaf certificateQuadLayers1Mask294)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0039 : QuadLayer := (.leaf certificateQuadLayers1Mask295)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0040 : QuadLayer := (.node layer1_1Part0038 layer1_1Part0039)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0041 : QuadLayer := (.leaf certificateQuadLayers1Mask296)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0042 : QuadLayer := (.leaf certificateQuadLayers1Mask297)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0043 : QuadLayer := (.node layer1_1Part0041 layer1_1Part0042)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0044 : QuadLayer := (.node layer1_1Part0040 layer1_1Part0043)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0045 : QuadLayer := (.node layer1_1Part0037 layer1_1Part0044)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0046 : QuadLayer := (.leaf certificateQuadLayers1Mask298)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0047 : QuadLayer := (.leaf certificateQuadLayers1Mask299)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0048 : QuadLayer := (.node layer1_1Part0046 layer1_1Part0047)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0049 : QuadLayer := (.leaf certificateQuadLayers1Mask300)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0050 : QuadLayer := (.leaf (sunMask%
    ["8z116/2z1201/2z858/4z1809/8z887/8z832/8z237/4z644/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0051 : QuadLayer := (.node layer1_1Part0049 layer1_1Part0050)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0052 : QuadLayer := (.node layer1_1Part0048 layer1_1Part0051)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0053 : QuadLayer := (.leaf certificateQuadLayers1Mask301)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0054 : QuadLayer := (.leaf certificateQuadLayers1Mask302)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0055 : QuadLayer := (.node layer1_1Part0053 layer1_1Part0054)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0056 : QuadLayer := (.leaf certificateQuadLayers1Mask303)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0057 : QuadLayer := (.leaf (sunMask%
    ["8z99/2z1741/8z477/2z355/1z548/8z1788/2z237/1z609/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0058 : QuadLayer := (.node layer1_1Part0056 layer1_1Part0057)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0059 : QuadLayer := (.node layer1_1Part0055 layer1_1Part0058)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0060 : QuadLayer := (.node layer1_1Part0052 layer1_1Part0059)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0061 : QuadLayer := (.node layer1_1Part0045 layer1_1Part0060)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0062 : QuadLayer := (.node layer1_1Part0030 layer1_1Part0061)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0063 : QuadLayer := (.leaf (sunMask%
    ["8z74/2z199/2z2230/2z583/2z315/4z1601/1z238/8z556/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0064 : QuadLayer := (.leaf certificateQuadLayers1Mask304)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0065 : QuadLayer := (.node layer1_1Part0063 layer1_1Part0064)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0066 : QuadLayer := (.leaf certificateQuadLayers1Mask305)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0067 : QuadLayer := (.leaf certificateQuadLayers1Mask306)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0068 : QuadLayer := (.node layer1_1Part0066 layer1_1Part0067)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0069 : QuadLayer := (.node layer1_1Part0065 layer1_1Part0068)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0070 : QuadLayer := (.leaf (sunMask%
    ["8z62/8z1571/2z507/4z2630/1z182/1z922/1z238/8z491/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0071 : QuadLayer := (.leaf certificateQuadLayers1Mask307)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0072 : QuadLayer := (.node layer1_1Part0070 layer1_1Part0071)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0073 : QuadLayer := (.leaf certificateQuadLayers1Mask308)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0074 : QuadLayer := (.leaf certificateQuadLayers1Mask309)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0075 : QuadLayer := (.node layer1_1Part0073 layer1_1Part0074)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0076 : QuadLayer := (.node layer1_1Part0072 layer1_1Part0075)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0077 : QuadLayer := (.node layer1_1Part0069 layer1_1Part0076)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0078 : QuadLayer := (.leaf certificateQuadLayers1Mask310)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0079 : QuadLayer := (.leaf certificateQuadLayers1Mask311)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0080 : QuadLayer := (.node layer1_1Part0078 layer1_1Part0079)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0081 : QuadLayer := (.leaf certificateQuadLayers1Mask312)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0082 : QuadLayer := (.leaf certificateQuadLayers1Mask313)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0083 : QuadLayer := (.node layer1_1Part0081 layer1_1Part0082)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0084 : QuadLayer := (.node layer1_1Part0080 layer1_1Part0083)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0085 : QuadLayer := (.leaf certificateQuadLayers1Mask314)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0086 : QuadLayer := (.leaf certificateQuadLayers1Mask315)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0087 : QuadLayer := (.node layer1_1Part0085 layer1_1Part0086)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0088 : QuadLayer := (.leaf certificateQuadLayers1Mask316)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0089 : QuadLayer := (.leaf certificateQuadLayers1Mask317)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0090 : QuadLayer := (.node layer1_1Part0088 layer1_1Part0089)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0091 : QuadLayer := (.node layer1_1Part0087 layer1_1Part0090)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0092 : QuadLayer := (.node layer1_1Part0084 layer1_1Part0091)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0093 : QuadLayer := (.node layer1_1Part0077 layer1_1Part0092)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0094 : QuadLayer := (.leaf certificateQuadLayers1Mask318)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0095 : QuadLayer := (.leaf (sunMask% ["1z1956/2z1809/4z3454/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0096 : QuadLayer := (.node layer1_1Part0094 layer1_1Part0095)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0097 : QuadLayer := (.leaf certificateQuadLayers1Mask319)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0098 : QuadLayer := (.leaf certificateQuadLayers1Mask320)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0099 : QuadLayer := (.node layer1_1Part0097 layer1_1Part0098)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0100 : QuadLayer := (.node layer1_1Part0096 layer1_1Part0099)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0101 : QuadLayer := (.leaf certificateQuadLayers1Mask321)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0102 : QuadLayer := (.leaf certificateQuadLayers1Mask322)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0103 : QuadLayer := (.node layer1_1Part0101 layer1_1Part0102)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0104 : QuadLayer := (.leaf certificateQuadLayers1Mask323)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0105 : QuadLayer := (.leaf certificateQuadLayers1Mask324)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0106 : QuadLayer := (.node layer1_1Part0104 layer1_1Part0105)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0107 : QuadLayer := (.node layer1_1Part0103 layer1_1Part0106)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0108 : QuadLayer := (.node layer1_1Part0100 layer1_1Part0107)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0109 : QuadLayer := (.leaf certificateQuadLayers1Mask325)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0110 : QuadLayer := (.leaf certificateQuadLayers1Mask326)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0111 : QuadLayer := (.node layer1_1Part0109 layer1_1Part0110)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0112 : QuadLayer := (.leaf certificateQuadLayers1Mask327)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0113 : QuadLayer := (.leaf certificateQuadLayers1Mask328)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0114 : QuadLayer := (.node layer1_1Part0112 layer1_1Part0113)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0115 : QuadLayer := (.node layer1_1Part0111 layer1_1Part0114)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0116 : QuadLayer := (.leaf certificateQuadLayers1Mask329)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0117 : QuadLayer := (.leaf certificateQuadLayers1Mask330)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0118 : QuadLayer := (.node layer1_1Part0116 layer1_1Part0117)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0119 : QuadLayer := (.leaf certificateQuadLayers1Mask331)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0120 : QuadLayer := (.leaf (sunMask% ["4z4874/2z288/4z2062/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0121 : QuadLayer := (.node layer1_1Part0119 layer1_1Part0120)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0122 : QuadLayer := (.node layer1_1Part0118 layer1_1Part0121)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0123 : QuadLayer := (.node layer1_1Part0115 layer1_1Part0122)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0124 : QuadLayer := (.node layer1_1Part0108 layer1_1Part0123)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0125 : QuadLayer := (.node layer1_1Part0093 layer1_1Part0124)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0126 : QuadLayer := (.node layer1_1Part0062 layer1_1Part0125)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0127 : QuadLayer := (.leaf (sunMask%
    ["2z715/8z39/4z672/2z39/11z23/8z502/1z1807/1z44/1z2112/4z1066/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0128 : QuadLayer := (.leaf certificateQuadLayers1Mask332)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0129 : QuadLayer := (.node layer1_1Part0127 layer1_1Part0128)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0130 : QuadLayer := (.leaf certificateQuadLayers1Mask333)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0131 : QuadLayer := (.leaf certificateQuadLayers1Mask334)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0132 : QuadLayer := (.node layer1_1Part0130 layer1_1Part0131)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0133 : QuadLayer := (.node layer1_1Part0129 layer1_1Part0132)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0134 : QuadLayer := (.leaf certificateQuadLayers1Mask335)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0135 : QuadLayer := (.leaf certificateQuadLayers1Mask336)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0136 : QuadLayer := (.node layer1_1Part0134 layer1_1Part0135)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0137 : QuadLayer := (.leaf (sunMask%
    ["8z24/2z589/8z2175/4z1577/8z22/6z261/1z80/4z346/1z1315/2z563/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0138 : QuadLayer := (.leaf certificateQuadLayers1Mask337)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0139 : QuadLayer := (.node layer1_1Part0137 layer1_1Part0138)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0140 : QuadLayer := (.node layer1_1Part0136 layer1_1Part0139)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0141 : QuadLayer := (.node layer1_1Part0133 layer1_1Part0140)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0142 : QuadLayer := (.leaf certificateQuadLayers1Mask338)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0143 : QuadLayer := (.leaf certificateQuadLayers1Mask339)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0144 : QuadLayer := (.node layer1_1Part0142 layer1_1Part0143)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0145 : QuadLayer := (.leaf certificateQuadLayers1Mask340)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0146 : QuadLayer := (.leaf (sunMask%
    ["8z443/8z36/1z1376/4z526/1z691/4z660/2z1058/2z1510/4z654/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0147 : QuadLayer := (.node layer1_1Part0145 layer1_1Part0146)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0148 : QuadLayer := (.node layer1_1Part0144 layer1_1Part0147)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0149 : QuadLayer := (.leaf (sunMask% ["8z4310/4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0150 : QuadLayer := (.leaf (sunMask% ["1z4806/4z1113/1z306/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0151 : QuadLayer := (.node layer1_1Part0149 layer1_1Part0150)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0152 : QuadLayer := (.leaf certificateQuadLayers1Mask341)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0153 : QuadLayer := (.leaf (sunMask% ["1z982/1z1534/1z29/1z3668/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0154 : QuadLayer := (.node layer1_1Part0152 layer1_1Part0153)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0155 : QuadLayer := (.node layer1_1Part0151 layer1_1Part0154)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0156 : QuadLayer := (.node layer1_1Part0148 layer1_1Part0155)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0157 : QuadLayer := (.node layer1_1Part0141 layer1_1Part0156)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0158 : QuadLayer := (.leaf (sunMask%
    ["8z1164/1z401/2z1603/4z66/1z580/1z215/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0159 : QuadLayer := (.leaf certificateQuadLayers1Mask342)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0160 : QuadLayer := (.node layer1_1Part0158 layer1_1Part0159)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0161 : QuadLayer := (.leaf certificateQuadLayers1Mask343)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0162 : QuadLayer := (.leaf (sunMask%
    ["4z2296/2z1408/8z845/2z983/4z229/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0163 : QuadLayer := (.node layer1_1Part0161 layer1_1Part0162)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0164 : QuadLayer := (.node layer1_1Part0160 layer1_1Part0163)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0165 : QuadLayer := (.leaf (sunMask%
    ["4z3438/4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0166 : QuadLayer := (.leaf (sunMask% ["8z1365/8z3435/4z1420/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0167 : QuadLayer := (.node layer1_1Part0165 layer1_1Part0166)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0168 : QuadLayer := (.leaf certificateQuadLayers1Mask344)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0169 : QuadLayer := (.leaf (sunMask%
    ["8z11/4z849/8z1513/8z520/2z1158/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0170 : QuadLayer := (.node layer1_1Part0168 layer1_1Part0169)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0171 : QuadLayer := (.node layer1_1Part0167 layer1_1Part0170)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0172 : QuadLayer := (.node layer1_1Part0164 layer1_1Part0171)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0173 : QuadLayer := (.leaf (sunMask%
    ["9z658/8z13/1z4134/1z94/14z1504/4z11/48z81/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0174 : QuadLayer := (.leaf certificateQuadLayers1Mask345)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0175 : QuadLayer := (.node layer1_1Part0173 layer1_1Part0174)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0176 : QuadLayer := (.leaf certificateQuadLayers1Mask346)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0177 : QuadLayer := (.leaf certificateQuadLayers1Mask347)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0178 : QuadLayer := (.node layer1_1Part0176 layer1_1Part0177)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0179 : QuadLayer := (.node layer1_1Part0175 layer1_1Part0178)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0180 : QuadLayer := (.leaf (sunMask% ["2z6643/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0181 : QuadLayer := (.leaf (sunMask%
    ["8z207/8z349/1z153/2z17/2z124/8z106/1z952/1z2447/1z2876/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0182 : QuadLayer := (.node layer1_1Part0180 layer1_1Part0181)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0183 : QuadLayer := (.leaf certificateQuadLayers1Mask348)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0184 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0185 : QuadLayer := (.node layer1_1Part0183 layer1_1Part0184)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0186 : QuadLayer := (.node layer1_1Part0182 layer1_1Part0185)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0187 : QuadLayer := (.node layer1_1Part0179 layer1_1Part0186)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0188 : QuadLayer := (.node layer1_1Part0172 layer1_1Part0187)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0189 : QuadLayer := (.node layer1_1Part0157 layer1_1Part0188)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0190 : QuadLayer := (.leaf certificateQuadLayers1Mask349)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0191 : QuadLayer := (.leaf certificateQuadLayers1Mask350)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0192 : QuadLayer := (.node layer1_1Part0190 layer1_1Part0191)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0193 : QuadLayer := (.leaf (sunMask%
    ["8z906/4z1788/2z2484/2z174/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0194 : QuadLayer := (.leaf certificateQuadLayers1Mask351)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0195 : QuadLayer := (.node layer1_1Part0193 layer1_1Part0194)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0196 : QuadLayer := (.node layer1_1Part0192 layer1_1Part0195)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0197 : QuadLayer := (.leaf (sunMask%
    ["8z11/1z272/4z12/8z28/1z624/1z2323/1z1348/1z710/1z946/8z35/84z610/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0198 : QuadLayer := (.leaf (sunMask%
    ["1z4652/az78/1z15/8z1661/2z627/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0199 : QuadLayer := (.node layer1_1Part0197 layer1_1Part0198)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0200 : QuadLayer := (.leaf (sunMask%
    ["1z244/2z5335/8z1456/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0201 : QuadLayer := (.leaf (sunMask%
    ["2z681/2z201/2z2362/2z665/8z1574/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0202 : QuadLayer := (.node layer1_1Part0200 layer1_1Part0201)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0203 : QuadLayer := (.node layer1_1Part0199 layer1_1Part0202)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0204 : QuadLayer := (.node layer1_1Part0196 layer1_1Part0203)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0205 : QuadLayer := (.leaf certificateQuadLayers1Mask352)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0206 : QuadLayer := (.leaf (sunMask%
    ["8z241/4z41/1z285/8z1817/2z306/8z581/8z709/8z111/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0207 : QuadLayer := (.node layer1_1Part0205 layer1_1Part0206)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0208 : QuadLayer := (.leaf certificateQuadLayers1Mask353)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0209 : QuadLayer := (.leaf certificateQuadLayers1Mask354)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0210 : QuadLayer := (.node layer1_1Part0208 layer1_1Part0209)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0211 : QuadLayer := (.node layer1_1Part0207 layer1_1Part0210)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0212 : QuadLayer := (.leaf certificateQuadLayers1Mask355)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0213 : QuadLayer := (.leaf (sunMask%
    ["1z2821/2z2217/8z867/2z1129/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0214 : QuadLayer := (.node layer1_1Part0212 layer1_1Part0213)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0215 : QuadLayer := (.leaf (sunMask%
    ["1z88/8z2640/2z85/4z1426/4z36/801z1938/4z211/8z604/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0216 : QuadLayer := (.leaf (sunMask%
    ["8z1639/5z284/1z1274/8z18/2z835/4000004z475/1z229/2z2340/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0217 : QuadLayer := (.node layer1_1Part0215 layer1_1Part0216)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0218 : QuadLayer := (.node layer1_1Part0214 layer1_1Part0217)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0219 : QuadLayer := (.node layer1_1Part0211 layer1_1Part0218)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0220 : QuadLayer := (.node layer1_1Part0204 layer1_1Part0219)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0221 : QuadLayer := (.leaf certificateQuadLayers1Mask356)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0222 : QuadLayer := (.leaf certificateQuadLayers1Mask357)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0223 : QuadLayer := (.node layer1_1Part0221 layer1_1Part0222)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0224 : QuadLayer := (.leaf (sunMask% ["8z258/4z5273/4z816/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0225 : QuadLayer := (.leaf (sunMask%
    ["2z596/az887/2z2206/4z146/402z2540/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0226 : QuadLayer := (.node layer1_1Part0224 layer1_1Part0225)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0227 : QuadLayer := (.node layer1_1Part0223 layer1_1Part0226)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0228 : QuadLayer := (.leaf certificateQuadLayers1Mask358)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0229 : QuadLayer := (.leaf certificateQuadLayers1Mask359)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0230 : QuadLayer := (.node layer1_1Part0228 layer1_1Part0229)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0231 : QuadLayer := (.leaf certificateQuadLayers1Mask360)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0232 : QuadLayer := (.leaf certificateQuadLayers1Mask361)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0233 : QuadLayer := (.node layer1_1Part0231 layer1_1Part0232)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0234 : QuadLayer := (.node layer1_1Part0230 layer1_1Part0233)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0235 : QuadLayer := (.node layer1_1Part0227 layer1_1Part0234)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0236 : QuadLayer := (.leaf (sunMask% ["1z4352/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0237 : QuadLayer := (.leaf certificateQuadLayers1Mask362)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0238 : QuadLayer := (.node layer1_1Part0236 layer1_1Part0237)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0239 : QuadLayer := (.leaf certificateQuadLayers1Mask363)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0240 : QuadLayer := (.leaf (sunMask%
    ["2z2426/4z607/4z79/2z488/2z2375/2z46/2z60/8z509/8z247/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0241 : QuadLayer := (.node layer1_1Part0239 layer1_1Part0240)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0242 : QuadLayer := (.node layer1_1Part0238 layer1_1Part0241)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0243 : QuadLayer := (.leaf (sunMask%
    ["2z2702/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0244 : QuadLayer := (.leaf certificateQuadLayers1Mask364)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0245 : QuadLayer := (.node layer1_1Part0243 layer1_1Part0244)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0246 : QuadLayer := (.leaf certificateQuadLayers1Mask365)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0247 : QuadLayer := (.leaf (sunMask%
    ["1z1035/1z61/1z2320/8z896/1z1231/1z46/1z35/4z296/4z250/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0248 : QuadLayer := (.node layer1_1Part0246 layer1_1Part0247)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0249 : QuadLayer := (.node layer1_1Part0245 layer1_1Part0248)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0250 : QuadLayer := (.node layer1_1Part0242 layer1_1Part0249)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0251 : QuadLayer := (.node layer1_1Part0235 layer1_1Part0250)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0252 : QuadLayer := (.node layer1_1Part0220 layer1_1Part0251)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0253 : QuadLayer := (.node layer1_1Part0189 layer1_1Part0252)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0254 : QuadLayer := (.node layer1_1Part0126 layer1_1Part0253)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0255 : QuadLayer := (.leaf certificateQuadLayers1Mask366)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0256 : QuadLayer := (.leaf (sunMask%
    ["40002z1469/4z2374/4z1057/1z552/4z1277/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0257 : QuadLayer := (.node layer1_1Part0255 layer1_1Part0256)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0258 : QuadLayer := (.leaf certificateQuadLayers1Mask367)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0259 : QuadLayer := (.leaf certificateQuadLayers1Mask368)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0260 : QuadLayer := (.node layer1_1Part0258 layer1_1Part0259)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0261 : QuadLayer := (.node layer1_1Part0257 layer1_1Part0260)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0262 : QuadLayer := (.leaf certificateQuadLayers1Mask369)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0263 : QuadLayer := (.leaf certificateQuadLayers1Mask370)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0264 : QuadLayer := (.node layer1_1Part0262 layer1_1Part0263)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0265 : QuadLayer := (.leaf (sunMask%
    ["40000000008z1367/8z616/2z694/8z2010/8z1311/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0266 : QuadLayer := (.leaf certificateQuadLayers1Mask371)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0267 : QuadLayer := (.node layer1_1Part0265 layer1_1Part0266)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0268 : QuadLayer := (.node layer1_1Part0264 layer1_1Part0267)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0269 : QuadLayer := (.node layer1_1Part0261 layer1_1Part0268)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0270 : QuadLayer := (.leaf (sunMask% ["4z45/4z1744/2z4878/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0271 : QuadLayer := (.leaf certificateQuadLayers1Mask372)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0272 : QuadLayer := (.node layer1_1Part0270 layer1_1Part0271)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0273 : QuadLayer := (.leaf certificateQuadLayers1Mask373)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0274 : QuadLayer := (.leaf certificateQuadLayers1Mask374)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0275 : QuadLayer := (.node layer1_1Part0273 layer1_1Part0274)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0276 : QuadLayer := (.node layer1_1Part0272 layer1_1Part0275)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0277 : QuadLayer := (.leaf (sunMask% ["4z94/8z946/2z4878/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0278 : QuadLayer := (.leaf certificateQuadLayers1Mask375)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0279 : QuadLayer := (.node layer1_1Part0277 layer1_1Part0278)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0280 : QuadLayer := (.leaf certificateQuadLayers1Mask376)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0281 : QuadLayer := (.leaf certificateQuadLayers1Mask377)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0282 : QuadLayer := (.node layer1_1Part0280 layer1_1Part0281)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0283 : QuadLayer := (.node layer1_1Part0279 layer1_1Part0282)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0284 : QuadLayer := (.node layer1_1Part0276 layer1_1Part0283)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0285 : QuadLayer := (.node layer1_1Part0269 layer1_1Part0284)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0286 : QuadLayer := (.leaf certificateQuadLayers1Mask378)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0287 : QuadLayer := (.leaf (sunMask%
    ["400002z345/1z1003/8z1398/4z177/az449/2z388/8z567/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0288 : QuadLayer := (.node layer1_1Part0286 layer1_1Part0287)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0289 : QuadLayer := (.leaf certificateQuadLayers1Mask379)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0290 : QuadLayer := (.leaf certificateQuadLayers1Mask380)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0291 : QuadLayer := (.node layer1_1Part0289 layer1_1Part0290)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0292 : QuadLayer := (.node layer1_1Part0288 layer1_1Part0291)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0293 : QuadLayer := (.leaf certificateQuadLayers1Mask381)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0294 : QuadLayer := (.leaf certificateQuadLayers1Mask382)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0295 : QuadLayer := (.node layer1_1Part0293 layer1_1Part0294)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0296 : QuadLayer := (.leaf certificateQuadLayers1Mask383)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0297 : QuadLayer := (.leaf certificateQuadLayers1Mask384)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0298 : QuadLayer := (.node layer1_1Part0296 layer1_1Part0297)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0299 : QuadLayer := (.node layer1_1Part0295 layer1_1Part0298)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0300 : QuadLayer := (.node layer1_1Part0292 layer1_1Part0299)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0301 : QuadLayer := (.leaf certificateQuadLayers1Mask385)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0302 : QuadLayer := (.leaf certificateQuadLayers1Mask386)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0303 : QuadLayer := (.node layer1_1Part0301 layer1_1Part0302)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0304 : QuadLayer := (.leaf certificateQuadLayers1Mask387)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0305 : QuadLayer := (.leaf certificateQuadLayers1Mask388)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0306 : QuadLayer := (.node layer1_1Part0304 layer1_1Part0305)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0307 : QuadLayer := (.node layer1_1Part0303 layer1_1Part0306)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0308 : QuadLayer := (.leaf certificateQuadLayers1Mask389)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0309 : QuadLayer := (.leaf certificateQuadLayers1Mask390)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0310 : QuadLayer := (.node layer1_1Part0308 layer1_1Part0309)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0311 : QuadLayer := (.leaf certificateQuadLayers1Mask391)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0312 : QuadLayer := (.leaf (sunMask%
    ["1z269/808z450/1z991/4z1482/404z297/1z114/2z1073/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0313 : QuadLayer := (.node layer1_1Part0311 layer1_1Part0312)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0314 : QuadLayer := (.node layer1_1Part0310 layer1_1Part0313)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0315 : QuadLayer := (.node layer1_1Part0307 layer1_1Part0314)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0316 : QuadLayer := (.node layer1_1Part0300 layer1_1Part0315)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0317 : QuadLayer := (.node layer1_1Part0285 layer1_1Part0316)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0318 : QuadLayer := (.leaf certificateQuadLayers1Mask392)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0319 : QuadLayer := (.leaf certificateQuadLayers1Mask393)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0320 : QuadLayer := (.node layer1_1Part0318 layer1_1Part0319)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0321 : QuadLayer := (.leaf (sunMask%
    ["2z153/1z123/2z3056/4z470/4z696/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0322 : QuadLayer := (.leaf (sunMask%
    ["4z662/1000001z1182/1z2898/1z447/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0323 : QuadLayer := (.node layer1_1Part0321 layer1_1Part0322)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0324 : QuadLayer := (.node layer1_1Part0320 layer1_1Part0323)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0325 : QuadLayer := (.leaf (sunMask%
    ["8z2174/8z136/8z71/1z780/4z518/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0326 : QuadLayer := (.leaf (sunMask%
    ["8z426/2z375/2z10/4z893/2z752/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0327 : QuadLayer := (.node layer1_1Part0325 layer1_1Part0326)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0328 : QuadLayer := (.leaf certificateQuadLayers1Mask394)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0329 : QuadLayer := (.leaf certificateQuadLayers1Mask395)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0330 : QuadLayer := (.node layer1_1Part0328 layer1_1Part0329)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0331 : QuadLayer := (.node layer1_1Part0327 layer1_1Part0330)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0332 : QuadLayer := (.node layer1_1Part0324 layer1_1Part0331)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0333 : QuadLayer := (.leaf certificateQuadLayers1Mask396)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0334 : QuadLayer := (.leaf (sunMask% ["1z4615/1z242/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0335 : QuadLayer := (.node layer1_1Part0333 layer1_1Part0334)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0336 : QuadLayer := (.leaf certificateQuadLayers1Mask397)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0337 : QuadLayer := (.leaf certificateQuadLayers1Mask398)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0338 : QuadLayer := (.node layer1_1Part0336 layer1_1Part0337)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0339 : QuadLayer := (.node layer1_1Part0335 layer1_1Part0338)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0340 : QuadLayer := (.leaf certificateQuadLayers1Mask399)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0341 : QuadLayer := (.leaf (sunMask% ["1z251/8z36/2z583/8z1745/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0342 : QuadLayer := (.node layer1_1Part0340 layer1_1Part0341)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0343 : QuadLayer := (.leaf certificateQuadLayers1Mask400)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0344 : QuadLayer := (.leaf (sunMask%
    ["21z2771/4z418/2z623/8z2625/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0345 : QuadLayer := (.node layer1_1Part0343 layer1_1Part0344)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0346 : QuadLayer := (.node layer1_1Part0342 layer1_1Part0345)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0347 : QuadLayer := (.node layer1_1Part0339 layer1_1Part0346)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0348 : QuadLayer := (.node layer1_1Part0332 layer1_1Part0347)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0349 : QuadLayer := (.leaf certificateQuadLayers1Mask401)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0350 : QuadLayer := (.leaf certificateQuadLayers1Mask402)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0351 : QuadLayer := (.node layer1_1Part0349 layer1_1Part0350)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0352 : QuadLayer := (.leaf certificateQuadLayers1Mask403)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0353 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0354 : QuadLayer := (.node layer1_1Part0352 layer1_1Part0353)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0355 : QuadLayer := (.node layer1_1Part0351 layer1_1Part0354)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0356 : QuadLayer := (.leaf certificateQuadLayers1Mask404)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0357 : QuadLayer := (.leaf certificateQuadLayers1Mask405)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0358 : QuadLayer := (.node layer1_1Part0356 layer1_1Part0357)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0359 : QuadLayer := (.leaf certificateQuadLayers1Mask406)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0360 : QuadLayer := (.leaf certificateQuadLayers1Mask407)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0361 : QuadLayer := (.node layer1_1Part0359 layer1_1Part0360)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0362 : QuadLayer := (.node layer1_1Part0358 layer1_1Part0361)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0363 : QuadLayer := (.node layer1_1Part0355 layer1_1Part0362)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0364 : QuadLayer := (.leaf certificateQuadLayers1Mask408)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0365 : QuadLayer := (.leaf certificateQuadLayers1Mask409)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0366 : QuadLayer := (.node layer1_1Part0364 layer1_1Part0365)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0367 : QuadLayer := (.leaf certificateQuadLayers1Mask410)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0368 : QuadLayer := (.leaf (sunMask% ["8z112/10002z1563/8z338/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0369 : QuadLayer := (.node layer1_1Part0367 layer1_1Part0368)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0370 : QuadLayer := (.node layer1_1Part0366 layer1_1Part0369)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0371 : QuadLayer := (.leaf certificateQuadLayers1Mask411)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0372 : QuadLayer := (.leaf (sunMask%
    ["1z755/8z1714/8z12/1z143/4z46/1z449/4z985/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0373 : QuadLayer := (.node layer1_1Part0371 layer1_1Part0372)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0374 : QuadLayer := (.leaf certificateQuadLayers1Mask412)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0375 : QuadLayer := (.leaf (sunMask%
    ["1z330/1z1564/8z241/4z1189/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0376 : QuadLayer := (.node layer1_1Part0374 layer1_1Part0375)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0377 : QuadLayer := (.node layer1_1Part0373 layer1_1Part0376)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0378 : QuadLayer := (.node layer1_1Part0370 layer1_1Part0377)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0379 : QuadLayer := (.node layer1_1Part0363 layer1_1Part0378)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0380 : QuadLayer := (.node layer1_1Part0348 layer1_1Part0379)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0381 : QuadLayer := (.node layer1_1Part0317 layer1_1Part0380)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0382 : QuadLayer := (.leaf (sunMask%
    ["2z634/4z615/1z3766/1z205/4z16/4z470/1z179/8z58/1004z616/1z648/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0383 : QuadLayer := (.leaf (sunMask%
    ["2z81/1z12/2z16/2z94/2z410/108z140/4z1013/8z64/4z1842/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0384 : QuadLayer := (.node layer1_1Part0382 layer1_1Part0383)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0385 : QuadLayer := (.leaf (sunMask% ["1z4384/1z760/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0386 : QuadLayer := (.leaf certificateQuadLayers1Mask413)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0387 : QuadLayer := (.node layer1_1Part0385 layer1_1Part0386)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0388 : QuadLayer := (.node layer1_1Part0384 layer1_1Part0387)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0389 : QuadLayer := (.leaf certificateQuadLayers1Mask414)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0390 : QuadLayer := (.leaf certificateQuadLayers1Mask415)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0391 : QuadLayer := (.node layer1_1Part0389 layer1_1Part0390)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0392 : QuadLayer := (.leaf certificateQuadLayers1Mask416)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0393 : QuadLayer := (.leaf certificateQuadLayers1Mask417)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0394 : QuadLayer := (.node layer1_1Part0392 layer1_1Part0393)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0395 : QuadLayer := (.node layer1_1Part0391 layer1_1Part0394)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0396 : QuadLayer := (.node layer1_1Part0388 layer1_1Part0395)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0397 : QuadLayer := (.leaf certificateQuadLayers1Mask418)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0398 : QuadLayer := (.leaf certificateQuadLayers1Mask419)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0399 : QuadLayer := (.node layer1_1Part0397 layer1_1Part0398)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0400 : QuadLayer := (.leaf certificateQuadLayers1Mask420)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0401 : QuadLayer := (.leaf certificateQuadLayers1Mask421)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0402 : QuadLayer := (.node layer1_1Part0400 layer1_1Part0401)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0403 : QuadLayer := (.node layer1_1Part0399 layer1_1Part0402)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0404 : QuadLayer := (.leaf (sunMask% ["8z1689/8z3932/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0405 : QuadLayer := (.leaf certificateQuadLayers1Mask422)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0406 : QuadLayer := (.node layer1_1Part0404 layer1_1Part0405)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0407 : QuadLayer := (.leaf certificateQuadLayers1Mask423)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0408 : QuadLayer := (.leaf (sunMask%
    ["48z138/11z23/1z189/1z164/1z903/4z286/8z1541/4z2387/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0409 : QuadLayer := (.node layer1_1Part0407 layer1_1Part0408)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0410 : QuadLayer := (.node layer1_1Part0406 layer1_1Part0409)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0411 : QuadLayer := (.node layer1_1Part0403 layer1_1Part0410)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0412 : QuadLayer := (.node layer1_1Part0396 layer1_1Part0411)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0413 : QuadLayer := (.leaf certificateQuadLayers1Mask424)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0414 : QuadLayer := (.leaf certificateQuadLayers1Mask425)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0415 : QuadLayer := (.node layer1_1Part0413 layer1_1Part0414)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0416 : QuadLayer := (.leaf certificateQuadLayers1Mask426)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0417 : QuadLayer := (.leaf certificateQuadLayers1Mask427)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0418 : QuadLayer := (.node layer1_1Part0416 layer1_1Part0417)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0419 : QuadLayer := (.node layer1_1Part0415 layer1_1Part0418)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0420 : QuadLayer := (.leaf certificateQuadLayers1Mask428)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0421 : QuadLayer := (.leaf certificateQuadLayers1Mask429)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0422 : QuadLayer := (.node layer1_1Part0420 layer1_1Part0421)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0423 : QuadLayer := (.leaf certificateQuadLayers1Mask430)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0424 : QuadLayer := (.leaf certificateQuadLayers1Mask431)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0425 : QuadLayer := (.node layer1_1Part0423 layer1_1Part0424)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0426 : QuadLayer := (.node layer1_1Part0422 layer1_1Part0425)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0427 : QuadLayer := (.node layer1_1Part0419 layer1_1Part0426)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0428 : QuadLayer := (.leaf (sunMask% ["1z6644/2z294/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0429 : QuadLayer := (.leaf certificateQuadLayers1Mask432)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0430 : QuadLayer := (.node layer1_1Part0428 layer1_1Part0429)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0431 : QuadLayer := (.leaf (sunMask%
    ["8z1954/10002z56/8z426/2z3843/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0432 : QuadLayer := (.leaf certificateQuadLayers1Mask433)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0433 : QuadLayer := (.node layer1_1Part0431 layer1_1Part0432)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0434 : QuadLayer := (.node layer1_1Part0430 layer1_1Part0433)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0435 : QuadLayer := (.leaf certificateQuadLayers1Mask434)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0436 : QuadLayer := (.leaf certificateQuadLayers1Mask435)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0437 : QuadLayer := (.node layer1_1Part0435 layer1_1Part0436)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0438 : QuadLayer := (.leaf certificateQuadLayers1Mask436)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0439 : QuadLayer := (.leaf certificateQuadLayers1Mask437)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0440 : QuadLayer := (.node layer1_1Part0438 layer1_1Part0439)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0441 : QuadLayer := (.node layer1_1Part0437 layer1_1Part0440)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0442 : QuadLayer := (.node layer1_1Part0434 layer1_1Part0441)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0443 : QuadLayer := (.node layer1_1Part0427 layer1_1Part0442)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0444 : QuadLayer := (.node layer1_1Part0412 layer1_1Part0443)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0445 : QuadLayer := (.leaf certificateQuadLayers1Mask438)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0446 : QuadLayer := (.leaf certificateQuadLayers1Mask439)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0447 : QuadLayer := (.node layer1_1Part0445 layer1_1Part0446)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0448 : QuadLayer := (.leaf certificateQuadLayers1Mask440)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0449 : QuadLayer := (.leaf certificateQuadLayers1Mask441)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0450 : QuadLayer := (.node layer1_1Part0448 layer1_1Part0449)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0451 : QuadLayer := (.node layer1_1Part0447 layer1_1Part0450)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0452 : QuadLayer := (.leaf certificateQuadLayers1Mask442)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0453 : QuadLayer := (.leaf (sunMask%
    ["2z1471/4000004z2061/8z1304/1z301/4z196/4z134/1z695/2z167/8z174/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0454 : QuadLayer := (.node layer1_1Part0452 layer1_1Part0453)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0455 : QuadLayer := (.leaf certificateQuadLayers1Mask443)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0456 : QuadLayer := (.leaf certificateQuadLayers1Mask444)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0457 : QuadLayer := (.node layer1_1Part0455 layer1_1Part0456)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0458 : QuadLayer := (.node layer1_1Part0454 layer1_1Part0457)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0459 : QuadLayer := (.node layer1_1Part0451 layer1_1Part0458)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0460 : QuadLayer := (.leaf (sunMask%
    ["8z15/42z29/2z711/80cz15/6z29/2z15/1z686/9z4510/2z140/2z156/4z932/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0461 : QuadLayer := (.leaf certificateQuadLayers1Mask445)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0462 : QuadLayer := (.node layer1_1Part0460 layer1_1Part0461)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0463 : QuadLayer := (.leaf certificateQuadLayers1Mask446)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0464 : QuadLayer := (.leaf certificateQuadLayers1Mask447)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0465 : QuadLayer := (.node layer1_1Part0463 layer1_1Part0464)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0466 : QuadLayer := (.node layer1_1Part0462 layer1_1Part0465)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0467 : QuadLayer := (.leaf certificateQuadLayers1Mask448)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0468 : QuadLayer := (.leaf certificateQuadLayers1Mask449)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0469 : QuadLayer := (.node layer1_1Part0467 layer1_1Part0468)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0470 : QuadLayer := (.leaf certificateQuadLayers1Mask450)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0471 : QuadLayer := (.leaf certificateQuadLayers1Mask451)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0472 : QuadLayer := (.node layer1_1Part0470 layer1_1Part0471)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0473 : QuadLayer := (.node layer1_1Part0469 layer1_1Part0472)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0474 : QuadLayer := (.node layer1_1Part0466 layer1_1Part0473)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0475 : QuadLayer := (.node layer1_1Part0459 layer1_1Part0474)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0476 : QuadLayer := (.leaf (sunMask%
    ["2z111/1z23/8z331/2z80/84z19/2z6665/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0477 : QuadLayer := (.leaf certificateQuadLayers1Mask452)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0478 : QuadLayer := (.node layer1_1Part0476 layer1_1Part0477)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0479 : QuadLayer := (.leaf certificateQuadLayers1Mask453)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0480 : QuadLayer := (.leaf certificateQuadLayers1Mask454)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0481 : QuadLayer := (.node layer1_1Part0479 layer1_1Part0480)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0482 : QuadLayer := (.node layer1_1Part0478 layer1_1Part0481)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0483 : QuadLayer := (.leaf certificateQuadLayers1Mask455)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0484 : QuadLayer := (.leaf (sunMask%
    ["1z595/2z1660/8z426/2z1355/2z163/2z189/2z1939/8z671/1z120/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0485 : QuadLayer := (.node layer1_1Part0483 layer1_1Part0484)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0486 : QuadLayer := (.leaf certificateQuadLayers1Mask456)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0487 : QuadLayer := (.leaf certificateQuadLayers1Mask457)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0488 : QuadLayer := (.node layer1_1Part0486 layer1_1Part0487)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0489 : QuadLayer := (.node layer1_1Part0485 layer1_1Part0488)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0490 : QuadLayer := (.node layer1_1Part0482 layer1_1Part0489)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0491 : QuadLayer := (.leaf (sunMask%
    ["8z800/2z589/28z1118/4z1241/8z270/1z25/4z1350/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0492 : QuadLayer := (.leaf (sunMask%
    ["2z4527/4z774/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0493 : QuadLayer := (.node layer1_1Part0491 layer1_1Part0492)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0494 : QuadLayer := (.leaf (sunMask%
    ["2z1430/8z4625/4z146/4z251/1z522/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0495 : QuadLayer := (.leaf certificateQuadLayers1Mask458)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0496 : QuadLayer := (.node layer1_1Part0494 layer1_1Part0495)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0497 : QuadLayer := (.node layer1_1Part0493 layer1_1Part0496)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0498 : QuadLayer := (.leaf certificateQuadLayers1Mask459)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0499 : QuadLayer := (.leaf (sunMask%
    ["2z329/3z206/2z31/4z16/1z1210/8z534/2z118/8z16/2z67/1z315/44z399/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0500 : QuadLayer := (.node layer1_1Part0498 layer1_1Part0499)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0501 : QuadLayer := (.leaf certificateQuadLayers1Mask460)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0502 : QuadLayer := (.leaf certificateQuadLayers1Mask461)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0503 : QuadLayer := (.node layer1_1Part0501 layer1_1Part0502)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0504 : QuadLayer := (.node layer1_1Part0500 layer1_1Part0503)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0505 : QuadLayer := (.node layer1_1Part0497 layer1_1Part0504)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0506 : QuadLayer := (.node layer1_1Part0490 layer1_1Part0505)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0507 : QuadLayer := (.node layer1_1Part0475 layer1_1Part0506)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0508 : QuadLayer := (.node layer1_1Part0444 layer1_1Part0507)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0509 : QuadLayer := (.node layer1_1Part0381 layer1_1Part0508)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0510 : QuadLayer := (.node layer1_1Part0254 layer1_1Part0509)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0511 : QuadLayer := (.leaf (sunMask% ["4z3813/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0512 : QuadLayer := (.leaf (sunMask%
    ["2z615/8008z16/2z248/4z774/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0513 : QuadLayer := (.node layer1_1Part0511 layer1_1Part0512)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0514 : QuadLayer := (.leaf (sunMask%
    ["2z1161/2z20/8z48/1z1535/1z369/4z66/50000008z1205/8z109/4z774/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0515 : QuadLayer := (.leaf (sunMask%
    ["1z142/400000008z1729/1z571/2z396/1z1221/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0516 : QuadLayer := (.node layer1_1Part0514 layer1_1Part0515)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0517 : QuadLayer := (.node layer1_1Part0513 layer1_1Part0516)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0518 : QuadLayer := (.leaf certificateQuadLayers1Mask462)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0519 : QuadLayer := (.leaf certificateQuadLayers1Mask463)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0520 : QuadLayer := (.node layer1_1Part0518 layer1_1Part0519)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0521 : QuadLayer := (.leaf certificateQuadLayers1Mask464)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0522 : QuadLayer := (.leaf certificateQuadLayers1Mask465)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0523 : QuadLayer := (.node layer1_1Part0521 layer1_1Part0522)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0524 : QuadLayer := (.node layer1_1Part0520 layer1_1Part0523)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0525 : QuadLayer := (.node layer1_1Part0517 layer1_1Part0524)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0526 : QuadLayer := (.leaf (sunMask% ["4z3961/1z982/4z1569/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0527 : QuadLayer := (.leaf certificateQuadLayers1Mask466)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0528 : QuadLayer := (.node layer1_1Part0526 layer1_1Part0527)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0529 : QuadLayer := (.leaf certificateQuadLayers1Mask467)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0530 : QuadLayer := (.leaf certificateQuadLayers1Mask468)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0531 : QuadLayer := (.node layer1_1Part0529 layer1_1Part0530)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0532 : QuadLayer := (.node layer1_1Part0528 layer1_1Part0531)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0533 : QuadLayer := (.leaf (sunMask% ["4z3172/1z111/4z2422/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0534 : QuadLayer := (.leaf certificateQuadLayers1Mask469)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0535 : QuadLayer := (.node layer1_1Part0533 layer1_1Part0534)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0536 : QuadLayer := (.leaf certificateQuadLayers1Mask470)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0537 : QuadLayer := (.leaf certificateQuadLayers1Mask471)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0538 : QuadLayer := (.node layer1_1Part0536 layer1_1Part0537)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0539 : QuadLayer := (.node layer1_1Part0535 layer1_1Part0538)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0540 : QuadLayer := (.node layer1_1Part0532 layer1_1Part0539)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0541 : QuadLayer := (.node layer1_1Part0525 layer1_1Part0540)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0542 : QuadLayer := (.leaf (sunMask% ["8z33/1z6794/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0543 : QuadLayer := (.leaf (sunMask%
    ["4z1629/8z895/1z1322/8z783/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0544 : QuadLayer := (.node layer1_1Part0542 layer1_1Part0543)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0545 : QuadLayer := (.leaf (sunMask%
    ["2z1609/1z2042/8z1090/2z96/8z369/8z1448/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0546 : QuadLayer := (.leaf (sunMask% ["2z154/4z2440/1z3009/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0547 : QuadLayer := (.node layer1_1Part0545 layer1_1Part0546)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0548 : QuadLayer := (.node layer1_1Part0544 layer1_1Part0547)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0549 : QuadLayer := (.leaf (sunMask% ["4z17/1z6033/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0550 : QuadLayer := (.leaf (sunMask%
    ["2z1090/2z1091/8z379/4z47/8z967/1z2323/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0551 : QuadLayer := (.node layer1_1Part0549 layer1_1Part0550)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0552 : QuadLayer := (.leaf (sunMask%
    ["4z1183/2z730/2z2376/1z518/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0553 : QuadLayer := (.leaf (sunMask% ["2z772/1z539/2z4292/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0554 : QuadLayer := (.node layer1_1Part0552 layer1_1Part0553)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0555 : QuadLayer := (.node layer1_1Part0551 layer1_1Part0554)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0556 : QuadLayer := (.node layer1_1Part0548 layer1_1Part0555)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0557 : QuadLayer := (.leaf (sunMask% ["4z2164/2z2612/8z2009/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0558 : QuadLayer := (.leaf (sunMask%
    ["2z791/4z12/1z1042/2z3803/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0559 : QuadLayer := (.node layer1_1Part0557 layer1_1Part0558)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0560 : QuadLayer := (.leaf certificateQuadLayers1Mask472)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0561 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0562 : QuadLayer := (.node layer1_1Part0560 layer1_1Part0561)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0563 : QuadLayer := (.node layer1_1Part0559 layer1_1Part0562)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0564 : QuadLayer := (.leaf (sunMask% ["8z2579/4z521/1z2864/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0565 : QuadLayer := (.leaf certificateQuadLayers1Mask473)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0566 : QuadLayer := (.node layer1_1Part0564 layer1_1Part0565)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0567 : QuadLayer := (.leaf (sunMask% ["2z514/8z275/2z10/8z4849/"]))
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0568 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0569 : QuadLayer := (.node layer1_1Part0567 layer1_1Part0568)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0570 : QuadLayer := (.node layer1_1Part0566 layer1_1Part0569)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0571 : QuadLayer := (.node layer1_1Part0563 layer1_1Part0570)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0572 : QuadLayer := (.node layer1_1Part0556 layer1_1Part0571)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0573 : QuadLayer := (.node layer1_1Part0541 layer1_1Part0572)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0575 : QuadLayer := (.node layer1_1Part0573 layer1_1Part0574)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0577 : QuadLayer := (.node layer1_1Part0575 layer1_1Part0576)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0579 : QuadLayer := (.node layer1_1Part0577 layer1_1Part0578)
/-- Generated certificate helper. -/
noncomputable def layer1_1Part0580 : QuadLayer := (.node layer1_1Part0510 layer1_1Part0579)

/-- Generated certificate root. -/
noncomputable def L1 : QuadLayer := layer1_1Part0580

end Sun273568.Quad.Prune1
