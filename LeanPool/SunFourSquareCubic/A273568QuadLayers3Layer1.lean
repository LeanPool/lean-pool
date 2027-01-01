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

/-- Four-prime pruning layer `L1` for the quad layers3layer1 case. -/
noncomputable def layer3_1Part0000 : QuadLayer := (.leaf (sunMask%
    ["2z4841/4z6886/4z132/2z3940/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0001 : QuadLayer := (.leaf certificateQuadLayers3Mask288)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0002 : QuadLayer := (.node layer3_1Part0000 layer3_1Part0001)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0003 : QuadLayer := (.leaf certificateQuadLayers3Mask289)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0004 : QuadLayer := (.leaf certificateQuadLayers3Mask290)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0005 : QuadLayer := (.node layer3_1Part0003 layer3_1Part0004)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0006 : QuadLayer := (.node layer3_1Part0002 layer3_1Part0005)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0007 : QuadLayer := (.leaf certificateQuadLayers3Mask291)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0008 : QuadLayer := (.leaf certificateQuadLayers3Mask292)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0009 : QuadLayer := (.node layer3_1Part0007 layer3_1Part0008)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0010 : QuadLayer := (.leaf certificateQuadLayers3Mask293)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0011 : QuadLayer := (.leaf (sunMask%
    ["8z2821/4z4143/2z238/2z4632/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0012 : QuadLayer := (.node layer3_1Part0010 layer3_1Part0011)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0013 : QuadLayer := (.node layer3_1Part0009 layer3_1Part0012)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0014 : QuadLayer := (.node layer3_1Part0006 layer3_1Part0013)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0015 : QuadLayer := (.leaf (sunMask%
    ["2z2522/2z4757/8z2615/8z3137/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0016 : QuadLayer := (.leaf certificateQuadLayers3Mask294)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0017 : QuadLayer := (.node layer3_1Part0015 layer3_1Part0016)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0018 : QuadLayer := (.leaf certificateQuadLayers3Mask295)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0019 : QuadLayer := (.leaf certificateQuadLayers3Mask296)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0020 : QuadLayer := (.node layer3_1Part0018 layer3_1Part0019)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0021 : QuadLayer := (.node layer3_1Part0017 layer3_1Part0020)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0022 : QuadLayer := (.leaf certificateQuadLayers3Mask297)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0023 : QuadLayer := (.leaf certificateQuadLayers3Mask298)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0024 : QuadLayer := (.node layer3_1Part0022 layer3_1Part0023)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0025 : QuadLayer := (.leaf certificateQuadLayers3Mask299)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0026 : QuadLayer := (.leaf (sunMask%
    ["2z5418/1z673/8z53/1z10203/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0027 : QuadLayer := (.node layer3_1Part0025 layer3_1Part0026)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0028 : QuadLayer := (.node layer3_1Part0024 layer3_1Part0027)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0029 : QuadLayer := (.node layer3_1Part0021 layer3_1Part0028)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0030 : QuadLayer := (.node layer3_1Part0014 layer3_1Part0029)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0031 : QuadLayer := (.leaf (sunMask%
    ["1z250/2z1748/12z36/8z3905/2z1543/1z36/8z5998/1z2931/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0032 : QuadLayer := (.leaf (sunMask%
    ["8z1519/8z1689/1z840/2z543/4z51/4z421/4z1051/2z10511/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0033 : QuadLayer := (.node layer3_1Part0031 layer3_1Part0032)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0034 : QuadLayer := (.leaf (sunMask%
    ["1z1629/2z1908/8z3683/1z4778/2z875/1z23/1z444/1z3287/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0035 : QuadLayer := (.leaf (sunMask%
    ["1z184/8z1345/10008002z8595/4z82/4z1028/2z2462/4z2169/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0036 : QuadLayer := (.node layer3_1Part0034 layer3_1Part0035)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0037 : QuadLayer := (.node layer3_1Part0033 layer3_1Part0036)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0038 : QuadLayer := (.leaf certificateQuadLayers3Mask300)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0039 : QuadLayer := (.leaf certificateQuadLayers3Mask301)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0040 : QuadLayer := (.node layer3_1Part0038 layer3_1Part0039)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0041 : QuadLayer := (.leaf certificateQuadLayers3Mask302)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0042 : QuadLayer := (.leaf certificateQuadLayers3Mask303)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0043 : QuadLayer := (.node layer3_1Part0041 layer3_1Part0042)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0044 : QuadLayer := (.node layer3_1Part0040 layer3_1Part0043)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0045 : QuadLayer := (.node layer3_1Part0037 layer3_1Part0044)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0046 : QuadLayer := (.leaf certificateQuadLayers3Mask304)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0047 : QuadLayer := (.leaf certificateQuadLayers3Mask305)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0048 : QuadLayer := (.node layer3_1Part0046 layer3_1Part0047)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0049 : QuadLayer := (.leaf (sunMask%
    ["2z1978/4z5676/1z1040/4z760/2z4650/1z679/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0050 : QuadLayer := (.leaf certificateQuadLayers3Mask306)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0051 : QuadLayer := (.node layer3_1Part0049 layer3_1Part0050)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0052 : QuadLayer := (.node layer3_1Part0048 layer3_1Part0051)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0053 : QuadLayer := (.leaf certificateQuadLayers3Mask307)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0054 : QuadLayer := (.leaf (sunMask%
    ["2z5455/8z946/2z371/2z6043/1z2684/4z799/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0055 : QuadLayer := (.node layer3_1Part0053 layer3_1Part0054)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0056 : QuadLayer := (.leaf certificateQuadLayers3Mask308)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0057 : QuadLayer := (.leaf certificateQuadLayers3Mask309)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0058 : QuadLayer := (.node layer3_1Part0056 layer3_1Part0057)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0059 : QuadLayer := (.node layer3_1Part0055 layer3_1Part0058)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0060 : QuadLayer := (.node layer3_1Part0052 layer3_1Part0059)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0061 : QuadLayer := (.node layer3_1Part0045 layer3_1Part0060)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0062 : QuadLayer := (.node layer3_1Part0030 layer3_1Part0061)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0063 : QuadLayer := (.leaf certificateQuadLayers3Mask310)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0064 : QuadLayer := (.leaf certificateQuadLayers3Mask311)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0065 : QuadLayer := (.node layer3_1Part0063 layer3_1Part0064)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0066 : QuadLayer := (.leaf (sunMask%
    ["8z3527/4z260/4z1132/8z6805/8z1728/4z2521/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0067 : QuadLayer := (.leaf certificateQuadLayers3Mask312)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0068 : QuadLayer := (.node layer3_1Part0066 layer3_1Part0067)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0069 : QuadLayer := (.node layer3_1Part0065 layer3_1Part0068)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0070 : QuadLayer := (.leaf certificateQuadLayers3Mask313)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0071 : QuadLayer := (.leaf (sunMask%
    ["8z4169/2z598/2z1848/4z501/1z4266/4z2640/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0072 : QuadLayer := (.node layer3_1Part0070 layer3_1Part0071)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0073 : QuadLayer := (.leaf certificateQuadLayers3Mask314)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0074 : QuadLayer := (.leaf certificateQuadLayers3Mask315)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0075 : QuadLayer := (.node layer3_1Part0073 layer3_1Part0074)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0076 : QuadLayer := (.node layer3_1Part0072 layer3_1Part0075)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0077 : QuadLayer := (.node layer3_1Part0069 layer3_1Part0076)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0078 : QuadLayer := (.leaf certificateQuadLayers3Mask316)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0079 : QuadLayer := (.leaf certificateQuadLayers3Mask317)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0080 : QuadLayer := (.node layer3_1Part0078 layer3_1Part0079)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0081 : QuadLayer := (.leaf certificateQuadLayers3Mask318)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0082 : QuadLayer := (.leaf certificateQuadLayers3Mask319)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0083 : QuadLayer := (.node layer3_1Part0081 layer3_1Part0082)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0084 : QuadLayer := (.node layer3_1Part0080 layer3_1Part0083)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0085 : QuadLayer := (.leaf certificateQuadLayers3Mask320)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0086 : QuadLayer := (.leaf certificateQuadLayers3Mask321)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0087 : QuadLayer := (.node layer3_1Part0085 layer3_1Part0086)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0088 : QuadLayer := (.leaf certificateQuadLayers3Mask322)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0089 : QuadLayer := (.leaf certificateQuadLayers3Mask323)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0090 : QuadLayer := (.node layer3_1Part0088 layer3_1Part0089)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0091 : QuadLayer := (.node layer3_1Part0087 layer3_1Part0090)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0092 : QuadLayer := (.node layer3_1Part0084 layer3_1Part0091)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0093 : QuadLayer := (.node layer3_1Part0077 layer3_1Part0092)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0094 : QuadLayer := (.leaf certificateQuadLayers3Mask324)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0095 : QuadLayer := (.leaf certificateQuadLayers3Mask325)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0096 : QuadLayer := (.node layer3_1Part0094 layer3_1Part0095)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0097 : QuadLayer := (.leaf certificateQuadLayers3Mask326)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0098 : QuadLayer := (.leaf certificateQuadLayers3Mask327)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0099 : QuadLayer := (.node layer3_1Part0097 layer3_1Part0098)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0100 : QuadLayer := (.node layer3_1Part0096 layer3_1Part0099)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0101 : QuadLayer := (.leaf certificateQuadLayers3Mask328)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0102 : QuadLayer := (.leaf certificateQuadLayers3Mask329)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0103 : QuadLayer := (.node layer3_1Part0101 layer3_1Part0102)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0104 : QuadLayer := (.leaf certificateQuadLayers3Mask330)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0105 : QuadLayer := (.leaf certificateQuadLayers3Mask331)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0106 : QuadLayer := (.node layer3_1Part0104 layer3_1Part0105)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0107 : QuadLayer := (.node layer3_1Part0103 layer3_1Part0106)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0108 : QuadLayer := (.node layer3_1Part0100 layer3_1Part0107)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0109 : QuadLayer := (.leaf certificateQuadLayers3Mask332)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0110 : QuadLayer := (.leaf certificateQuadLayers3Mask333)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0111 : QuadLayer := (.node layer3_1Part0109 layer3_1Part0110)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0112 : QuadLayer := (.leaf certificateQuadLayers3Mask334)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0113 : QuadLayer := (.leaf certificateQuadLayers3Mask335)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0114 : QuadLayer := (.node layer3_1Part0112 layer3_1Part0113)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0115 : QuadLayer := (.node layer3_1Part0111 layer3_1Part0114)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0116 : QuadLayer := (.leaf certificateQuadLayers3Mask336)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0117 : QuadLayer := (.leaf certificateQuadLayers3Mask337)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0118 : QuadLayer := (.node layer3_1Part0116 layer3_1Part0117)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0119 : QuadLayer := (.leaf certificateQuadLayers3Mask338)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0120 : QuadLayer := (.leaf certificateQuadLayers3Mask339)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0121 : QuadLayer := (.node layer3_1Part0119 layer3_1Part0120)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0122 : QuadLayer := (.node layer3_1Part0118 layer3_1Part0121)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0123 : QuadLayer := (.node layer3_1Part0115 layer3_1Part0122)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0124 : QuadLayer := (.node layer3_1Part0108 layer3_1Part0123)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0125 : QuadLayer := (.node layer3_1Part0093 layer3_1Part0124)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0126 : QuadLayer := (.node layer3_1Part0062 layer3_1Part0125)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0127 : QuadLayer := (.leaf certificateQuadLayers3Mask340)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0128 : QuadLayer := (.leaf certificateQuadLayers3Mask341)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0129 : QuadLayer := (.node layer3_1Part0127 layer3_1Part0128)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0130 : QuadLayer := (.leaf certificateQuadLayers3Mask342)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0131 : QuadLayer := (.leaf certificateQuadLayers3Mask343)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0132 : QuadLayer := (.node layer3_1Part0130 layer3_1Part0131)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0133 : QuadLayer := (.node layer3_1Part0129 layer3_1Part0132)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0134 : QuadLayer := (.leaf certificateQuadLayers3Mask344)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0135 : QuadLayer := (.leaf certificateQuadLayers3Mask345)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0136 : QuadLayer := (.node layer3_1Part0134 layer3_1Part0135)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0137 : QuadLayer := (.leaf certificateQuadLayers3Mask346)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0138 : QuadLayer := (.leaf certificateQuadLayers3Mask347)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0139 : QuadLayer := (.node layer3_1Part0137 layer3_1Part0138)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0140 : QuadLayer := (.node layer3_1Part0136 layer3_1Part0139)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0141 : QuadLayer := (.node layer3_1Part0133 layer3_1Part0140)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0142 : QuadLayer := (.leaf certificateQuadLayers3Mask348)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0143 : QuadLayer := (.leaf certificateQuadLayers3Mask349)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0144 : QuadLayer := (.node layer3_1Part0142 layer3_1Part0143)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0145 : QuadLayer := (.leaf (sunMask%
    ["2z2232/1z4532/1z3258/8z3374/2z300/2z776/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0146 : QuadLayer := (.leaf certificateQuadLayers3Mask350)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0147 : QuadLayer := (.node layer3_1Part0145 layer3_1Part0146)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0148 : QuadLayer := (.node layer3_1Part0144 layer3_1Part0147)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0149 : QuadLayer := (.leaf (sunMask%
    ["1z1282/4z8085/1z3196/4z1647/1z1608/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0150 : QuadLayer := (.leaf certificateQuadLayers3Mask351)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0151 : QuadLayer := (.node layer3_1Part0149 layer3_1Part0150)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0152 : QuadLayer := (.leaf certificateQuadLayers3Mask352)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0153 : QuadLayer := (.leaf (sunMask%
    ["1z117/2z39/8z2304/1z5583/800004z48/8z5864/1z126/8z678/2z1402/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0154 : QuadLayer := (.node layer3_1Part0152 layer3_1Part0153)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0155 : QuadLayer := (.node layer3_1Part0151 layer3_1Part0154)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0156 : QuadLayer := (.node layer3_1Part0148 layer3_1Part0155)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0157 : QuadLayer := (.node layer3_1Part0141 layer3_1Part0156)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0158 : QuadLayer := (.leaf certificateQuadLayers3Mask353)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0159 : QuadLayer := (.leaf certificateQuadLayers3Mask354)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0160 : QuadLayer := (.node layer3_1Part0158 layer3_1Part0159)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0161 : QuadLayer := (.leaf certificateQuadLayers3Mask355)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0162 : QuadLayer := (.leaf certificateQuadLayers3Mask356)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0163 : QuadLayer := (.node layer3_1Part0161 layer3_1Part0162)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0164 : QuadLayer := (.node layer3_1Part0160 layer3_1Part0163)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0165 : QuadLayer := (.leaf (sunMask%
    ["4z4118/2z3212/4z726/1z2529/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0166 : QuadLayer := (.leaf (sunMask%
    ["8z2076/4z2360/1z761/8z1412/1z5935/4z120/4z3132/100"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0167 : QuadLayer := (.node layer3_1Part0165 layer3_1Part0166)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0168 : QuadLayer := (.leaf certificateQuadLayers3Mask357)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0169 : QuadLayer := (.leaf certificateQuadLayers3Mask358)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0170 : QuadLayer := (.node layer3_1Part0168 layer3_1Part0169)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0171 : QuadLayer := (.node layer3_1Part0167 layer3_1Part0170)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0172 : QuadLayer := (.node layer3_1Part0164 layer3_1Part0171)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0173 : QuadLayer := (.leaf certificateQuadLayers3Mask359)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0174 : QuadLayer := (.leaf certificateQuadLayers3Mask360)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0175 : QuadLayer := (.node layer3_1Part0173 layer3_1Part0174)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0176 : QuadLayer := (.leaf certificateQuadLayers3Mask361)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0177 : QuadLayer := (.leaf certificateQuadLayers3Mask362)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0178 : QuadLayer := (.node layer3_1Part0176 layer3_1Part0177)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0179 : QuadLayer := (.node layer3_1Part0175 layer3_1Part0178)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0180 : QuadLayer := (.leaf (sunMask%
    ["8z27/8z24/4z734/1z297/4z43/8z1587/4z1564/1z10445/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0181 : QuadLayer := (.leaf certificateQuadLayers3Mask363)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0182 : QuadLayer := (.node layer3_1Part0180 layer3_1Part0181)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0183 : QuadLayer := (.leaf certificateQuadLayers3Mask364)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0184 : QuadLayer := (.leaf (sunMask%
    ["10004z1227/2z15236/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0185 : QuadLayer := (.node layer3_1Part0183 layer3_1Part0184)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0186 : QuadLayer := (.node layer3_1Part0182 layer3_1Part0185)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0187 : QuadLayer := (.node layer3_1Part0179 layer3_1Part0186)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0188 : QuadLayer := (.node layer3_1Part0172 layer3_1Part0187)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0189 : QuadLayer := (.node layer3_1Part0157 layer3_1Part0188)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0190 : QuadLayer := (.leaf certificateQuadLayers3Mask365)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0191 : QuadLayer := (.leaf certificateQuadLayers3Mask366)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0192 : QuadLayer := (.node layer3_1Part0190 layer3_1Part0191)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0193 : QuadLayer := (.leaf certificateQuadLayers3Mask367)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0194 : QuadLayer := (.leaf certificateQuadLayers3Mask368)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0195 : QuadLayer := (.node layer3_1Part0193 layer3_1Part0194)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0196 : QuadLayer := (.node layer3_1Part0192 layer3_1Part0195)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0197 : QuadLayer := (.leaf certificateQuadLayers3Mask369)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0198 : QuadLayer := (.leaf (sunMask%
    ["2z601/8000001z2172/2z2885/1z866/2z376/2z152/1z1151/2z7947/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0199 : QuadLayer := (.node layer3_1Part0197 layer3_1Part0198)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0200 : QuadLayer := (.leaf certificateQuadLayers3Mask370)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0201 : QuadLayer := (.leaf certificateQuadLayers3Mask371)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0202 : QuadLayer := (.node layer3_1Part0200 layer3_1Part0201)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0203 : QuadLayer := (.node layer3_1Part0199 layer3_1Part0202)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0204 : QuadLayer := (.node layer3_1Part0196 layer3_1Part0203)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0205 : QuadLayer := (.leaf certificateQuadLayers3Mask372)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0206 : QuadLayer := (.leaf certificateQuadLayers3Mask373)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0207 : QuadLayer := (.node layer3_1Part0205 layer3_1Part0206)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0208 : QuadLayer := (.leaf certificateQuadLayers3Mask374)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0209 : QuadLayer := (.leaf certificateQuadLayers3Mask375)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0210 : QuadLayer := (.node layer3_1Part0208 layer3_1Part0209)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0211 : QuadLayer := (.node layer3_1Part0207 layer3_1Part0210)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0212 : QuadLayer := (.leaf certificateQuadLayers3Mask376)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0213 : QuadLayer := (.leaf certificateQuadLayers3Mask377)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0214 : QuadLayer := (.node layer3_1Part0212 layer3_1Part0213)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0215 : QuadLayer := (.leaf certificateQuadLayers3Mask378)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0216 : QuadLayer := (.leaf certificateQuadLayers3Mask379)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0217 : QuadLayer := (.node layer3_1Part0215 layer3_1Part0216)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0218 : QuadLayer := (.node layer3_1Part0214 layer3_1Part0217)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0219 : QuadLayer := (.node layer3_1Part0211 layer3_1Part0218)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0220 : QuadLayer := (.node layer3_1Part0204 layer3_1Part0219)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0221 : QuadLayer := (.leaf certificateQuadLayers3Mask380)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0222 : QuadLayer := (.leaf certificateQuadLayers3Mask381)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0223 : QuadLayer := (.node layer3_1Part0221 layer3_1Part0222)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0224 : QuadLayer := (.leaf (sunMask%
    ["4z5684/8z6790/8z2410/4z885/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0225 : QuadLayer := (.leaf (sunMask%
    ["1z3947/8z180/4z2102/8z2779/28z10/4z14/4z2065/2z814/1z1574/4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0226 : QuadLayer := (.node layer3_1Part0224 layer3_1Part0225)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0227 : QuadLayer := (.node layer3_1Part0223 layer3_1Part0226)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0228 : QuadLayer := (.leaf certificateQuadLayers3Mask382)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0229 : QuadLayer := (.leaf certificateQuadLayers3Mask383)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0230 : QuadLayer := (.node layer3_1Part0228 layer3_1Part0229)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0231 : QuadLayer := (.leaf certificateQuadLayers3Mask384)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0232 : QuadLayer := (.leaf certificateQuadLayers3Mask385)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0233 : QuadLayer := (.node layer3_1Part0231 layer3_1Part0232)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0234 : QuadLayer := (.node layer3_1Part0230 layer3_1Part0233)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0235 : QuadLayer := (.node layer3_1Part0227 layer3_1Part0234)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0236 : QuadLayer := (.leaf certificateQuadLayers3Mask386)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0237 : QuadLayer := (.leaf certificateQuadLayers3Mask387)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0238 : QuadLayer := (.node layer3_1Part0236 layer3_1Part0237)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0239 : QuadLayer := (.leaf certificateQuadLayers3Mask388)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0240 : QuadLayer := (.leaf certificateQuadLayers3Mask389)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0241 : QuadLayer := (.node layer3_1Part0239 layer3_1Part0240)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0242 : QuadLayer := (.node layer3_1Part0238 layer3_1Part0241)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0243 : QuadLayer := (.leaf certificateQuadLayers3Mask390)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0244 : QuadLayer := (.leaf certificateQuadLayers3Mask391)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0245 : QuadLayer := (.node layer3_1Part0243 layer3_1Part0244)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0246 : QuadLayer := (.leaf certificateQuadLayers3Mask392)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0247 : QuadLayer := (.leaf certificateQuadLayers3Mask393)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0248 : QuadLayer := (.node layer3_1Part0246 layer3_1Part0247)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0249 : QuadLayer := (.node layer3_1Part0245 layer3_1Part0248)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0250 : QuadLayer := (.node layer3_1Part0242 layer3_1Part0249)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0251 : QuadLayer := (.node layer3_1Part0235 layer3_1Part0250)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0252 : QuadLayer := (.node layer3_1Part0220 layer3_1Part0251)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0253 : QuadLayer := (.node layer3_1Part0189 layer3_1Part0252)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0254 : QuadLayer := (.node layer3_1Part0126 layer3_1Part0253)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0255 : QuadLayer := (.leaf certificateQuadLayers3Mask394)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0256 : QuadLayer := (.leaf certificateQuadLayers3Mask395)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0257 : QuadLayer := (.node layer3_1Part0255 layer3_1Part0256)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0258 : QuadLayer := (.leaf (sunMask%
    ["2z6293/8z1108/4z1233/4z266/2z162/1z1141/2z387/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0259 : QuadLayer := (.leaf certificateQuadLayers3Mask396)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0260 : QuadLayer := (.node layer3_1Part0258 layer3_1Part0259)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0261 : QuadLayer := (.node layer3_1Part0257 layer3_1Part0260)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0262 : QuadLayer := (.leaf certificateQuadLayers3Mask397)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0263 : QuadLayer := (.leaf (sunMask%
    ["1z863/1z1661/1z2841/4z769/4z61/8z977/1z269/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0264 : QuadLayer := (.node layer3_1Part0262 layer3_1Part0263)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0265 : QuadLayer := (.leaf certificateQuadLayers3Mask398)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0266 : QuadLayer := (.leaf certificateQuadLayers3Mask399)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0267 : QuadLayer := (.node layer3_1Part0265 layer3_1Part0266)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0268 : QuadLayer := (.node layer3_1Part0264 layer3_1Part0267)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0269 : QuadLayer := (.node layer3_1Part0261 layer3_1Part0268)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0270 : QuadLayer := (.leaf (sunMask% ["1z3976/8z6226/2z3477/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0271 : QuadLayer := (.leaf certificateQuadLayers3Mask400)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0272 : QuadLayer := (.node layer3_1Part0270 layer3_1Part0271)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0273 : QuadLayer := (.leaf certificateQuadLayers3Mask401)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0274 : QuadLayer := (.leaf certificateQuadLayers3Mask402)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0275 : QuadLayer := (.node layer3_1Part0273 layer3_1Part0274)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0276 : QuadLayer := (.node layer3_1Part0272 layer3_1Part0275)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0277 : QuadLayer := (.leaf (sunMask% ["1z2536/2z7764/4z5209/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0278 : QuadLayer := (.leaf certificateQuadLayers3Mask403)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0279 : QuadLayer := (.node layer3_1Part0277 layer3_1Part0278)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0280 : QuadLayer := (.leaf certificateQuadLayers3Mask404)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0281 : QuadLayer := (.leaf certificateQuadLayers3Mask405)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0282 : QuadLayer := (.node layer3_1Part0280 layer3_1Part0281)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0283 : QuadLayer := (.node layer3_1Part0279 layer3_1Part0282)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0284 : QuadLayer := (.node layer3_1Part0276 layer3_1Part0283)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0285 : QuadLayer := (.node layer3_1Part0269 layer3_1Part0284)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0286 : QuadLayer := (.leaf certificateQuadLayers3Mask406)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0287 : QuadLayer := (.leaf certificateQuadLayers3Mask407)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0288 : QuadLayer := (.node layer3_1Part0286 layer3_1Part0287)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0289 : QuadLayer := (.leaf certificateQuadLayers3Mask408)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0290 : QuadLayer := (.leaf certificateQuadLayers3Mask409)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0291 : QuadLayer := (.node layer3_1Part0289 layer3_1Part0290)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0292 : QuadLayer := (.node layer3_1Part0288 layer3_1Part0291)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0293 : QuadLayer := (.leaf (sunMask% ["1z564/2z6107/8z860/1z673/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0294 : QuadLayer := (.leaf (sunMask%
    ["1z12/2z1019/8z146/2z3415/1z62/1z789/1z1315/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0295 : QuadLayer := (.node layer3_1Part0293 layer3_1Part0294)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0296 : QuadLayer := (.leaf (sunMask%
    ["2z7007/2z2635/4z945/8z2002/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0297 : QuadLayer := (.leaf (sunMask%
    ["4z33/8z1249/8z143/2z5127/2z352/1z77/2z2083/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0298 : QuadLayer := (.node layer3_1Part0296 layer3_1Part0297)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0299 : QuadLayer := (.node layer3_1Part0295 layer3_1Part0298)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0300 : QuadLayer := (.node layer3_1Part0292 layer3_1Part0299)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0301 : QuadLayer := (.leaf certificateQuadLayers3Mask410)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0302 : QuadLayer := (.leaf certificateQuadLayers3Mask411)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0303 : QuadLayer := (.node layer3_1Part0301 layer3_1Part0302)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0304 : QuadLayer := (.leaf certificateQuadLayers3Mask412)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0305 : QuadLayer := (.leaf certificateQuadLayers3Mask413)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0306 : QuadLayer := (.node layer3_1Part0304 layer3_1Part0305)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0307 : QuadLayer := (.node layer3_1Part0303 layer3_1Part0306)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0308 : QuadLayer := (.leaf certificateQuadLayers3Mask414)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0309 : QuadLayer := (.leaf certificateQuadLayers3Mask415)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0310 : QuadLayer := (.node layer3_1Part0308 layer3_1Part0309)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0311 : QuadLayer := (.leaf certificateQuadLayers3Mask416)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0312 : QuadLayer := (.leaf certificateQuadLayers3Mask417)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0313 : QuadLayer := (.node layer3_1Part0311 layer3_1Part0312)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0314 : QuadLayer := (.node layer3_1Part0310 layer3_1Part0313)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0315 : QuadLayer := (.node layer3_1Part0307 layer3_1Part0314)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0316 : QuadLayer := (.node layer3_1Part0300 layer3_1Part0315)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0317 : QuadLayer := (.node layer3_1Part0285 layer3_1Part0316)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0318 : QuadLayer := (.leaf certificateQuadLayers3Mask418)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0319 : QuadLayer := (.leaf certificateQuadLayers3Mask419)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0320 : QuadLayer := (.node layer3_1Part0318 layer3_1Part0319)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0321 : QuadLayer := (.leaf certificateQuadLayers3Mask420)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0322 : QuadLayer := (.leaf (sunMask%
    ["8z539/2z319/8z4513/8z2533/48z101/84z543/1z3055/4z1312/2z2931/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0323 : QuadLayer := (.node layer3_1Part0321 layer3_1Part0322)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0324 : QuadLayer := (.node layer3_1Part0320 layer3_1Part0323)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0325 : QuadLayer := (.leaf certificateQuadLayers3Mask421)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0326 : QuadLayer := (.leaf (sunMask%
    ["1z974/1z494/2z1831/4z5988/48z108/802z325/8z1178/4z902/8z2923/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0327 : QuadLayer := (.node layer3_1Part0325 layer3_1Part0326)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0328 : QuadLayer := (.leaf certificateQuadLayers3Mask422)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0329 : QuadLayer := (.leaf certificateQuadLayers3Mask423)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0330 : QuadLayer := (.node layer3_1Part0328 layer3_1Part0329)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0331 : QuadLayer := (.node layer3_1Part0327 layer3_1Part0330)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0332 : QuadLayer := (.node layer3_1Part0324 layer3_1Part0331)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0333 : QuadLayer := (.leaf certificateQuadLayers3Mask424)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0334 : QuadLayer := (.leaf (sunMask%
    ["4108z32/108000004z4584/2z4496/1z92/2z2810/1z243/8z1589/4z443/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0335 : QuadLayer := (.node layer3_1Part0333 layer3_1Part0334)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0336 : QuadLayer := (.leaf certificateQuadLayers3Mask425)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0337 : QuadLayer := (.leaf certificateQuadLayers3Mask426)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0338 : QuadLayer := (.node layer3_1Part0336 layer3_1Part0337)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0339 : QuadLayer := (.node layer3_1Part0335 layer3_1Part0338)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0340 : QuadLayer := (.leaf certificateQuadLayers3Mask427)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0341 : QuadLayer := (.leaf (sunMask%
    ["21z1469/4z3374/8z38/1z3618/2z1562/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0342 : QuadLayer := (.node layer3_1Part0340 layer3_1Part0341)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0343 : QuadLayer := (.leaf certificateQuadLayers3Mask428)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0344 : QuadLayer := (.leaf (sunMask%
    ["1z479/2000000001z1620/1z1407/4z3786/1z3477/4z2919/4z806/4z591/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0345 : QuadLayer := (.node layer3_1Part0343 layer3_1Part0344)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0346 : QuadLayer := (.node layer3_1Part0342 layer3_1Part0345)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0347 : QuadLayer := (.node layer3_1Part0339 layer3_1Part0346)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0348 : QuadLayer := (.node layer3_1Part0332 layer3_1Part0347)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0349 : QuadLayer := (.leaf certificateQuadLayers3Mask429)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0350 : QuadLayer := (.leaf certificateQuadLayers3Mask430)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0351 : QuadLayer := (.node layer3_1Part0349 layer3_1Part0350)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0352 : QuadLayer := (.leaf certificateQuadLayers3Mask431)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0353 : QuadLayer := (.leaf (sunMask%
    ["400000002z1166/8z7639/8z2438/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0354 : QuadLayer := (.node layer3_1Part0352 layer3_1Part0353)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0355 : QuadLayer := (.node layer3_1Part0351 layer3_1Part0354)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0356 : QuadLayer := (.leaf certificateQuadLayers3Mask432)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0357 : QuadLayer := (.leaf certificateQuadLayers3Mask433)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0358 : QuadLayer := (.node layer3_1Part0356 layer3_1Part0357)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0359 : QuadLayer := (.leaf certificateQuadLayers3Mask434)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0360 : QuadLayer := (.leaf certificateQuadLayers3Mask435)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0361 : QuadLayer := (.node layer3_1Part0359 layer3_1Part0360)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0362 : QuadLayer := (.node layer3_1Part0358 layer3_1Part0361)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0363 : QuadLayer := (.node layer3_1Part0355 layer3_1Part0362)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0364 : QuadLayer := (.leaf certificateQuadLayers3Mask436)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0365 : QuadLayer := (.leaf certificateQuadLayers3Mask437)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0366 : QuadLayer := (.node layer3_1Part0364 layer3_1Part0365)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0367 : QuadLayer := (.leaf certificateQuadLayers3Mask438)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0368 : QuadLayer := (.leaf certificateQuadLayers3Mask439)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0369 : QuadLayer := (.node layer3_1Part0367 layer3_1Part0368)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0370 : QuadLayer := (.node layer3_1Part0366 layer3_1Part0369)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0371 : QuadLayer := (.leaf certificateQuadLayers3Mask440)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0372 : QuadLayer := (.leaf (sunMask%
    ["2z2701/8z901/2z2280/1z44/1z1921/8z20/4z4011/8z2609/1z928/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0373 : QuadLayer := (.node layer3_1Part0371 layer3_1Part0372)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0374 : QuadLayer := (.leaf certificateQuadLayers3Mask441)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0375 : QuadLayer := (.leaf certificateQuadLayers3Mask442)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0376 : QuadLayer := (.node layer3_1Part0374 layer3_1Part0375)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0377 : QuadLayer := (.node layer3_1Part0373 layer3_1Part0376)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0378 : QuadLayer := (.node layer3_1Part0370 layer3_1Part0377)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0379 : QuadLayer := (.node layer3_1Part0363 layer3_1Part0378)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0380 : QuadLayer := (.node layer3_1Part0348 layer3_1Part0379)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0381 : QuadLayer := (.node layer3_1Part0317 layer3_1Part0380)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0382 : QuadLayer := (.leaf certificateQuadLayers3Mask443)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0383 : QuadLayer := (.leaf certificateQuadLayers3Mask444)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0384 : QuadLayer := (.node layer3_1Part0382 layer3_1Part0383)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0385 : QuadLayer := (.leaf (sunMask%
    ["1z937/4z6259/2z434/2z1013/1z3128/8z154/1z327/1z1268/8z955/1z1957/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0386 : QuadLayer := (.leaf certificateQuadLayers3Mask445)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0387 : QuadLayer := (.node layer3_1Part0385 layer3_1Part0386)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0388 : QuadLayer := (.node layer3_1Part0384 layer3_1Part0387)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0389 : QuadLayer := (.leaf certificateQuadLayers3Mask446)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0390 : QuadLayer := (.leaf certificateQuadLayers3Mask447)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0391 : QuadLayer := (.node layer3_1Part0389 layer3_1Part0390)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0392 : QuadLayer := (.leaf certificateQuadLayers3Mask448)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0393 : QuadLayer := (.leaf certificateQuadLayers3Mask449)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0394 : QuadLayer := (.node layer3_1Part0392 layer3_1Part0393)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0395 : QuadLayer := (.node layer3_1Part0391 layer3_1Part0394)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0396 : QuadLayer := (.node layer3_1Part0388 layer3_1Part0395)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0397 : QuadLayer := (.leaf (sunMask%
    ["1z910/1z211/4z329/8z1051/2z1349/81z41/1z7565/2z4183/2z51/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0398 : QuadLayer := (.leaf (sunMask%
    ["1z893/1z5420/2z1950/1z7433/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0399 : QuadLayer := (.node layer3_1Part0397 layer3_1Part0398)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0400 : QuadLayer := (.leaf (sunMask%
    ["2z333/1z202/2z739/1z337/1z2855/4z7709/2004z13/8z3485/4z520/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0401 : QuadLayer := (.leaf (sunMask%
    ["1z1197/2z2273/4z5975/1z5141/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0402 : QuadLayer := (.node layer3_1Part0400 layer3_1Part0401)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0403 : QuadLayer := (.node layer3_1Part0399 layer3_1Part0402)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0404 : QuadLayer := (.leaf (sunMask%
    ["8z512/8z1292/4z305/4z239/1z5202/1z217/4z580/1z2803/8z1943/8z969/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0405 : QuadLayer := (.leaf certificateQuadLayers3Mask450)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0406 : QuadLayer := (.node layer3_1Part0404 layer3_1Part0405)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0407 : QuadLayer := (.leaf certificateQuadLayers3Mask451)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0408 : QuadLayer := (.leaf certificateQuadLayers3Mask452)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0409 : QuadLayer := (.node layer3_1Part0407 layer3_1Part0408)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0410 : QuadLayer := (.node layer3_1Part0406 layer3_1Part0409)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0411 : QuadLayer := (.node layer3_1Part0403 layer3_1Part0410)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0412 : QuadLayer := (.node layer3_1Part0396 layer3_1Part0411)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0413 : QuadLayer := (.leaf certificateQuadLayers3Mask453)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0414 : QuadLayer := (.leaf certificateQuadLayers3Mask454)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0415 : QuadLayer := (.node layer3_1Part0413 layer3_1Part0414)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0416 : QuadLayer := (.leaf certificateQuadLayers3Mask455)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0417 : QuadLayer := (.leaf (sunMask%
    ["1z4073/8z7718/4z1055/1z1740/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0418 : QuadLayer := (.node layer3_1Part0416 layer3_1Part0417)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0419 : QuadLayer := (.node layer3_1Part0415 layer3_1Part0418)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0420 : QuadLayer := (.leaf certificateQuadLayers3Mask456)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0421 : QuadLayer := (.leaf (sunMask%
    ["1z11829/4z1629/4z1476/2z762/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0422 : QuadLayer := (.node layer3_1Part0420 layer3_1Part0421)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0423 : QuadLayer := (.leaf certificateQuadLayers3Mask457)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0424 : QuadLayer := (.leaf certificateQuadLayers3Mask458)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0425 : QuadLayer := (.node layer3_1Part0423 layer3_1Part0424)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0426 : QuadLayer := (.node layer3_1Part0422 layer3_1Part0425)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0427 : QuadLayer := (.node layer3_1Part0419 layer3_1Part0426)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0428 : QuadLayer := (.leaf certificateQuadLayers3Mask459)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0429 : QuadLayer := (.leaf certificateQuadLayers3Mask460)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0430 : QuadLayer := (.node layer3_1Part0428 layer3_1Part0429)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0431 : QuadLayer := (.leaf certificateQuadLayers3Mask461)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0432 : QuadLayer := (.leaf certificateQuadLayers3Mask462)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0433 : QuadLayer := (.node layer3_1Part0431 layer3_1Part0432)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0434 : QuadLayer := (.node layer3_1Part0430 layer3_1Part0433)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0435 : QuadLayer := (.leaf certificateQuadLayers3Mask463)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0436 : QuadLayer := (.leaf certificateQuadLayers3Mask464)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0437 : QuadLayer := (.node layer3_1Part0435 layer3_1Part0436)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0438 : QuadLayer := (.leaf certificateQuadLayers3Mask465)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0439 : QuadLayer := (.leaf certificateQuadLayers3Mask466)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0440 : QuadLayer := (.node layer3_1Part0438 layer3_1Part0439)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0441 : QuadLayer := (.node layer3_1Part0437 layer3_1Part0440)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0442 : QuadLayer := (.node layer3_1Part0434 layer3_1Part0441)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0443 : QuadLayer := (.node layer3_1Part0427 layer3_1Part0442)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0444 : QuadLayer := (.node layer3_1Part0412 layer3_1Part0443)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0445 : QuadLayer := (.leaf certificateQuadLayers3Mask467)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0446 : QuadLayer := (.leaf certificateQuadLayers3Mask468)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0447 : QuadLayer := (.node layer3_1Part0445 layer3_1Part0446)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0448 : QuadLayer := (.leaf certificateQuadLayers3Mask469)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0449 : QuadLayer := (.leaf certificateQuadLayers3Mask470)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0450 : QuadLayer := (.node layer3_1Part0448 layer3_1Part0449)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0451 : QuadLayer := (.node layer3_1Part0447 layer3_1Part0450)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0452 : QuadLayer := (.leaf certificateQuadLayers3Mask471)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0453 : QuadLayer := (.leaf certificateQuadLayers3Mask472)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0454 : QuadLayer := (.node layer3_1Part0452 layer3_1Part0453)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0455 : QuadLayer := (.leaf certificateQuadLayers3Mask473)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0456 : QuadLayer := (.leaf certificateQuadLayers3Mask474)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0457 : QuadLayer := (.node layer3_1Part0455 layer3_1Part0456)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0458 : QuadLayer := (.node layer3_1Part0454 layer3_1Part0457)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0459 : QuadLayer := (.node layer3_1Part0451 layer3_1Part0458)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0460 : QuadLayer := (.leaf (sunMask%
    ["8z982/2z9218/8z697/8z5712/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0461 : QuadLayer := (.leaf (sunMask%
    ["1z1158/8z3098/2z53/4z13/1z6326/8z2961/4z636/1z434/1z100/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0462 : QuadLayer := (.node layer3_1Part0460 layer3_1Part0461)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0463 : QuadLayer := (.leaf certificateQuadLayers3Mask475)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0464 : QuadLayer := (.leaf certificateQuadLayers3Mask476)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0465 : QuadLayer := (.node layer3_1Part0463 layer3_1Part0464)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0466 : QuadLayer := (.node layer3_1Part0462 layer3_1Part0465)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0467 : QuadLayer := (.leaf certificateQuadLayers3Mask477)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0468 : QuadLayer := (.leaf certificateQuadLayers3Mask478)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0469 : QuadLayer := (.node layer3_1Part0467 layer3_1Part0468)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0470 : QuadLayer := (.leaf certificateQuadLayers3Mask479)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0471 : QuadLayer := (.leaf certificateQuadLayers3Mask480)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0472 : QuadLayer := (.node layer3_1Part0470 layer3_1Part0471)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0473 : QuadLayer := (.node layer3_1Part0469 layer3_1Part0472)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0474 : QuadLayer := (.node layer3_1Part0466 layer3_1Part0473)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0475 : QuadLayer := (.node layer3_1Part0459 layer3_1Part0474)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0476 : QuadLayer := (.leaf certificateQuadLayers3Mask481)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0477 : QuadLayer := (.leaf certificateQuadLayers3Mask482)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0478 : QuadLayer := (.node layer3_1Part0476 layer3_1Part0477)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0479 : QuadLayer := (.leaf (sunMask%
    ["8z72/4z198/2z490/8z3966/4z2474/4z1795/2z15/2z4007/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0480 : QuadLayer := (.leaf certificateQuadLayers3Mask483)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0481 : QuadLayer := (.node layer3_1Part0479 layer3_1Part0480)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0482 : QuadLayer := (.node layer3_1Part0478 layer3_1Part0481)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0483 : QuadLayer := (.leaf certificateQuadLayers3Mask484)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0484 : QuadLayer := (.leaf certificateQuadLayers3Mask485)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0485 : QuadLayer := (.node layer3_1Part0483 layer3_1Part0484)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0486 : QuadLayer := (.leaf certificateQuadLayers3Mask486)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0487 : QuadLayer := (.leaf certificateQuadLayers3Mask487)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0488 : QuadLayer := (.node layer3_1Part0486 layer3_1Part0487)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0489 : QuadLayer := (.node layer3_1Part0485 layer3_1Part0488)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0490 : QuadLayer := (.node layer3_1Part0482 layer3_1Part0489)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0491 : QuadLayer := (.leaf (sunMask%
    ["4z8488/4z2321/2z140/1z1408/8z46/1z2284/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0492 : QuadLayer := (.leaf certificateQuadLayers3Mask488)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0493 : QuadLayer := (.node layer3_1Part0491 layer3_1Part0492)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0494 : QuadLayer := (.leaf certificateQuadLayers3Mask489)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0495 : QuadLayer := (.leaf certificateQuadLayers3Mask490)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0496 : QuadLayer := (.node layer3_1Part0494 layer3_1Part0495)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0497 : QuadLayer := (.node layer3_1Part0493 layer3_1Part0496)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0498 : QuadLayer := (.leaf certificateQuadLayers3Mask491)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0499 : QuadLayer := (.leaf certificateQuadLayers3Mask492)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0500 : QuadLayer := (.node layer3_1Part0498 layer3_1Part0499)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0501 : QuadLayer := (.leaf certificateQuadLayers3Mask493)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0502 : QuadLayer := (.leaf certificateQuadLayers3Mask494)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0503 : QuadLayer := (.node layer3_1Part0501 layer3_1Part0502)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0504 : QuadLayer := (.node layer3_1Part0500 layer3_1Part0503)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0505 : QuadLayer := (.node layer3_1Part0497 layer3_1Part0504)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0506 : QuadLayer := (.node layer3_1Part0490 layer3_1Part0505)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0507 : QuadLayer := (.node layer3_1Part0475 layer3_1Part0506)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0508 : QuadLayer := (.node layer3_1Part0444 layer3_1Part0507)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0509 : QuadLayer := (.node layer3_1Part0381 layer3_1Part0508)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0510 : QuadLayer := (.node layer3_1Part0254 layer3_1Part0509)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0511 : QuadLayer := (.leaf certificateQuadLayers3Mask495)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0512 : QuadLayer := (.leaf (sunMask%
    ["4z294/1z46/8z2160/8z472/8z2572/1z478/8z256/1z1323/8z1784/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0513 : QuadLayer := (.node layer3_1Part0511 layer3_1Part0512)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0514 : QuadLayer := (.leaf certificateQuadLayers3Mask496)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0515 : QuadLayer := (.leaf certificateQuadLayers3Mask497)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0516 : QuadLayer := (.node layer3_1Part0514 layer3_1Part0515)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0517 : QuadLayer := (.node layer3_1Part0513 layer3_1Part0516)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0518 : QuadLayer := (.leaf certificateQuadLayers3Mask498)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0519 : QuadLayer := (.leaf certificateQuadLayers3Mask499)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0520 : QuadLayer := (.node layer3_1Part0518 layer3_1Part0519)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0521 : QuadLayer := (.leaf certificateQuadLayers3Mask500)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0522 : QuadLayer := (.leaf certificateQuadLayers3Mask501)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0523 : QuadLayer := (.node layer3_1Part0521 layer3_1Part0522)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0524 : QuadLayer := (.node layer3_1Part0520 layer3_1Part0523)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0525 : QuadLayer := (.node layer3_1Part0517 layer3_1Part0524)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0526 : QuadLayer := (.leaf certificateQuadLayers3Mask502)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0527 : QuadLayer := (.leaf certificateQuadLayers3Mask503)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0528 : QuadLayer := (.node layer3_1Part0526 layer3_1Part0527)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0529 : QuadLayer := (.leaf certificateQuadLayers3Mask504)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0530 : QuadLayer := (.leaf certificateQuadLayers3Mask505)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0531 : QuadLayer := (.node layer3_1Part0529 layer3_1Part0530)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0532 : QuadLayer := (.node layer3_1Part0528 layer3_1Part0531)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0533 : QuadLayer := (.leaf certificateQuadLayers3Mask506)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0534 : QuadLayer := (.leaf certificateQuadLayers3Mask507)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0535 : QuadLayer := (.node layer3_1Part0533 layer3_1Part0534)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0536 : QuadLayer := (.leaf certificateQuadLayers3Mask508)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0537 : QuadLayer := (.leaf certificateQuadLayers3Mask509)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0538 : QuadLayer := (.node layer3_1Part0536 layer3_1Part0537)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0539 : QuadLayer := (.node layer3_1Part0535 layer3_1Part0538)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0540 : QuadLayer := (.node layer3_1Part0532 layer3_1Part0539)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0541 : QuadLayer := (.node layer3_1Part0525 layer3_1Part0540)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0542 : QuadLayer := (.leaf (sunMask%
    ["4z106/2z10559/2z608/8z897/4z3845/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0543 : QuadLayer := (.leaf (sunMask%
    ["2z10127/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0544 : QuadLayer := (.node layer3_1Part0542 layer3_1Part0543)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0545 : QuadLayer := (.leaf certificateQuadLayers3Mask510)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0546 : QuadLayer := (.leaf (sunMask%
    ["1z1679/4z8648/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0547 : QuadLayer := (.node layer3_1Part0545 layer3_1Part0546)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0548 : QuadLayer := (.node layer3_1Part0544 layer3_1Part0547)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0549 : QuadLayer := (.leaf (sunMask%
    ["8z641/2z5938/8z2341/8z2184/1z3497/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0550 : QuadLayer := (.leaf certificateQuadLayers3Mask511)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0551 : QuadLayer := (.node layer3_1Part0549 layer3_1Part0550)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0552 : QuadLayer := (.leaf (sunMask% ["1z6323/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0553 : QuadLayer := (.leaf (sunMask% ["1z5195/4z6296/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0554 : QuadLayer := (.node layer3_1Part0552 layer3_1Part0553)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0555 : QuadLayer := (.node layer3_1Part0551 layer3_1Part0554)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0556 : QuadLayer := (.node layer3_1Part0548 layer3_1Part0555)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0557 : QuadLayer := (.leaf certificateQuadLayers3Mask512)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0558 : QuadLayer := (.leaf certificateQuadLayers3Mask513)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0559 : QuadLayer := (.node layer3_1Part0557 layer3_1Part0558)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0560 : QuadLayer := (.leaf certificateQuadLayers3Mask514)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0561 : QuadLayer := (.leaf (sunMask%
    ["3z6067/1z252/8z4356/4z1603/2z27/8004z903/2z1544/1z274/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0562 : QuadLayer := (.node layer3_1Part0560 layer3_1Part0561)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0563 : QuadLayer := (.node layer3_1Part0559 layer3_1Part0562)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0564 : QuadLayer := (.leaf certificateQuadLayers3Mask515)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0565 : QuadLayer := (.leaf certificateQuadLayers3Mask516)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0566 : QuadLayer := (.node layer3_1Part0564 layer3_1Part0565)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0567 : QuadLayer := (.leaf certificateQuadLayers3Mask517)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0568 : QuadLayer := (.leaf (sunMask%
    ["22z1500/1z159/2z4138/1z4853/4z38/cz1542/1z781/4z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0569 : QuadLayer := (.node layer3_1Part0567 layer3_1Part0568)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0570 : QuadLayer := (.node layer3_1Part0566 layer3_1Part0569)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0571 : QuadLayer := (.node layer3_1Part0563 layer3_1Part0570)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0572 : QuadLayer := (.node layer3_1Part0556 layer3_1Part0571)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0573 : QuadLayer := (.node layer3_1Part0541 layer3_1Part0572)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0575 : QuadLayer := (.node layer3_1Part0573 layer3_1Part0574)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0577 : QuadLayer := (.node layer3_1Part0575 layer3_1Part0576)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0579 : QuadLayer := (.node layer3_1Part0577 layer3_1Part0578)
/-- Generated certificate helper. -/
noncomputable def layer3_1Part0580 : QuadLayer := (.node layer3_1Part0510 layer3_1Part0579)

/-- Generated certificate root. -/
noncomputable def L1 : QuadLayer := layer3_1Part0580

end Sun273568.Quad.Prune3
