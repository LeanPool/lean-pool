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
noncomputable def layer3_1_part_0000 : QuadLayer := (.leaf (sunMask%
    ["2z4841/4z6886/4z132/2z3940/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0001 : QuadLayer := (.leaf certificateQuadLayers3Mask288)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0002 : QuadLayer := (.node layer3_1_part_0000 layer3_1_part_0001)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0003 : QuadLayer := (.leaf certificateQuadLayers3Mask289)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0004 : QuadLayer := (.leaf certificateQuadLayers3Mask290)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0005 : QuadLayer := (.node layer3_1_part_0003 layer3_1_part_0004)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0006 : QuadLayer := (.node layer3_1_part_0002 layer3_1_part_0005)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0007 : QuadLayer := (.leaf certificateQuadLayers3Mask291)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0008 : QuadLayer := (.leaf certificateQuadLayers3Mask292)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0009 : QuadLayer := (.node layer3_1_part_0007 layer3_1_part_0008)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0010 : QuadLayer := (.leaf certificateQuadLayers3Mask293)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0011 : QuadLayer := (.leaf (sunMask%
    ["8z2821/4z4143/2z238/2z4632/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0012 : QuadLayer := (.node layer3_1_part_0010 layer3_1_part_0011)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0013 : QuadLayer := (.node layer3_1_part_0009 layer3_1_part_0012)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0014 : QuadLayer := (.node layer3_1_part_0006 layer3_1_part_0013)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0015 : QuadLayer := (.leaf (sunMask%
    ["2z2522/2z4757/8z2615/8z3137/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0016 : QuadLayer := (.leaf certificateQuadLayers3Mask294)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0017 : QuadLayer := (.node layer3_1_part_0015 layer3_1_part_0016)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0018 : QuadLayer := (.leaf certificateQuadLayers3Mask295)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0019 : QuadLayer := (.leaf certificateQuadLayers3Mask296)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0020 : QuadLayer := (.node layer3_1_part_0018 layer3_1_part_0019)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0021 : QuadLayer := (.node layer3_1_part_0017 layer3_1_part_0020)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0022 : QuadLayer := (.leaf certificateQuadLayers3Mask297)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0023 : QuadLayer := (.leaf certificateQuadLayers3Mask298)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0024 : QuadLayer := (.node layer3_1_part_0022 layer3_1_part_0023)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0025 : QuadLayer := (.leaf certificateQuadLayers3Mask299)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0026 : QuadLayer := (.leaf (sunMask%
    ["2z5418/1z673/8z53/1z10203/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0027 : QuadLayer := (.node layer3_1_part_0025 layer3_1_part_0026)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0028 : QuadLayer := (.node layer3_1_part_0024 layer3_1_part_0027)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0029 : QuadLayer := (.node layer3_1_part_0021 layer3_1_part_0028)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0030 : QuadLayer := (.node layer3_1_part_0014 layer3_1_part_0029)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0031 : QuadLayer := (.leaf (sunMask%
    ["1z250/2z1748/12z36/8z3905/2z1543/1z36/8z5998/1z2931/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0032 : QuadLayer := (.leaf (sunMask%
    ["8z1519/8z1689/1z840/2z543/4z51/4z421/4z1051/2z10511/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0033 : QuadLayer := (.node layer3_1_part_0031 layer3_1_part_0032)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0034 : QuadLayer := (.leaf (sunMask%
    ["1z1629/2z1908/8z3683/1z4778/2z875/1z23/1z444/1z3287/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0035 : QuadLayer := (.leaf (sunMask%
    ["1z184/8z1345/10008002z8595/4z82/4z1028/2z2462/4z2169/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0036 : QuadLayer := (.node layer3_1_part_0034 layer3_1_part_0035)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0037 : QuadLayer := (.node layer3_1_part_0033 layer3_1_part_0036)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0038 : QuadLayer := (.leaf certificateQuadLayers3Mask300)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0039 : QuadLayer := (.leaf certificateQuadLayers3Mask301)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0040 : QuadLayer := (.node layer3_1_part_0038 layer3_1_part_0039)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0041 : QuadLayer := (.leaf certificateQuadLayers3Mask302)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0042 : QuadLayer := (.leaf certificateQuadLayers3Mask303)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0043 : QuadLayer := (.node layer3_1_part_0041 layer3_1_part_0042)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0044 : QuadLayer := (.node layer3_1_part_0040 layer3_1_part_0043)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0045 : QuadLayer := (.node layer3_1_part_0037 layer3_1_part_0044)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0046 : QuadLayer := (.leaf certificateQuadLayers3Mask304)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0047 : QuadLayer := (.leaf certificateQuadLayers3Mask305)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0048 : QuadLayer := (.node layer3_1_part_0046 layer3_1_part_0047)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0049 : QuadLayer := (.leaf (sunMask%
    ["2z1978/4z5676/1z1040/4z760/2z4650/1z679/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0050 : QuadLayer := (.leaf certificateQuadLayers3Mask306)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0051 : QuadLayer := (.node layer3_1_part_0049 layer3_1_part_0050)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0052 : QuadLayer := (.node layer3_1_part_0048 layer3_1_part_0051)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0053 : QuadLayer := (.leaf certificateQuadLayers3Mask307)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0054 : QuadLayer := (.leaf (sunMask%
    ["2z5455/8z946/2z371/2z6043/1z2684/4z799/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0055 : QuadLayer := (.node layer3_1_part_0053 layer3_1_part_0054)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0056 : QuadLayer := (.leaf certificateQuadLayers3Mask308)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0057 : QuadLayer := (.leaf certificateQuadLayers3Mask309)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0058 : QuadLayer := (.node layer3_1_part_0056 layer3_1_part_0057)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0059 : QuadLayer := (.node layer3_1_part_0055 layer3_1_part_0058)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0060 : QuadLayer := (.node layer3_1_part_0052 layer3_1_part_0059)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0061 : QuadLayer := (.node layer3_1_part_0045 layer3_1_part_0060)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0062 : QuadLayer := (.node layer3_1_part_0030 layer3_1_part_0061)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0063 : QuadLayer := (.leaf certificateQuadLayers3Mask310)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0064 : QuadLayer := (.leaf certificateQuadLayers3Mask311)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0065 : QuadLayer := (.node layer3_1_part_0063 layer3_1_part_0064)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0066 : QuadLayer := (.leaf (sunMask%
    ["8z3527/4z260/4z1132/8z6805/8z1728/4z2521/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0067 : QuadLayer := (.leaf certificateQuadLayers3Mask312)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0068 : QuadLayer := (.node layer3_1_part_0066 layer3_1_part_0067)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0069 : QuadLayer := (.node layer3_1_part_0065 layer3_1_part_0068)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0070 : QuadLayer := (.leaf certificateQuadLayers3Mask313)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0071 : QuadLayer := (.leaf (sunMask%
    ["8z4169/2z598/2z1848/4z501/1z4266/4z2640/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0072 : QuadLayer := (.node layer3_1_part_0070 layer3_1_part_0071)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0073 : QuadLayer := (.leaf certificateQuadLayers3Mask314)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0074 : QuadLayer := (.leaf certificateQuadLayers3Mask315)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0075 : QuadLayer := (.node layer3_1_part_0073 layer3_1_part_0074)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0076 : QuadLayer := (.node layer3_1_part_0072 layer3_1_part_0075)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0077 : QuadLayer := (.node layer3_1_part_0069 layer3_1_part_0076)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0078 : QuadLayer := (.leaf certificateQuadLayers3Mask316)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0079 : QuadLayer := (.leaf certificateQuadLayers3Mask317)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0080 : QuadLayer := (.node layer3_1_part_0078 layer3_1_part_0079)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0081 : QuadLayer := (.leaf certificateQuadLayers3Mask318)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0082 : QuadLayer := (.leaf certificateQuadLayers3Mask319)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0083 : QuadLayer := (.node layer3_1_part_0081 layer3_1_part_0082)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0084 : QuadLayer := (.node layer3_1_part_0080 layer3_1_part_0083)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0085 : QuadLayer := (.leaf certificateQuadLayers3Mask320)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0086 : QuadLayer := (.leaf certificateQuadLayers3Mask321)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0087 : QuadLayer := (.node layer3_1_part_0085 layer3_1_part_0086)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0088 : QuadLayer := (.leaf certificateQuadLayers3Mask322)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0089 : QuadLayer := (.leaf certificateQuadLayers3Mask323)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0090 : QuadLayer := (.node layer3_1_part_0088 layer3_1_part_0089)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0091 : QuadLayer := (.node layer3_1_part_0087 layer3_1_part_0090)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0092 : QuadLayer := (.node layer3_1_part_0084 layer3_1_part_0091)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0093 : QuadLayer := (.node layer3_1_part_0077 layer3_1_part_0092)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0094 : QuadLayer := (.leaf certificateQuadLayers3Mask324)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0095 : QuadLayer := (.leaf certificateQuadLayers3Mask325)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0096 : QuadLayer := (.node layer3_1_part_0094 layer3_1_part_0095)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0097 : QuadLayer := (.leaf certificateQuadLayers3Mask326)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0098 : QuadLayer := (.leaf certificateQuadLayers3Mask327)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0099 : QuadLayer := (.node layer3_1_part_0097 layer3_1_part_0098)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0100 : QuadLayer := (.node layer3_1_part_0096 layer3_1_part_0099)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0101 : QuadLayer := (.leaf certificateQuadLayers3Mask328)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0102 : QuadLayer := (.leaf certificateQuadLayers3Mask329)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0103 : QuadLayer := (.node layer3_1_part_0101 layer3_1_part_0102)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0104 : QuadLayer := (.leaf certificateQuadLayers3Mask330)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0105 : QuadLayer := (.leaf certificateQuadLayers3Mask331)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0106 : QuadLayer := (.node layer3_1_part_0104 layer3_1_part_0105)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0107 : QuadLayer := (.node layer3_1_part_0103 layer3_1_part_0106)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0108 : QuadLayer := (.node layer3_1_part_0100 layer3_1_part_0107)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0109 : QuadLayer := (.leaf certificateQuadLayers3Mask332)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0110 : QuadLayer := (.leaf certificateQuadLayers3Mask333)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0111 : QuadLayer := (.node layer3_1_part_0109 layer3_1_part_0110)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0112 : QuadLayer := (.leaf certificateQuadLayers3Mask334)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0113 : QuadLayer := (.leaf certificateQuadLayers3Mask335)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0114 : QuadLayer := (.node layer3_1_part_0112 layer3_1_part_0113)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0115 : QuadLayer := (.node layer3_1_part_0111 layer3_1_part_0114)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0116 : QuadLayer := (.leaf certificateQuadLayers3Mask336)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0117 : QuadLayer := (.leaf certificateQuadLayers3Mask337)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0118 : QuadLayer := (.node layer3_1_part_0116 layer3_1_part_0117)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0119 : QuadLayer := (.leaf certificateQuadLayers3Mask338)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0120 : QuadLayer := (.leaf certificateQuadLayers3Mask339)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0121 : QuadLayer := (.node layer3_1_part_0119 layer3_1_part_0120)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0122 : QuadLayer := (.node layer3_1_part_0118 layer3_1_part_0121)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0123 : QuadLayer := (.node layer3_1_part_0115 layer3_1_part_0122)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0124 : QuadLayer := (.node layer3_1_part_0108 layer3_1_part_0123)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0125 : QuadLayer := (.node layer3_1_part_0093 layer3_1_part_0124)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0126 : QuadLayer := (.node layer3_1_part_0062 layer3_1_part_0125)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0127 : QuadLayer := (.leaf certificateQuadLayers3Mask340)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0128 : QuadLayer := (.leaf certificateQuadLayers3Mask341)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0129 : QuadLayer := (.node layer3_1_part_0127 layer3_1_part_0128)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0130 : QuadLayer := (.leaf certificateQuadLayers3Mask342)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0131 : QuadLayer := (.leaf certificateQuadLayers3Mask343)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0132 : QuadLayer := (.node layer3_1_part_0130 layer3_1_part_0131)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0133 : QuadLayer := (.node layer3_1_part_0129 layer3_1_part_0132)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0134 : QuadLayer := (.leaf certificateQuadLayers3Mask344)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0135 : QuadLayer := (.leaf certificateQuadLayers3Mask345)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0136 : QuadLayer := (.node layer3_1_part_0134 layer3_1_part_0135)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0137 : QuadLayer := (.leaf certificateQuadLayers3Mask346)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0138 : QuadLayer := (.leaf certificateQuadLayers3Mask347)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0139 : QuadLayer := (.node layer3_1_part_0137 layer3_1_part_0138)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0140 : QuadLayer := (.node layer3_1_part_0136 layer3_1_part_0139)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0141 : QuadLayer := (.node layer3_1_part_0133 layer3_1_part_0140)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0142 : QuadLayer := (.leaf certificateQuadLayers3Mask348)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0143 : QuadLayer := (.leaf certificateQuadLayers3Mask349)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0144 : QuadLayer := (.node layer3_1_part_0142 layer3_1_part_0143)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0145 : QuadLayer := (.leaf (sunMask%
    ["2z2232/1z4532/1z3258/8z3374/2z300/2z776/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0146 : QuadLayer := (.leaf certificateQuadLayers3Mask350)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0147 : QuadLayer := (.node layer3_1_part_0145 layer3_1_part_0146)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0148 : QuadLayer := (.node layer3_1_part_0144 layer3_1_part_0147)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0149 : QuadLayer := (.leaf (sunMask%
    ["1z1282/4z8085/1z3196/4z1647/1z1608/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0150 : QuadLayer := (.leaf certificateQuadLayers3Mask351)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0151 : QuadLayer := (.node layer3_1_part_0149 layer3_1_part_0150)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0152 : QuadLayer := (.leaf certificateQuadLayers3Mask352)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0153 : QuadLayer := (.leaf (sunMask%
    ["1z117/2z39/8z2304/1z5583/800004z48/8z5864/1z126/8z678/2z1402/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0154 : QuadLayer := (.node layer3_1_part_0152 layer3_1_part_0153)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0155 : QuadLayer := (.node layer3_1_part_0151 layer3_1_part_0154)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0156 : QuadLayer := (.node layer3_1_part_0148 layer3_1_part_0155)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0157 : QuadLayer := (.node layer3_1_part_0141 layer3_1_part_0156)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0158 : QuadLayer := (.leaf certificateQuadLayers3Mask353)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0159 : QuadLayer := (.leaf certificateQuadLayers3Mask354)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0160 : QuadLayer := (.node layer3_1_part_0158 layer3_1_part_0159)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0161 : QuadLayer := (.leaf certificateQuadLayers3Mask355)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0162 : QuadLayer := (.leaf certificateQuadLayers3Mask356)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0163 : QuadLayer := (.node layer3_1_part_0161 layer3_1_part_0162)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0164 : QuadLayer := (.node layer3_1_part_0160 layer3_1_part_0163)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0165 : QuadLayer := (.leaf (sunMask%
    ["4z4118/2z3212/4z726/1z2529/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0166 : QuadLayer := (.leaf (sunMask%
    ["8z2076/4z2360/1z761/8z1412/1z5935/4z120/4z3132/100"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0167 : QuadLayer := (.node layer3_1_part_0165 layer3_1_part_0166)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0168 : QuadLayer := (.leaf certificateQuadLayers3Mask357)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0169 : QuadLayer := (.leaf certificateQuadLayers3Mask358)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0170 : QuadLayer := (.node layer3_1_part_0168 layer3_1_part_0169)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0171 : QuadLayer := (.node layer3_1_part_0167 layer3_1_part_0170)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0172 : QuadLayer := (.node layer3_1_part_0164 layer3_1_part_0171)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0173 : QuadLayer := (.leaf certificateQuadLayers3Mask359)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0174 : QuadLayer := (.leaf certificateQuadLayers3Mask360)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0175 : QuadLayer := (.node layer3_1_part_0173 layer3_1_part_0174)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0176 : QuadLayer := (.leaf certificateQuadLayers3Mask361)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0177 : QuadLayer := (.leaf certificateQuadLayers3Mask362)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0178 : QuadLayer := (.node layer3_1_part_0176 layer3_1_part_0177)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0179 : QuadLayer := (.node layer3_1_part_0175 layer3_1_part_0178)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0180 : QuadLayer := (.leaf (sunMask%
    ["8z27/8z24/4z734/1z297/4z43/8z1587/4z1564/1z10445/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0181 : QuadLayer := (.leaf certificateQuadLayers3Mask363)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0182 : QuadLayer := (.node layer3_1_part_0180 layer3_1_part_0181)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0183 : QuadLayer := (.leaf certificateQuadLayers3Mask364)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0184 : QuadLayer := (.leaf (sunMask%
    ["10004z1227/2z15236/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0185 : QuadLayer := (.node layer3_1_part_0183 layer3_1_part_0184)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0186 : QuadLayer := (.node layer3_1_part_0182 layer3_1_part_0185)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0187 : QuadLayer := (.node layer3_1_part_0179 layer3_1_part_0186)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0188 : QuadLayer := (.node layer3_1_part_0172 layer3_1_part_0187)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0189 : QuadLayer := (.node layer3_1_part_0157 layer3_1_part_0188)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0190 : QuadLayer := (.leaf certificateQuadLayers3Mask365)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0191 : QuadLayer := (.leaf certificateQuadLayers3Mask366)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0192 : QuadLayer := (.node layer3_1_part_0190 layer3_1_part_0191)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0193 : QuadLayer := (.leaf certificateQuadLayers3Mask367)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0194 : QuadLayer := (.leaf certificateQuadLayers3Mask368)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0195 : QuadLayer := (.node layer3_1_part_0193 layer3_1_part_0194)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0196 : QuadLayer := (.node layer3_1_part_0192 layer3_1_part_0195)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0197 : QuadLayer := (.leaf certificateQuadLayers3Mask369)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0198 : QuadLayer := (.leaf (sunMask%
    ["2z601/8000001z2172/2z2885/1z866/2z376/2z152/1z1151/2z7947/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0199 : QuadLayer := (.node layer3_1_part_0197 layer3_1_part_0198)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0200 : QuadLayer := (.leaf certificateQuadLayers3Mask370)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0201 : QuadLayer := (.leaf certificateQuadLayers3Mask371)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0202 : QuadLayer := (.node layer3_1_part_0200 layer3_1_part_0201)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0203 : QuadLayer := (.node layer3_1_part_0199 layer3_1_part_0202)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0204 : QuadLayer := (.node layer3_1_part_0196 layer3_1_part_0203)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0205 : QuadLayer := (.leaf certificateQuadLayers3Mask372)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0206 : QuadLayer := (.leaf certificateQuadLayers3Mask373)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0207 : QuadLayer := (.node layer3_1_part_0205 layer3_1_part_0206)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0208 : QuadLayer := (.leaf certificateQuadLayers3Mask374)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0209 : QuadLayer := (.leaf certificateQuadLayers3Mask375)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0210 : QuadLayer := (.node layer3_1_part_0208 layer3_1_part_0209)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0211 : QuadLayer := (.node layer3_1_part_0207 layer3_1_part_0210)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0212 : QuadLayer := (.leaf certificateQuadLayers3Mask376)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0213 : QuadLayer := (.leaf certificateQuadLayers3Mask377)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0214 : QuadLayer := (.node layer3_1_part_0212 layer3_1_part_0213)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0215 : QuadLayer := (.leaf certificateQuadLayers3Mask378)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0216 : QuadLayer := (.leaf certificateQuadLayers3Mask379)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0217 : QuadLayer := (.node layer3_1_part_0215 layer3_1_part_0216)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0218 : QuadLayer := (.node layer3_1_part_0214 layer3_1_part_0217)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0219 : QuadLayer := (.node layer3_1_part_0211 layer3_1_part_0218)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0220 : QuadLayer := (.node layer3_1_part_0204 layer3_1_part_0219)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0221 : QuadLayer := (.leaf certificateQuadLayers3Mask380)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0222 : QuadLayer := (.leaf certificateQuadLayers3Mask381)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0223 : QuadLayer := (.node layer3_1_part_0221 layer3_1_part_0222)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0224 : QuadLayer := (.leaf (sunMask%
    ["4z5684/8z6790/8z2410/4z885/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0225 : QuadLayer := (.leaf (sunMask%
    ["1z3947/8z180/4z2102/8z2779/28z10/4z14/4z2065/2z814/1z1574/4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0226 : QuadLayer := (.node layer3_1_part_0224 layer3_1_part_0225)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0227 : QuadLayer := (.node layer3_1_part_0223 layer3_1_part_0226)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0228 : QuadLayer := (.leaf certificateQuadLayers3Mask382)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0229 : QuadLayer := (.leaf certificateQuadLayers3Mask383)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0230 : QuadLayer := (.node layer3_1_part_0228 layer3_1_part_0229)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0231 : QuadLayer := (.leaf certificateQuadLayers3Mask384)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0232 : QuadLayer := (.leaf certificateQuadLayers3Mask385)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0233 : QuadLayer := (.node layer3_1_part_0231 layer3_1_part_0232)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0234 : QuadLayer := (.node layer3_1_part_0230 layer3_1_part_0233)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0235 : QuadLayer := (.node layer3_1_part_0227 layer3_1_part_0234)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0236 : QuadLayer := (.leaf certificateQuadLayers3Mask386)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0237 : QuadLayer := (.leaf certificateQuadLayers3Mask387)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0238 : QuadLayer := (.node layer3_1_part_0236 layer3_1_part_0237)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0239 : QuadLayer := (.leaf certificateQuadLayers3Mask388)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0240 : QuadLayer := (.leaf certificateQuadLayers3Mask389)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0241 : QuadLayer := (.node layer3_1_part_0239 layer3_1_part_0240)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0242 : QuadLayer := (.node layer3_1_part_0238 layer3_1_part_0241)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0243 : QuadLayer := (.leaf certificateQuadLayers3Mask390)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0244 : QuadLayer := (.leaf certificateQuadLayers3Mask391)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0245 : QuadLayer := (.node layer3_1_part_0243 layer3_1_part_0244)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0246 : QuadLayer := (.leaf certificateQuadLayers3Mask392)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0247 : QuadLayer := (.leaf certificateQuadLayers3Mask393)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0248 : QuadLayer := (.node layer3_1_part_0246 layer3_1_part_0247)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0249 : QuadLayer := (.node layer3_1_part_0245 layer3_1_part_0248)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0250 : QuadLayer := (.node layer3_1_part_0242 layer3_1_part_0249)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0251 : QuadLayer := (.node layer3_1_part_0235 layer3_1_part_0250)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0252 : QuadLayer := (.node layer3_1_part_0220 layer3_1_part_0251)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0253 : QuadLayer := (.node layer3_1_part_0189 layer3_1_part_0252)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0254 : QuadLayer := (.node layer3_1_part_0126 layer3_1_part_0253)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0255 : QuadLayer := (.leaf certificateQuadLayers3Mask394)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0256 : QuadLayer := (.leaf certificateQuadLayers3Mask395)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0257 : QuadLayer := (.node layer3_1_part_0255 layer3_1_part_0256)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0258 : QuadLayer := (.leaf (sunMask%
    ["2z6293/8z1108/4z1233/4z266/2z162/1z1141/2z387/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0259 : QuadLayer := (.leaf certificateQuadLayers3Mask396)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0260 : QuadLayer := (.node layer3_1_part_0258 layer3_1_part_0259)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0261 : QuadLayer := (.node layer3_1_part_0257 layer3_1_part_0260)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0262 : QuadLayer := (.leaf certificateQuadLayers3Mask397)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0263 : QuadLayer := (.leaf (sunMask%
    ["1z863/1z1661/1z2841/4z769/4z61/8z977/1z269/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0264 : QuadLayer := (.node layer3_1_part_0262 layer3_1_part_0263)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0265 : QuadLayer := (.leaf certificateQuadLayers3Mask398)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0266 : QuadLayer := (.leaf certificateQuadLayers3Mask399)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0267 : QuadLayer := (.node layer3_1_part_0265 layer3_1_part_0266)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0268 : QuadLayer := (.node layer3_1_part_0264 layer3_1_part_0267)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0269 : QuadLayer := (.node layer3_1_part_0261 layer3_1_part_0268)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0270 : QuadLayer := (.leaf (sunMask% ["1z3976/8z6226/2z3477/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0271 : QuadLayer := (.leaf certificateQuadLayers3Mask400)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0272 : QuadLayer := (.node layer3_1_part_0270 layer3_1_part_0271)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0273 : QuadLayer := (.leaf certificateQuadLayers3Mask401)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0274 : QuadLayer := (.leaf certificateQuadLayers3Mask402)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0275 : QuadLayer := (.node layer3_1_part_0273 layer3_1_part_0274)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0276 : QuadLayer := (.node layer3_1_part_0272 layer3_1_part_0275)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0277 : QuadLayer := (.leaf (sunMask% ["1z2536/2z7764/4z5209/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0278 : QuadLayer := (.leaf certificateQuadLayers3Mask403)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0279 : QuadLayer := (.node layer3_1_part_0277 layer3_1_part_0278)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0280 : QuadLayer := (.leaf certificateQuadLayers3Mask404)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0281 : QuadLayer := (.leaf certificateQuadLayers3Mask405)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0282 : QuadLayer := (.node layer3_1_part_0280 layer3_1_part_0281)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0283 : QuadLayer := (.node layer3_1_part_0279 layer3_1_part_0282)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0284 : QuadLayer := (.node layer3_1_part_0276 layer3_1_part_0283)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0285 : QuadLayer := (.node layer3_1_part_0269 layer3_1_part_0284)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0286 : QuadLayer := (.leaf certificateQuadLayers3Mask406)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0287 : QuadLayer := (.leaf certificateQuadLayers3Mask407)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0288 : QuadLayer := (.node layer3_1_part_0286 layer3_1_part_0287)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0289 : QuadLayer := (.leaf certificateQuadLayers3Mask408)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0290 : QuadLayer := (.leaf certificateQuadLayers3Mask409)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0291 : QuadLayer := (.node layer3_1_part_0289 layer3_1_part_0290)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0292 : QuadLayer := (.node layer3_1_part_0288 layer3_1_part_0291)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0293 : QuadLayer := (.leaf (sunMask% ["1z564/2z6107/8z860/1z673/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0294 : QuadLayer := (.leaf (sunMask%
    ["1z12/2z1019/8z146/2z3415/1z62/1z789/1z1315/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0295 : QuadLayer := (.node layer3_1_part_0293 layer3_1_part_0294)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0296 : QuadLayer := (.leaf (sunMask%
    ["2z7007/2z2635/4z945/8z2002/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0297 : QuadLayer := (.leaf (sunMask%
    ["4z33/8z1249/8z143/2z5127/2z352/1z77/2z2083/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0298 : QuadLayer := (.node layer3_1_part_0296 layer3_1_part_0297)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0299 : QuadLayer := (.node layer3_1_part_0295 layer3_1_part_0298)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0300 : QuadLayer := (.node layer3_1_part_0292 layer3_1_part_0299)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0301 : QuadLayer := (.leaf certificateQuadLayers3Mask410)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0302 : QuadLayer := (.leaf certificateQuadLayers3Mask411)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0303 : QuadLayer := (.node layer3_1_part_0301 layer3_1_part_0302)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0304 : QuadLayer := (.leaf certificateQuadLayers3Mask412)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0305 : QuadLayer := (.leaf certificateQuadLayers3Mask413)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0306 : QuadLayer := (.node layer3_1_part_0304 layer3_1_part_0305)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0307 : QuadLayer := (.node layer3_1_part_0303 layer3_1_part_0306)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0308 : QuadLayer := (.leaf certificateQuadLayers3Mask414)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0309 : QuadLayer := (.leaf certificateQuadLayers3Mask415)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0310 : QuadLayer := (.node layer3_1_part_0308 layer3_1_part_0309)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0311 : QuadLayer := (.leaf certificateQuadLayers3Mask416)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0312 : QuadLayer := (.leaf certificateQuadLayers3Mask417)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0313 : QuadLayer := (.node layer3_1_part_0311 layer3_1_part_0312)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0314 : QuadLayer := (.node layer3_1_part_0310 layer3_1_part_0313)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0315 : QuadLayer := (.node layer3_1_part_0307 layer3_1_part_0314)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0316 : QuadLayer := (.node layer3_1_part_0300 layer3_1_part_0315)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0317 : QuadLayer := (.node layer3_1_part_0285 layer3_1_part_0316)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0318 : QuadLayer := (.leaf certificateQuadLayers3Mask418)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0319 : QuadLayer := (.leaf certificateQuadLayers3Mask419)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0320 : QuadLayer := (.node layer3_1_part_0318 layer3_1_part_0319)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0321 : QuadLayer := (.leaf certificateQuadLayers3Mask420)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0322 : QuadLayer := (.leaf (sunMask%
    ["8z539/2z319/8z4513/8z2533/48z101/84z543/1z3055/4z1312/2z2931/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0323 : QuadLayer := (.node layer3_1_part_0321 layer3_1_part_0322)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0324 : QuadLayer := (.node layer3_1_part_0320 layer3_1_part_0323)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0325 : QuadLayer := (.leaf certificateQuadLayers3Mask421)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0326 : QuadLayer := (.leaf (sunMask%
    ["1z974/1z494/2z1831/4z5988/48z108/802z325/8z1178/4z902/8z2923/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0327 : QuadLayer := (.node layer3_1_part_0325 layer3_1_part_0326)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0328 : QuadLayer := (.leaf certificateQuadLayers3Mask422)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0329 : QuadLayer := (.leaf certificateQuadLayers3Mask423)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0330 : QuadLayer := (.node layer3_1_part_0328 layer3_1_part_0329)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0331 : QuadLayer := (.node layer3_1_part_0327 layer3_1_part_0330)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0332 : QuadLayer := (.node layer3_1_part_0324 layer3_1_part_0331)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0333 : QuadLayer := (.leaf certificateQuadLayers3Mask424)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0334 : QuadLayer := (.leaf (sunMask%
    ["4108z32/108000004z4584/2z4496/1z92/2z2810/1z243/8z1589/4z443/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0335 : QuadLayer := (.node layer3_1_part_0333 layer3_1_part_0334)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0336 : QuadLayer := (.leaf certificateQuadLayers3Mask425)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0337 : QuadLayer := (.leaf certificateQuadLayers3Mask426)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0338 : QuadLayer := (.node layer3_1_part_0336 layer3_1_part_0337)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0339 : QuadLayer := (.node layer3_1_part_0335 layer3_1_part_0338)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0340 : QuadLayer := (.leaf certificateQuadLayers3Mask427)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0341 : QuadLayer := (.leaf (sunMask%
    ["21z1469/4z3374/8z38/1z3618/2z1562/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0342 : QuadLayer := (.node layer3_1_part_0340 layer3_1_part_0341)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0343 : QuadLayer := (.leaf certificateQuadLayers3Mask428)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0344 : QuadLayer := (.leaf (sunMask%
    ["1z479/2000000001z1620/1z1407/4z3786/1z3477/4z2919/4z806/4z591/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0345 : QuadLayer := (.node layer3_1_part_0343 layer3_1_part_0344)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0346 : QuadLayer := (.node layer3_1_part_0342 layer3_1_part_0345)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0347 : QuadLayer := (.node layer3_1_part_0339 layer3_1_part_0346)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0348 : QuadLayer := (.node layer3_1_part_0332 layer3_1_part_0347)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0349 : QuadLayer := (.leaf certificateQuadLayers3Mask429)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0350 : QuadLayer := (.leaf certificateQuadLayers3Mask430)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0351 : QuadLayer := (.node layer3_1_part_0349 layer3_1_part_0350)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0352 : QuadLayer := (.leaf certificateQuadLayers3Mask431)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0353 : QuadLayer := (.leaf (sunMask%
    ["400000002z1166/8z7639/8z2438/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0354 : QuadLayer := (.node layer3_1_part_0352 layer3_1_part_0353)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0355 : QuadLayer := (.node layer3_1_part_0351 layer3_1_part_0354)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0356 : QuadLayer := (.leaf certificateQuadLayers3Mask432)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0357 : QuadLayer := (.leaf certificateQuadLayers3Mask433)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0358 : QuadLayer := (.node layer3_1_part_0356 layer3_1_part_0357)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0359 : QuadLayer := (.leaf certificateQuadLayers3Mask434)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0360 : QuadLayer := (.leaf certificateQuadLayers3Mask435)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0361 : QuadLayer := (.node layer3_1_part_0359 layer3_1_part_0360)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0362 : QuadLayer := (.node layer3_1_part_0358 layer3_1_part_0361)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0363 : QuadLayer := (.node layer3_1_part_0355 layer3_1_part_0362)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0364 : QuadLayer := (.leaf certificateQuadLayers3Mask436)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0365 : QuadLayer := (.leaf certificateQuadLayers3Mask437)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0366 : QuadLayer := (.node layer3_1_part_0364 layer3_1_part_0365)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0367 : QuadLayer := (.leaf certificateQuadLayers3Mask438)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0368 : QuadLayer := (.leaf certificateQuadLayers3Mask439)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0369 : QuadLayer := (.node layer3_1_part_0367 layer3_1_part_0368)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0370 : QuadLayer := (.node layer3_1_part_0366 layer3_1_part_0369)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0371 : QuadLayer := (.leaf certificateQuadLayers3Mask440)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0372 : QuadLayer := (.leaf (sunMask%
    ["2z2701/8z901/2z2280/1z44/1z1921/8z20/4z4011/8z2609/1z928/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0373 : QuadLayer := (.node layer3_1_part_0371 layer3_1_part_0372)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0374 : QuadLayer := (.leaf certificateQuadLayers3Mask441)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0375 : QuadLayer := (.leaf certificateQuadLayers3Mask442)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0376 : QuadLayer := (.node layer3_1_part_0374 layer3_1_part_0375)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0377 : QuadLayer := (.node layer3_1_part_0373 layer3_1_part_0376)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0378 : QuadLayer := (.node layer3_1_part_0370 layer3_1_part_0377)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0379 : QuadLayer := (.node layer3_1_part_0363 layer3_1_part_0378)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0380 : QuadLayer := (.node layer3_1_part_0348 layer3_1_part_0379)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0381 : QuadLayer := (.node layer3_1_part_0317 layer3_1_part_0380)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0382 : QuadLayer := (.leaf certificateQuadLayers3Mask443)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0383 : QuadLayer := (.leaf certificateQuadLayers3Mask444)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0384 : QuadLayer := (.node layer3_1_part_0382 layer3_1_part_0383)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0385 : QuadLayer := (.leaf (sunMask%
    ["1z937/4z6259/2z434/2z1013/1z3128/8z154/1z327/1z1268/8z955/1z1957/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0386 : QuadLayer := (.leaf certificateQuadLayers3Mask445)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0387 : QuadLayer := (.node layer3_1_part_0385 layer3_1_part_0386)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0388 : QuadLayer := (.node layer3_1_part_0384 layer3_1_part_0387)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0389 : QuadLayer := (.leaf certificateQuadLayers3Mask446)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0390 : QuadLayer := (.leaf certificateQuadLayers3Mask447)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0391 : QuadLayer := (.node layer3_1_part_0389 layer3_1_part_0390)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0392 : QuadLayer := (.leaf certificateQuadLayers3Mask448)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0393 : QuadLayer := (.leaf certificateQuadLayers3Mask449)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0394 : QuadLayer := (.node layer3_1_part_0392 layer3_1_part_0393)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0395 : QuadLayer := (.node layer3_1_part_0391 layer3_1_part_0394)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0396 : QuadLayer := (.node layer3_1_part_0388 layer3_1_part_0395)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0397 : QuadLayer := (.leaf (sunMask%
    ["1z910/1z211/4z329/8z1051/2z1349/81z41/1z7565/2z4183/2z51/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0398 : QuadLayer := (.leaf (sunMask%
    ["1z893/1z5420/2z1950/1z7433/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0399 : QuadLayer := (.node layer3_1_part_0397 layer3_1_part_0398)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0400 : QuadLayer := (.leaf (sunMask%
    ["2z333/1z202/2z739/1z337/1z2855/4z7709/2004z13/8z3485/4z520/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0401 : QuadLayer := (.leaf (sunMask%
    ["1z1197/2z2273/4z5975/1z5141/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0402 : QuadLayer := (.node layer3_1_part_0400 layer3_1_part_0401)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0403 : QuadLayer := (.node layer3_1_part_0399 layer3_1_part_0402)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0404 : QuadLayer := (.leaf (sunMask%
    ["8z512/8z1292/4z305/4z239/1z5202/1z217/4z580/1z2803/8z1943/8z969/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0405 : QuadLayer := (.leaf certificateQuadLayers3Mask450)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0406 : QuadLayer := (.node layer3_1_part_0404 layer3_1_part_0405)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0407 : QuadLayer := (.leaf certificateQuadLayers3Mask451)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0408 : QuadLayer := (.leaf certificateQuadLayers3Mask452)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0409 : QuadLayer := (.node layer3_1_part_0407 layer3_1_part_0408)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0410 : QuadLayer := (.node layer3_1_part_0406 layer3_1_part_0409)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0411 : QuadLayer := (.node layer3_1_part_0403 layer3_1_part_0410)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0412 : QuadLayer := (.node layer3_1_part_0396 layer3_1_part_0411)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0413 : QuadLayer := (.leaf certificateQuadLayers3Mask453)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0414 : QuadLayer := (.leaf certificateQuadLayers3Mask454)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0415 : QuadLayer := (.node layer3_1_part_0413 layer3_1_part_0414)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0416 : QuadLayer := (.leaf certificateQuadLayers3Mask455)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0417 : QuadLayer := (.leaf (sunMask%
    ["1z4073/8z7718/4z1055/1z1740/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0418 : QuadLayer := (.node layer3_1_part_0416 layer3_1_part_0417)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0419 : QuadLayer := (.node layer3_1_part_0415 layer3_1_part_0418)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0420 : QuadLayer := (.leaf certificateQuadLayers3Mask456)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0421 : QuadLayer := (.leaf (sunMask%
    ["1z11829/4z1629/4z1476/2z762/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0422 : QuadLayer := (.node layer3_1_part_0420 layer3_1_part_0421)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0423 : QuadLayer := (.leaf certificateQuadLayers3Mask457)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0424 : QuadLayer := (.leaf certificateQuadLayers3Mask458)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0425 : QuadLayer := (.node layer3_1_part_0423 layer3_1_part_0424)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0426 : QuadLayer := (.node layer3_1_part_0422 layer3_1_part_0425)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0427 : QuadLayer := (.node layer3_1_part_0419 layer3_1_part_0426)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0428 : QuadLayer := (.leaf certificateQuadLayers3Mask459)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0429 : QuadLayer := (.leaf certificateQuadLayers3Mask460)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0430 : QuadLayer := (.node layer3_1_part_0428 layer3_1_part_0429)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0431 : QuadLayer := (.leaf certificateQuadLayers3Mask461)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0432 : QuadLayer := (.leaf certificateQuadLayers3Mask462)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0433 : QuadLayer := (.node layer3_1_part_0431 layer3_1_part_0432)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0434 : QuadLayer := (.node layer3_1_part_0430 layer3_1_part_0433)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0435 : QuadLayer := (.leaf certificateQuadLayers3Mask463)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0436 : QuadLayer := (.leaf certificateQuadLayers3Mask464)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0437 : QuadLayer := (.node layer3_1_part_0435 layer3_1_part_0436)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0438 : QuadLayer := (.leaf certificateQuadLayers3Mask465)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0439 : QuadLayer := (.leaf certificateQuadLayers3Mask466)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0440 : QuadLayer := (.node layer3_1_part_0438 layer3_1_part_0439)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0441 : QuadLayer := (.node layer3_1_part_0437 layer3_1_part_0440)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0442 : QuadLayer := (.node layer3_1_part_0434 layer3_1_part_0441)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0443 : QuadLayer := (.node layer3_1_part_0427 layer3_1_part_0442)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0444 : QuadLayer := (.node layer3_1_part_0412 layer3_1_part_0443)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0445 : QuadLayer := (.leaf certificateQuadLayers3Mask467)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0446 : QuadLayer := (.leaf certificateQuadLayers3Mask468)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0447 : QuadLayer := (.node layer3_1_part_0445 layer3_1_part_0446)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0448 : QuadLayer := (.leaf certificateQuadLayers3Mask469)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0449 : QuadLayer := (.leaf certificateQuadLayers3Mask470)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0450 : QuadLayer := (.node layer3_1_part_0448 layer3_1_part_0449)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0451 : QuadLayer := (.node layer3_1_part_0447 layer3_1_part_0450)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0452 : QuadLayer := (.leaf certificateQuadLayers3Mask471)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0453 : QuadLayer := (.leaf certificateQuadLayers3Mask472)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0454 : QuadLayer := (.node layer3_1_part_0452 layer3_1_part_0453)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0455 : QuadLayer := (.leaf certificateQuadLayers3Mask473)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0456 : QuadLayer := (.leaf certificateQuadLayers3Mask474)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0457 : QuadLayer := (.node layer3_1_part_0455 layer3_1_part_0456)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0458 : QuadLayer := (.node layer3_1_part_0454 layer3_1_part_0457)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0459 : QuadLayer := (.node layer3_1_part_0451 layer3_1_part_0458)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0460 : QuadLayer := (.leaf (sunMask%
    ["8z982/2z9218/8z697/8z5712/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0461 : QuadLayer := (.leaf (sunMask%
    ["1z1158/8z3098/2z53/4z13/1z6326/8z2961/4z636/1z434/1z100/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0462 : QuadLayer := (.node layer3_1_part_0460 layer3_1_part_0461)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0463 : QuadLayer := (.leaf certificateQuadLayers3Mask475)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0464 : QuadLayer := (.leaf certificateQuadLayers3Mask476)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0465 : QuadLayer := (.node layer3_1_part_0463 layer3_1_part_0464)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0466 : QuadLayer := (.node layer3_1_part_0462 layer3_1_part_0465)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0467 : QuadLayer := (.leaf certificateQuadLayers3Mask477)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0468 : QuadLayer := (.leaf certificateQuadLayers3Mask478)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0469 : QuadLayer := (.node layer3_1_part_0467 layer3_1_part_0468)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0470 : QuadLayer := (.leaf certificateQuadLayers3Mask479)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0471 : QuadLayer := (.leaf certificateQuadLayers3Mask480)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0472 : QuadLayer := (.node layer3_1_part_0470 layer3_1_part_0471)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0473 : QuadLayer := (.node layer3_1_part_0469 layer3_1_part_0472)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0474 : QuadLayer := (.node layer3_1_part_0466 layer3_1_part_0473)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0475 : QuadLayer := (.node layer3_1_part_0459 layer3_1_part_0474)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0476 : QuadLayer := (.leaf certificateQuadLayers3Mask481)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0477 : QuadLayer := (.leaf certificateQuadLayers3Mask482)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0478 : QuadLayer := (.node layer3_1_part_0476 layer3_1_part_0477)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0479 : QuadLayer := (.leaf (sunMask%
    ["8z72/4z198/2z490/8z3966/4z2474/4z1795/2z15/2z4007/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0480 : QuadLayer := (.leaf certificateQuadLayers3Mask483)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0481 : QuadLayer := (.node layer3_1_part_0479 layer3_1_part_0480)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0482 : QuadLayer := (.node layer3_1_part_0478 layer3_1_part_0481)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0483 : QuadLayer := (.leaf certificateQuadLayers3Mask484)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0484 : QuadLayer := (.leaf certificateQuadLayers3Mask485)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0485 : QuadLayer := (.node layer3_1_part_0483 layer3_1_part_0484)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0486 : QuadLayer := (.leaf certificateQuadLayers3Mask486)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0487 : QuadLayer := (.leaf certificateQuadLayers3Mask487)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0488 : QuadLayer := (.node layer3_1_part_0486 layer3_1_part_0487)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0489 : QuadLayer := (.node layer3_1_part_0485 layer3_1_part_0488)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0490 : QuadLayer := (.node layer3_1_part_0482 layer3_1_part_0489)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0491 : QuadLayer := (.leaf (sunMask%
    ["4z8488/4z2321/2z140/1z1408/8z46/1z2284/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0492 : QuadLayer := (.leaf certificateQuadLayers3Mask488)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0493 : QuadLayer := (.node layer3_1_part_0491 layer3_1_part_0492)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0494 : QuadLayer := (.leaf certificateQuadLayers3Mask489)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0495 : QuadLayer := (.leaf certificateQuadLayers3Mask490)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0496 : QuadLayer := (.node layer3_1_part_0494 layer3_1_part_0495)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0497 : QuadLayer := (.node layer3_1_part_0493 layer3_1_part_0496)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0498 : QuadLayer := (.leaf certificateQuadLayers3Mask491)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0499 : QuadLayer := (.leaf certificateQuadLayers3Mask492)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0500 : QuadLayer := (.node layer3_1_part_0498 layer3_1_part_0499)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0501 : QuadLayer := (.leaf certificateQuadLayers3Mask493)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0502 : QuadLayer := (.leaf certificateQuadLayers3Mask494)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0503 : QuadLayer := (.node layer3_1_part_0501 layer3_1_part_0502)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0504 : QuadLayer := (.node layer3_1_part_0500 layer3_1_part_0503)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0505 : QuadLayer := (.node layer3_1_part_0497 layer3_1_part_0504)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0506 : QuadLayer := (.node layer3_1_part_0490 layer3_1_part_0505)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0507 : QuadLayer := (.node layer3_1_part_0475 layer3_1_part_0506)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0508 : QuadLayer := (.node layer3_1_part_0444 layer3_1_part_0507)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0509 : QuadLayer := (.node layer3_1_part_0381 layer3_1_part_0508)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0510 : QuadLayer := (.node layer3_1_part_0254 layer3_1_part_0509)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0511 : QuadLayer := (.leaf certificateQuadLayers3Mask495)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0512 : QuadLayer := (.leaf (sunMask%
    ["4z294/1z46/8z2160/8z472/8z2572/1z478/8z256/1z1323/8z1784/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0513 : QuadLayer := (.node layer3_1_part_0511 layer3_1_part_0512)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0514 : QuadLayer := (.leaf certificateQuadLayers3Mask496)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0515 : QuadLayer := (.leaf certificateQuadLayers3Mask497)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0516 : QuadLayer := (.node layer3_1_part_0514 layer3_1_part_0515)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0517 : QuadLayer := (.node layer3_1_part_0513 layer3_1_part_0516)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0518 : QuadLayer := (.leaf certificateQuadLayers3Mask498)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0519 : QuadLayer := (.leaf certificateQuadLayers3Mask499)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0520 : QuadLayer := (.node layer3_1_part_0518 layer3_1_part_0519)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0521 : QuadLayer := (.leaf certificateQuadLayers3Mask500)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0522 : QuadLayer := (.leaf certificateQuadLayers3Mask501)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0523 : QuadLayer := (.node layer3_1_part_0521 layer3_1_part_0522)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0524 : QuadLayer := (.node layer3_1_part_0520 layer3_1_part_0523)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0525 : QuadLayer := (.node layer3_1_part_0517 layer3_1_part_0524)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0526 : QuadLayer := (.leaf certificateQuadLayers3Mask502)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0527 : QuadLayer := (.leaf certificateQuadLayers3Mask503)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0528 : QuadLayer := (.node layer3_1_part_0526 layer3_1_part_0527)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0529 : QuadLayer := (.leaf certificateQuadLayers3Mask504)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0530 : QuadLayer := (.leaf certificateQuadLayers3Mask505)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0531 : QuadLayer := (.node layer3_1_part_0529 layer3_1_part_0530)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0532 : QuadLayer := (.node layer3_1_part_0528 layer3_1_part_0531)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0533 : QuadLayer := (.leaf certificateQuadLayers3Mask506)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0534 : QuadLayer := (.leaf certificateQuadLayers3Mask507)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0535 : QuadLayer := (.node layer3_1_part_0533 layer3_1_part_0534)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0536 : QuadLayer := (.leaf certificateQuadLayers3Mask508)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0537 : QuadLayer := (.leaf certificateQuadLayers3Mask509)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0538 : QuadLayer := (.node layer3_1_part_0536 layer3_1_part_0537)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0539 : QuadLayer := (.node layer3_1_part_0535 layer3_1_part_0538)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0540 : QuadLayer := (.node layer3_1_part_0532 layer3_1_part_0539)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0541 : QuadLayer := (.node layer3_1_part_0525 layer3_1_part_0540)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0542 : QuadLayer := (.leaf (sunMask%
    ["4z106/2z10559/2z608/8z897/4z3845/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0543 : QuadLayer := (.leaf (sunMask%
    ["2z10127/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0544 : QuadLayer := (.node layer3_1_part_0542 layer3_1_part_0543)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0545 : QuadLayer := (.leaf certificateQuadLayers3Mask510)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0546 : QuadLayer := (.leaf (sunMask%
    ["1z1679/4z8648/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0547 : QuadLayer := (.node layer3_1_part_0545 layer3_1_part_0546)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0548 : QuadLayer := (.node layer3_1_part_0544 layer3_1_part_0547)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0549 : QuadLayer := (.leaf (sunMask%
    ["8z641/2z5938/8z2341/8z2184/1z3497/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0550 : QuadLayer := (.leaf certificateQuadLayers3Mask511)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0551 : QuadLayer := (.node layer3_1_part_0549 layer3_1_part_0550)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0552 : QuadLayer := (.leaf (sunMask% ["1z6323/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0553 : QuadLayer := (.leaf (sunMask% ["1z5195/4z6296/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0554 : QuadLayer := (.node layer3_1_part_0552 layer3_1_part_0553)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0555 : QuadLayer := (.node layer3_1_part_0551 layer3_1_part_0554)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0556 : QuadLayer := (.node layer3_1_part_0548 layer3_1_part_0555)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0557 : QuadLayer := (.leaf certificateQuadLayers3Mask512)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0558 : QuadLayer := (.leaf certificateQuadLayers3Mask513)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0559 : QuadLayer := (.node layer3_1_part_0557 layer3_1_part_0558)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0560 : QuadLayer := (.leaf certificateQuadLayers3Mask514)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0561 : QuadLayer := (.leaf (sunMask%
    ["3z6067/1z252/8z4356/4z1603/2z27/8004z903/2z1544/1z274/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0562 : QuadLayer := (.node layer3_1_part_0560 layer3_1_part_0561)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0563 : QuadLayer := (.node layer3_1_part_0559 layer3_1_part_0562)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0564 : QuadLayer := (.leaf certificateQuadLayers3Mask515)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0565 : QuadLayer := (.leaf certificateQuadLayers3Mask516)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0566 : QuadLayer := (.node layer3_1_part_0564 layer3_1_part_0565)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0567 : QuadLayer := (.leaf certificateQuadLayers3Mask517)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0568 : QuadLayer := (.leaf (sunMask%
    ["22z1500/1z159/2z4138/1z4853/4z38/cz1542/1z781/4z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0569 : QuadLayer := (.node layer3_1_part_0567 layer3_1_part_0568)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0570 : QuadLayer := (.node layer3_1_part_0566 layer3_1_part_0569)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0571 : QuadLayer := (.node layer3_1_part_0563 layer3_1_part_0570)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0572 : QuadLayer := (.node layer3_1_part_0556 layer3_1_part_0571)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0573 : QuadLayer := (.node layer3_1_part_0541 layer3_1_part_0572)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0575 : QuadLayer := (.node layer3_1_part_0573 layer3_1_part_0574)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0577 : QuadLayer := (.node layer3_1_part_0575 layer3_1_part_0576)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0579 : QuadLayer := (.node layer3_1_part_0577 layer3_1_part_0578)
/-- Generated certificate helper. -/
noncomputable def layer3_1_part_0580 : QuadLayer := (.node layer3_1_part_0510 layer3_1_part_0579)

/-- Generated certificate root. -/
noncomputable def L1 : QuadLayer := layer3_1_part_0580

end Sun273568.Quad.Prune3
