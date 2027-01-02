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

/-- Four-prime pruning layer `L0` for the quad layers3layer0 case. -/
noncomputable def layer3_0Part0000 : QuadLayer := (.leaf certificateQuadLayers3Mask0)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0001 : QuadLayer := (.leaf certificateQuadLayers3Mask1)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0002 : QuadLayer := (.node layer3_0Part0000 layer3_0Part0001)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0003 : QuadLayer := (.leaf certificateQuadLayers3Mask2)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0004 : QuadLayer := (.leaf certificateQuadLayers3Mask3)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0005 : QuadLayer := (.node layer3_0Part0003 layer3_0Part0004)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0006 : QuadLayer := (.node layer3_0Part0002 layer3_0Part0005)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0007 : QuadLayer := (.leaf certificateQuadLayers3Mask4)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0008 : QuadLayer := (.leaf certificateQuadLayers3Mask5)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0009 : QuadLayer := (.node layer3_0Part0007 layer3_0Part0008)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0010 : QuadLayer := (.leaf certificateQuadLayers3Mask6)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0011 : QuadLayer := (.leaf certificateQuadLayers3Mask7)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0012 : QuadLayer := (.node layer3_0Part0010 layer3_0Part0011)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0013 : QuadLayer := (.node layer3_0Part0009 layer3_0Part0012)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0014 : QuadLayer := (.node layer3_0Part0006 layer3_0Part0013)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0015 : QuadLayer := (.leaf certificateQuadLayers3Mask8)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0016 : QuadLayer := (.leaf certificateQuadLayers3Mask9)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0017 : QuadLayer := (.node layer3_0Part0015 layer3_0Part0016)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0018 : QuadLayer := (.leaf certificateQuadLayers3Mask10)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0019 : QuadLayer := (.leaf certificateQuadLayers3Mask11)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0020 : QuadLayer := (.node layer3_0Part0018 layer3_0Part0019)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0021 : QuadLayer := (.node layer3_0Part0017 layer3_0Part0020)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0022 : QuadLayer := (.leaf certificateQuadLayers3Mask12)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0023 : QuadLayer := (.leaf certificateQuadLayers3Mask13)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0024 : QuadLayer := (.node layer3_0Part0022 layer3_0Part0023)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0025 : QuadLayer := (.leaf certificateQuadLayers3Mask14)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0026 : QuadLayer := (.leaf certificateQuadLayers3Mask15)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0027 : QuadLayer := (.node layer3_0Part0025 layer3_0Part0026)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0028 : QuadLayer := (.node layer3_0Part0024 layer3_0Part0027)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0029 : QuadLayer := (.node layer3_0Part0021 layer3_0Part0028)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0030 : QuadLayer := (.node layer3_0Part0014 layer3_0Part0029)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0031 : QuadLayer := (.leaf certificateQuadLayers3Mask16)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0032 : QuadLayer := (.leaf certificateQuadLayers3Mask17)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0033 : QuadLayer := (.node layer3_0Part0031 layer3_0Part0032)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0034 : QuadLayer := (.leaf certificateQuadLayers3Mask18)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0035 : QuadLayer := (.leaf certificateQuadLayers3Mask19)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0036 : QuadLayer := (.node layer3_0Part0034 layer3_0Part0035)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0037 : QuadLayer := (.node layer3_0Part0033 layer3_0Part0036)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0038 : QuadLayer := (.leaf certificateQuadLayers3Mask20)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0039 : QuadLayer := (.leaf certificateQuadLayers3Mask21)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0040 : QuadLayer := (.node layer3_0Part0038 layer3_0Part0039)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0041 : QuadLayer := (.leaf certificateQuadLayers3Mask22)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0042 : QuadLayer := (.leaf certificateQuadLayers3Mask23)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0043 : QuadLayer := (.node layer3_0Part0041 layer3_0Part0042)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0044 : QuadLayer := (.node layer3_0Part0040 layer3_0Part0043)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0045 : QuadLayer := (.node layer3_0Part0037 layer3_0Part0044)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0046 : QuadLayer := (.leaf certificateQuadLayers3Mask24)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0047 : QuadLayer := (.leaf certificateQuadLayers3Mask25)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0048 : QuadLayer := (.node layer3_0Part0046 layer3_0Part0047)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0049 : QuadLayer := (.leaf certificateQuadLayers3Mask26)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0050 : QuadLayer := (.leaf certificateQuadLayers3Mask27)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0051 : QuadLayer := (.node layer3_0Part0049 layer3_0Part0050)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0052 : QuadLayer := (.node layer3_0Part0048 layer3_0Part0051)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0053 : QuadLayer := (.leaf certificateQuadLayers3Mask28)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0054 : QuadLayer := (.leaf certificateQuadLayers3Mask29)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0055 : QuadLayer := (.node layer3_0Part0053 layer3_0Part0054)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0056 : QuadLayer := (.leaf certificateQuadLayers3Mask30)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0057 : QuadLayer := (.leaf certificateQuadLayers3Mask31)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0058 : QuadLayer := (.node layer3_0Part0056 layer3_0Part0057)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0059 : QuadLayer := (.node layer3_0Part0055 layer3_0Part0058)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0060 : QuadLayer := (.node layer3_0Part0052 layer3_0Part0059)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0061 : QuadLayer := (.node layer3_0Part0045 layer3_0Part0060)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0062 : QuadLayer := (.node layer3_0Part0030 layer3_0Part0061)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0063 : QuadLayer := (.leaf certificateQuadLayers3Mask32)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0064 : QuadLayer := (.leaf certificateQuadLayers3Mask33)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0065 : QuadLayer := (.node layer3_0Part0063 layer3_0Part0064)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0066 : QuadLayer := (.leaf certificateQuadLayers3Mask34)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0067 : QuadLayer := (.leaf certificateQuadLayers3Mask35)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0068 : QuadLayer := (.node layer3_0Part0066 layer3_0Part0067)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0069 : QuadLayer := (.node layer3_0Part0065 layer3_0Part0068)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0070 : QuadLayer := (.leaf certificateQuadLayers3Mask36)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0071 : QuadLayer := (.leaf certificateQuadLayers3Mask37)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0072 : QuadLayer := (.node layer3_0Part0070 layer3_0Part0071)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0073 : QuadLayer := (.leaf certificateQuadLayers3Mask38)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0074 : QuadLayer := (.leaf certificateQuadLayers3Mask39)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0075 : QuadLayer := (.node layer3_0Part0073 layer3_0Part0074)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0076 : QuadLayer := (.node layer3_0Part0072 layer3_0Part0075)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0077 : QuadLayer := (.node layer3_0Part0069 layer3_0Part0076)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0078 : QuadLayer := (.leaf certificateQuadLayers3Mask40)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0079 : QuadLayer := (.leaf certificateQuadLayers3Mask41)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0080 : QuadLayer := (.node layer3_0Part0078 layer3_0Part0079)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0081 : QuadLayer := (.leaf certificateQuadLayers3Mask42)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0082 : QuadLayer := (.leaf certificateQuadLayers3Mask43)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0083 : QuadLayer := (.node layer3_0Part0081 layer3_0Part0082)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0084 : QuadLayer := (.node layer3_0Part0080 layer3_0Part0083)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0085 : QuadLayer := (.leaf certificateQuadLayers3Mask44)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0086 : QuadLayer := (.leaf certificateQuadLayers3Mask45)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0087 : QuadLayer := (.node layer3_0Part0085 layer3_0Part0086)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0088 : QuadLayer := (.leaf certificateQuadLayers3Mask46)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0089 : QuadLayer := (.leaf certificateQuadLayers3Mask47)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0090 : QuadLayer := (.node layer3_0Part0088 layer3_0Part0089)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0091 : QuadLayer := (.node layer3_0Part0087 layer3_0Part0090)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0092 : QuadLayer := (.node layer3_0Part0084 layer3_0Part0091)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0093 : QuadLayer := (.node layer3_0Part0077 layer3_0Part0092)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0094 : QuadLayer := (.leaf certificateQuadLayers3Mask48)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0095 : QuadLayer := (.leaf certificateQuadLayers3Mask49)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0096 : QuadLayer := (.node layer3_0Part0094 layer3_0Part0095)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0097 : QuadLayer := (.leaf certificateQuadLayers3Mask50)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0098 : QuadLayer := (.leaf certificateQuadLayers3Mask51)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0099 : QuadLayer := (.node layer3_0Part0097 layer3_0Part0098)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0100 : QuadLayer := (.node layer3_0Part0096 layer3_0Part0099)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0101 : QuadLayer := (.leaf certificateQuadLayers3Mask52)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0102 : QuadLayer := (.leaf certificateQuadLayers3Mask53)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0103 : QuadLayer := (.node layer3_0Part0101 layer3_0Part0102)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0104 : QuadLayer := (.leaf certificateQuadLayers3Mask54)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0105 : QuadLayer := (.leaf certificateQuadLayers3Mask55)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0106 : QuadLayer := (.node layer3_0Part0104 layer3_0Part0105)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0107 : QuadLayer := (.node layer3_0Part0103 layer3_0Part0106)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0108 : QuadLayer := (.node layer3_0Part0100 layer3_0Part0107)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0109 : QuadLayer := (.leaf certificateQuadLayers3Mask56)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0110 : QuadLayer := (.leaf certificateQuadLayers3Mask57)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0111 : QuadLayer := (.node layer3_0Part0109 layer3_0Part0110)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0112 : QuadLayer := (.leaf certificateQuadLayers3Mask58)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0113 : QuadLayer := (.leaf certificateQuadLayers3Mask59)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0114 : QuadLayer := (.node layer3_0Part0112 layer3_0Part0113)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0115 : QuadLayer := (.node layer3_0Part0111 layer3_0Part0114)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0116 : QuadLayer := (.leaf certificateQuadLayers3Mask60)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0117 : QuadLayer := (.leaf certificateQuadLayers3Mask61)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0118 : QuadLayer := (.node layer3_0Part0116 layer3_0Part0117)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0119 : QuadLayer := (.leaf certificateQuadLayers3Mask62)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0120 : QuadLayer := (.leaf certificateQuadLayers3Mask63)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0121 : QuadLayer := (.node layer3_0Part0119 layer3_0Part0120)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0122 : QuadLayer := (.node layer3_0Part0118 layer3_0Part0121)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0123 : QuadLayer := (.node layer3_0Part0115 layer3_0Part0122)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0124 : QuadLayer := (.node layer3_0Part0108 layer3_0Part0123)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0125 : QuadLayer := (.node layer3_0Part0093 layer3_0Part0124)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0126 : QuadLayer := (.node layer3_0Part0062 layer3_0Part0125)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0127 : QuadLayer := (.leaf certificateQuadLayers3Mask64)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0128 : QuadLayer := (.leaf certificateQuadLayers3Mask65)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0129 : QuadLayer := (.node layer3_0Part0127 layer3_0Part0128)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0130 : QuadLayer := (.leaf certificateQuadLayers3Mask66)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0131 : QuadLayer := (.leaf certificateQuadLayers3Mask67)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0132 : QuadLayer := (.node layer3_0Part0130 layer3_0Part0131)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0133 : QuadLayer := (.node layer3_0Part0129 layer3_0Part0132)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0134 : QuadLayer := (.leaf certificateQuadLayers3Mask68)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0135 : QuadLayer := (.leaf certificateQuadLayers3Mask69)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0136 : QuadLayer := (.node layer3_0Part0134 layer3_0Part0135)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0137 : QuadLayer := (.leaf certificateQuadLayers3Mask70)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0138 : QuadLayer := (.leaf certificateQuadLayers3Mask71)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0139 : QuadLayer := (.node layer3_0Part0137 layer3_0Part0138)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0140 : QuadLayer := (.node layer3_0Part0136 layer3_0Part0139)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0141 : QuadLayer := (.node layer3_0Part0133 layer3_0Part0140)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0142 : QuadLayer := (.leaf certificateQuadLayers3Mask72)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0143 : QuadLayer := (.leaf certificateQuadLayers3Mask73)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0144 : QuadLayer := (.node layer3_0Part0142 layer3_0Part0143)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0145 : QuadLayer := (.leaf certificateQuadLayers3Mask74)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0146 : QuadLayer := (.leaf certificateQuadLayers3Mask75)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0147 : QuadLayer := (.node layer3_0Part0145 layer3_0Part0146)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0148 : QuadLayer := (.node layer3_0Part0144 layer3_0Part0147)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0149 : QuadLayer := (.leaf certificateQuadLayers3Mask76)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0150 : QuadLayer := (.leaf certificateQuadLayers3Mask77)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0151 : QuadLayer := (.node layer3_0Part0149 layer3_0Part0150)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0152 : QuadLayer := (.leaf certificateQuadLayers3Mask78)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0153 : QuadLayer := (.leaf certificateQuadLayers3Mask79)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0154 : QuadLayer := (.node layer3_0Part0152 layer3_0Part0153)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0155 : QuadLayer := (.node layer3_0Part0151 layer3_0Part0154)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0156 : QuadLayer := (.node layer3_0Part0148 layer3_0Part0155)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0157 : QuadLayer := (.node layer3_0Part0141 layer3_0Part0156)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0158 : QuadLayer := (.leaf certificateQuadLayers3Mask80)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0159 : QuadLayer := (.leaf certificateQuadLayers3Mask81)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0160 : QuadLayer := (.node layer3_0Part0158 layer3_0Part0159)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0161 : QuadLayer := (.leaf certificateQuadLayers3Mask82)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0162 : QuadLayer := (.leaf certificateQuadLayers3Mask83)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0163 : QuadLayer := (.node layer3_0Part0161 layer3_0Part0162)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0164 : QuadLayer := (.node layer3_0Part0160 layer3_0Part0163)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0165 : QuadLayer := (.leaf certificateQuadLayers3Mask84)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0166 : QuadLayer := (.leaf certificateQuadLayers3Mask85)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0167 : QuadLayer := (.node layer3_0Part0165 layer3_0Part0166)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0168 : QuadLayer := (.leaf certificateQuadLayers3Mask86)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0169 : QuadLayer := (.leaf certificateQuadLayers3Mask87)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0170 : QuadLayer := (.node layer3_0Part0168 layer3_0Part0169)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0171 : QuadLayer := (.node layer3_0Part0167 layer3_0Part0170)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0172 : QuadLayer := (.node layer3_0Part0164 layer3_0Part0171)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0173 : QuadLayer := (.leaf certificateQuadLayers3Mask88)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0174 : QuadLayer := (.leaf certificateQuadLayers3Mask89)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0175 : QuadLayer := (.node layer3_0Part0173 layer3_0Part0174)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0176 : QuadLayer := (.leaf certificateQuadLayers3Mask90)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0177 : QuadLayer := (.leaf certificateQuadLayers3Mask91)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0178 : QuadLayer := (.node layer3_0Part0176 layer3_0Part0177)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0179 : QuadLayer := (.node layer3_0Part0175 layer3_0Part0178)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0180 : QuadLayer := (.leaf certificateQuadLayers3Mask92)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0181 : QuadLayer := (.leaf certificateQuadLayers3Mask93)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0182 : QuadLayer := (.node layer3_0Part0180 layer3_0Part0181)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0183 : QuadLayer := (.leaf certificateQuadLayers3Mask94)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0184 : QuadLayer := (.leaf certificateQuadLayers3Mask95)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0185 : QuadLayer := (.node layer3_0Part0183 layer3_0Part0184)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0186 : QuadLayer := (.node layer3_0Part0182 layer3_0Part0185)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0187 : QuadLayer := (.node layer3_0Part0179 layer3_0Part0186)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0188 : QuadLayer := (.node layer3_0Part0172 layer3_0Part0187)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0189 : QuadLayer := (.node layer3_0Part0157 layer3_0Part0188)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0190 : QuadLayer := (.leaf certificateQuadLayers3Mask96)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0191 : QuadLayer := (.leaf certificateQuadLayers3Mask97)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0192 : QuadLayer := (.node layer3_0Part0190 layer3_0Part0191)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0193 : QuadLayer := (.leaf certificateQuadLayers3Mask98)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0194 : QuadLayer := (.leaf certificateQuadLayers3Mask99)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0195 : QuadLayer := (.node layer3_0Part0193 layer3_0Part0194)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0196 : QuadLayer := (.node layer3_0Part0192 layer3_0Part0195)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0197 : QuadLayer := (.leaf certificateQuadLayers3Mask100)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0198 : QuadLayer := (.leaf certificateQuadLayers3Mask101)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0199 : QuadLayer := (.node layer3_0Part0197 layer3_0Part0198)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0200 : QuadLayer := (.leaf certificateQuadLayers3Mask102)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0201 : QuadLayer := (.leaf certificateQuadLayers3Mask103)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0202 : QuadLayer := (.node layer3_0Part0200 layer3_0Part0201)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0203 : QuadLayer := (.node layer3_0Part0199 layer3_0Part0202)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0204 : QuadLayer := (.node layer3_0Part0196 layer3_0Part0203)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0205 : QuadLayer := (.leaf certificateQuadLayers3Mask104)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0206 : QuadLayer := (.leaf certificateQuadLayers3Mask105)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0207 : QuadLayer := (.node layer3_0Part0205 layer3_0Part0206)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0208 : QuadLayer := (.leaf certificateQuadLayers3Mask106)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0209 : QuadLayer := (.leaf certificateQuadLayers3Mask107)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0210 : QuadLayer := (.node layer3_0Part0208 layer3_0Part0209)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0211 : QuadLayer := (.node layer3_0Part0207 layer3_0Part0210)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0212 : QuadLayer := (.leaf certificateQuadLayers3Mask108)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0213 : QuadLayer := (.leaf certificateQuadLayers3Mask109)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0214 : QuadLayer := (.node layer3_0Part0212 layer3_0Part0213)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0215 : QuadLayer := (.leaf certificateQuadLayers3Mask110)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0216 : QuadLayer := (.leaf certificateQuadLayers3Mask111)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0217 : QuadLayer := (.node layer3_0Part0215 layer3_0Part0216)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0218 : QuadLayer := (.node layer3_0Part0214 layer3_0Part0217)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0219 : QuadLayer := (.node layer3_0Part0211 layer3_0Part0218)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0220 : QuadLayer := (.node layer3_0Part0204 layer3_0Part0219)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0221 : QuadLayer := (.leaf certificateQuadLayers3Mask112)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0222 : QuadLayer := (.leaf certificateQuadLayers3Mask113)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0223 : QuadLayer := (.node layer3_0Part0221 layer3_0Part0222)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0224 : QuadLayer := (.leaf certificateQuadLayers3Mask114)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0225 : QuadLayer := (.leaf certificateQuadLayers3Mask115)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0226 : QuadLayer := (.node layer3_0Part0224 layer3_0Part0225)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0227 : QuadLayer := (.node layer3_0Part0223 layer3_0Part0226)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0228 : QuadLayer := (.leaf certificateQuadLayers3Mask116)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0229 : QuadLayer := (.leaf certificateQuadLayers3Mask117)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0230 : QuadLayer := (.node layer3_0Part0228 layer3_0Part0229)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0231 : QuadLayer := (.leaf certificateQuadLayers3Mask118)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0232 : QuadLayer := (.leaf certificateQuadLayers3Mask119)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0233 : QuadLayer := (.node layer3_0Part0231 layer3_0Part0232)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0234 : QuadLayer := (.node layer3_0Part0230 layer3_0Part0233)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0235 : QuadLayer := (.node layer3_0Part0227 layer3_0Part0234)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0236 : QuadLayer := (.leaf certificateQuadLayers3Mask120)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0237 : QuadLayer := (.leaf certificateQuadLayers3Mask121)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0238 : QuadLayer := (.node layer3_0Part0236 layer3_0Part0237)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0239 : QuadLayer := (.leaf certificateQuadLayers3Mask122)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0240 : QuadLayer := (.leaf certificateQuadLayers3Mask123)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0241 : QuadLayer := (.node layer3_0Part0239 layer3_0Part0240)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0242 : QuadLayer := (.node layer3_0Part0238 layer3_0Part0241)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0243 : QuadLayer := (.leaf certificateQuadLayers3Mask124)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0244 : QuadLayer := (.leaf certificateQuadLayers3Mask125)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0245 : QuadLayer := (.node layer3_0Part0243 layer3_0Part0244)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0246 : QuadLayer := (.leaf certificateQuadLayers3Mask126)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0247 : QuadLayer := (.leaf certificateQuadLayers3Mask127)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0248 : QuadLayer := (.node layer3_0Part0246 layer3_0Part0247)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0249 : QuadLayer := (.node layer3_0Part0245 layer3_0Part0248)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0250 : QuadLayer := (.node layer3_0Part0242 layer3_0Part0249)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0251 : QuadLayer := (.node layer3_0Part0235 layer3_0Part0250)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0252 : QuadLayer := (.node layer3_0Part0220 layer3_0Part0251)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0253 : QuadLayer := (.node layer3_0Part0189 layer3_0Part0252)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0254 : QuadLayer := (.node layer3_0Part0126 layer3_0Part0253)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0255 : QuadLayer := (.leaf certificateQuadLayers3Mask128)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0256 : QuadLayer := (.leaf certificateQuadLayers3Mask129)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0257 : QuadLayer := (.node layer3_0Part0255 layer3_0Part0256)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0258 : QuadLayer := (.leaf certificateQuadLayers3Mask130)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0259 : QuadLayer := (.leaf certificateQuadLayers3Mask131)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0260 : QuadLayer := (.node layer3_0Part0258 layer3_0Part0259)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0261 : QuadLayer := (.node layer3_0Part0257 layer3_0Part0260)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0262 : QuadLayer := (.leaf certificateQuadLayers3Mask132)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0263 : QuadLayer := (.leaf certificateQuadLayers3Mask133)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0264 : QuadLayer := (.node layer3_0Part0262 layer3_0Part0263)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0265 : QuadLayer := (.leaf certificateQuadLayers3Mask134)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0266 : QuadLayer := (.leaf certificateQuadLayers3Mask135)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0267 : QuadLayer := (.node layer3_0Part0265 layer3_0Part0266)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0268 : QuadLayer := (.node layer3_0Part0264 layer3_0Part0267)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0269 : QuadLayer := (.node layer3_0Part0261 layer3_0Part0268)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0270 : QuadLayer := (.leaf certificateQuadLayers3Mask136)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0271 : QuadLayer := (.leaf certificateQuadLayers3Mask137)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0272 : QuadLayer := (.node layer3_0Part0270 layer3_0Part0271)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0273 : QuadLayer := (.leaf certificateQuadLayers3Mask138)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0274 : QuadLayer := (.leaf certificateQuadLayers3Mask139)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0275 : QuadLayer := (.node layer3_0Part0273 layer3_0Part0274)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0276 : QuadLayer := (.node layer3_0Part0272 layer3_0Part0275)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0277 : QuadLayer := (.leaf certificateQuadLayers3Mask140)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0278 : QuadLayer := (.leaf certificateQuadLayers3Mask141)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0279 : QuadLayer := (.node layer3_0Part0277 layer3_0Part0278)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0280 : QuadLayer := (.leaf certificateQuadLayers3Mask142)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0281 : QuadLayer := (.leaf certificateQuadLayers3Mask143)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0282 : QuadLayer := (.node layer3_0Part0280 layer3_0Part0281)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0283 : QuadLayer := (.node layer3_0Part0279 layer3_0Part0282)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0284 : QuadLayer := (.node layer3_0Part0276 layer3_0Part0283)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0285 : QuadLayer := (.node layer3_0Part0269 layer3_0Part0284)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0286 : QuadLayer := (.leaf certificateQuadLayers3Mask144)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0287 : QuadLayer := (.leaf certificateQuadLayers3Mask145)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0288 : QuadLayer := (.node layer3_0Part0286 layer3_0Part0287)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0289 : QuadLayer := (.leaf certificateQuadLayers3Mask146)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0290 : QuadLayer := (.leaf certificateQuadLayers3Mask147)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0291 : QuadLayer := (.node layer3_0Part0289 layer3_0Part0290)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0292 : QuadLayer := (.node layer3_0Part0288 layer3_0Part0291)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0293 : QuadLayer := (.leaf certificateQuadLayers3Mask148)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0294 : QuadLayer := (.leaf certificateQuadLayers3Mask149)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0295 : QuadLayer := (.node layer3_0Part0293 layer3_0Part0294)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0296 : QuadLayer := (.leaf certificateQuadLayers3Mask150)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0297 : QuadLayer := (.leaf certificateQuadLayers3Mask151)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0298 : QuadLayer := (.node layer3_0Part0296 layer3_0Part0297)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0299 : QuadLayer := (.node layer3_0Part0295 layer3_0Part0298)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0300 : QuadLayer := (.node layer3_0Part0292 layer3_0Part0299)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0301 : QuadLayer := (.leaf certificateQuadLayers3Mask152)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0302 : QuadLayer := (.leaf certificateQuadLayers3Mask153)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0303 : QuadLayer := (.node layer3_0Part0301 layer3_0Part0302)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0304 : QuadLayer := (.leaf certificateQuadLayers3Mask154)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0305 : QuadLayer := (.leaf certificateQuadLayers3Mask155)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0306 : QuadLayer := (.node layer3_0Part0304 layer3_0Part0305)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0307 : QuadLayer := (.node layer3_0Part0303 layer3_0Part0306)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0308 : QuadLayer := (.leaf certificateQuadLayers3Mask156)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0309 : QuadLayer := (.leaf certificateQuadLayers3Mask157)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0310 : QuadLayer := (.node layer3_0Part0308 layer3_0Part0309)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0311 : QuadLayer := (.leaf certificateQuadLayers3Mask158)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0312 : QuadLayer := (.leaf certificateQuadLayers3Mask159)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0313 : QuadLayer := (.node layer3_0Part0311 layer3_0Part0312)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0314 : QuadLayer := (.node layer3_0Part0310 layer3_0Part0313)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0315 : QuadLayer := (.node layer3_0Part0307 layer3_0Part0314)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0316 : QuadLayer := (.node layer3_0Part0300 layer3_0Part0315)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0317 : QuadLayer := (.node layer3_0Part0285 layer3_0Part0316)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0318 : QuadLayer := (.leaf certificateQuadLayers3Mask160)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0319 : QuadLayer := (.leaf certificateQuadLayers3Mask161)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0320 : QuadLayer := (.node layer3_0Part0318 layer3_0Part0319)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0321 : QuadLayer := (.leaf certificateQuadLayers3Mask162)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0322 : QuadLayer := (.leaf certificateQuadLayers3Mask163)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0323 : QuadLayer := (.node layer3_0Part0321 layer3_0Part0322)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0324 : QuadLayer := (.node layer3_0Part0320 layer3_0Part0323)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0325 : QuadLayer := (.leaf certificateQuadLayers3Mask164)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0326 : QuadLayer := (.leaf certificateQuadLayers3Mask165)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0327 : QuadLayer := (.node layer3_0Part0325 layer3_0Part0326)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0328 : QuadLayer := (.leaf certificateQuadLayers3Mask166)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0329 : QuadLayer := (.leaf certificateQuadLayers3Mask167)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0330 : QuadLayer := (.node layer3_0Part0328 layer3_0Part0329)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0331 : QuadLayer := (.node layer3_0Part0327 layer3_0Part0330)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0332 : QuadLayer := (.node layer3_0Part0324 layer3_0Part0331)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0333 : QuadLayer := (.leaf certificateQuadLayers3Mask168)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0334 : QuadLayer := (.leaf certificateQuadLayers3Mask169)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0335 : QuadLayer := (.node layer3_0Part0333 layer3_0Part0334)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0336 : QuadLayer := (.leaf certificateQuadLayers3Mask170)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0337 : QuadLayer := (.leaf certificateQuadLayers3Mask171)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0338 : QuadLayer := (.node layer3_0Part0336 layer3_0Part0337)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0339 : QuadLayer := (.node layer3_0Part0335 layer3_0Part0338)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0340 : QuadLayer := (.leaf certificateQuadLayers3Mask172)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0341 : QuadLayer := (.leaf certificateQuadLayers3Mask173)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0342 : QuadLayer := (.node layer3_0Part0340 layer3_0Part0341)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0343 : QuadLayer := (.leaf certificateQuadLayers3Mask174)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0344 : QuadLayer := (.leaf certificateQuadLayers3Mask175)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0345 : QuadLayer := (.node layer3_0Part0343 layer3_0Part0344)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0346 : QuadLayer := (.node layer3_0Part0342 layer3_0Part0345)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0347 : QuadLayer := (.node layer3_0Part0339 layer3_0Part0346)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0348 : QuadLayer := (.node layer3_0Part0332 layer3_0Part0347)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0349 : QuadLayer := (.leaf certificateQuadLayers3Mask176)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0350 : QuadLayer := (.leaf certificateQuadLayers3Mask177)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0351 : QuadLayer := (.node layer3_0Part0349 layer3_0Part0350)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0352 : QuadLayer := (.leaf certificateQuadLayers3Mask178)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0353 : QuadLayer := (.leaf certificateQuadLayers3Mask179)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0354 : QuadLayer := (.node layer3_0Part0352 layer3_0Part0353)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0355 : QuadLayer := (.node layer3_0Part0351 layer3_0Part0354)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0356 : QuadLayer := (.leaf certificateQuadLayers3Mask180)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0357 : QuadLayer := (.leaf certificateQuadLayers3Mask181)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0358 : QuadLayer := (.node layer3_0Part0356 layer3_0Part0357)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0359 : QuadLayer := (.leaf certificateQuadLayers3Mask182)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0360 : QuadLayer := (.leaf certificateQuadLayers3Mask183)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0361 : QuadLayer := (.node layer3_0Part0359 layer3_0Part0360)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0362 : QuadLayer := (.node layer3_0Part0358 layer3_0Part0361)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0363 : QuadLayer := (.node layer3_0Part0355 layer3_0Part0362)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0364 : QuadLayer := (.leaf certificateQuadLayers3Mask184)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0365 : QuadLayer := (.leaf certificateQuadLayers3Mask185)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0366 : QuadLayer := (.node layer3_0Part0364 layer3_0Part0365)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0367 : QuadLayer := (.leaf certificateQuadLayers3Mask186)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0368 : QuadLayer := (.leaf certificateQuadLayers3Mask187)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0369 : QuadLayer := (.node layer3_0Part0367 layer3_0Part0368)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0370 : QuadLayer := (.node layer3_0Part0366 layer3_0Part0369)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0371 : QuadLayer := (.leaf certificateQuadLayers3Mask188)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0372 : QuadLayer := (.leaf certificateQuadLayers3Mask189)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0373 : QuadLayer := (.node layer3_0Part0371 layer3_0Part0372)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0374 : QuadLayer := (.leaf certificateQuadLayers3Mask190)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0375 : QuadLayer := (.leaf certificateQuadLayers3Mask191)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0376 : QuadLayer := (.node layer3_0Part0374 layer3_0Part0375)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0377 : QuadLayer := (.node layer3_0Part0373 layer3_0Part0376)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0378 : QuadLayer := (.node layer3_0Part0370 layer3_0Part0377)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0379 : QuadLayer := (.node layer3_0Part0363 layer3_0Part0378)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0380 : QuadLayer := (.node layer3_0Part0348 layer3_0Part0379)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0381 : QuadLayer := (.node layer3_0Part0317 layer3_0Part0380)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0382 : QuadLayer := (.leaf certificateQuadLayers3Mask192)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0383 : QuadLayer := (.leaf certificateQuadLayers3Mask193)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0384 : QuadLayer := (.node layer3_0Part0382 layer3_0Part0383)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0385 : QuadLayer := (.leaf certificateQuadLayers3Mask194)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0386 : QuadLayer := (.leaf certificateQuadLayers3Mask195)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0387 : QuadLayer := (.node layer3_0Part0385 layer3_0Part0386)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0388 : QuadLayer := (.node layer3_0Part0384 layer3_0Part0387)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0389 : QuadLayer := (.leaf certificateQuadLayers3Mask196)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0390 : QuadLayer := (.leaf certificateQuadLayers3Mask197)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0391 : QuadLayer := (.node layer3_0Part0389 layer3_0Part0390)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0392 : QuadLayer := (.leaf certificateQuadLayers3Mask198)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0393 : QuadLayer := (.leaf certificateQuadLayers3Mask199)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0394 : QuadLayer := (.node layer3_0Part0392 layer3_0Part0393)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0395 : QuadLayer := (.node layer3_0Part0391 layer3_0Part0394)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0396 : QuadLayer := (.node layer3_0Part0388 layer3_0Part0395)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0397 : QuadLayer := (.leaf certificateQuadLayers3Mask200)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0398 : QuadLayer := (.leaf certificateQuadLayers3Mask201)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0399 : QuadLayer := (.node layer3_0Part0397 layer3_0Part0398)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0400 : QuadLayer := (.leaf certificateQuadLayers3Mask202)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0401 : QuadLayer := (.leaf certificateQuadLayers3Mask203)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0402 : QuadLayer := (.node layer3_0Part0400 layer3_0Part0401)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0403 : QuadLayer := (.node layer3_0Part0399 layer3_0Part0402)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0404 : QuadLayer := (.leaf certificateQuadLayers3Mask204)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0405 : QuadLayer := (.leaf certificateQuadLayers3Mask205)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0406 : QuadLayer := (.node layer3_0Part0404 layer3_0Part0405)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0407 : QuadLayer := (.leaf certificateQuadLayers3Mask206)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0408 : QuadLayer := (.leaf certificateQuadLayers3Mask207)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0409 : QuadLayer := (.node layer3_0Part0407 layer3_0Part0408)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0410 : QuadLayer := (.node layer3_0Part0406 layer3_0Part0409)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0411 : QuadLayer := (.node layer3_0Part0403 layer3_0Part0410)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0412 : QuadLayer := (.node layer3_0Part0396 layer3_0Part0411)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0413 : QuadLayer := (.leaf certificateQuadLayers3Mask208)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0414 : QuadLayer := (.leaf certificateQuadLayers3Mask209)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0415 : QuadLayer := (.node layer3_0Part0413 layer3_0Part0414)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0416 : QuadLayer := (.leaf certificateQuadLayers3Mask210)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0417 : QuadLayer := (.leaf certificateQuadLayers3Mask211)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0418 : QuadLayer := (.node layer3_0Part0416 layer3_0Part0417)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0419 : QuadLayer := (.node layer3_0Part0415 layer3_0Part0418)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0420 : QuadLayer := (.leaf certificateQuadLayers3Mask212)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0421 : QuadLayer := (.leaf certificateQuadLayers3Mask213)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0422 : QuadLayer := (.node layer3_0Part0420 layer3_0Part0421)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0423 : QuadLayer := (.leaf certificateQuadLayers3Mask214)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0424 : QuadLayer := (.leaf certificateQuadLayers3Mask215)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0425 : QuadLayer := (.node layer3_0Part0423 layer3_0Part0424)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0426 : QuadLayer := (.node layer3_0Part0422 layer3_0Part0425)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0427 : QuadLayer := (.node layer3_0Part0419 layer3_0Part0426)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0428 : QuadLayer := (.leaf certificateQuadLayers3Mask216)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0429 : QuadLayer := (.leaf certificateQuadLayers3Mask217)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0430 : QuadLayer := (.node layer3_0Part0428 layer3_0Part0429)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0431 : QuadLayer := (.leaf certificateQuadLayers3Mask218)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0432 : QuadLayer := (.leaf certificateQuadLayers3Mask219)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0433 : QuadLayer := (.node layer3_0Part0431 layer3_0Part0432)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0434 : QuadLayer := (.node layer3_0Part0430 layer3_0Part0433)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0435 : QuadLayer := (.leaf certificateQuadLayers3Mask220)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0436 : QuadLayer := (.leaf certificateQuadLayers3Mask221)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0437 : QuadLayer := (.node layer3_0Part0435 layer3_0Part0436)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0438 : QuadLayer := (.leaf certificateQuadLayers3Mask222)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0439 : QuadLayer := (.leaf certificateQuadLayers3Mask223)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0440 : QuadLayer := (.node layer3_0Part0438 layer3_0Part0439)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0441 : QuadLayer := (.node layer3_0Part0437 layer3_0Part0440)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0442 : QuadLayer := (.node layer3_0Part0434 layer3_0Part0441)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0443 : QuadLayer := (.node layer3_0Part0427 layer3_0Part0442)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0444 : QuadLayer := (.node layer3_0Part0412 layer3_0Part0443)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0445 : QuadLayer := (.leaf certificateQuadLayers3Mask224)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0446 : QuadLayer := (.leaf certificateQuadLayers3Mask225)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0447 : QuadLayer := (.node layer3_0Part0445 layer3_0Part0446)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0448 : QuadLayer := (.leaf certificateQuadLayers3Mask226)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0449 : QuadLayer := (.leaf certificateQuadLayers3Mask227)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0450 : QuadLayer := (.node layer3_0Part0448 layer3_0Part0449)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0451 : QuadLayer := (.node layer3_0Part0447 layer3_0Part0450)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0452 : QuadLayer := (.leaf certificateQuadLayers3Mask228)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0453 : QuadLayer := (.leaf certificateQuadLayers3Mask229)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0454 : QuadLayer := (.node layer3_0Part0452 layer3_0Part0453)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0455 : QuadLayer := (.leaf certificateQuadLayers3Mask230)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0456 : QuadLayer := (.leaf certificateQuadLayers3Mask231)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0457 : QuadLayer := (.node layer3_0Part0455 layer3_0Part0456)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0458 : QuadLayer := (.node layer3_0Part0454 layer3_0Part0457)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0459 : QuadLayer := (.node layer3_0Part0451 layer3_0Part0458)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0460 : QuadLayer := (.leaf certificateQuadLayers3Mask232)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0461 : QuadLayer := (.leaf certificateQuadLayers3Mask233)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0462 : QuadLayer := (.node layer3_0Part0460 layer3_0Part0461)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0463 : QuadLayer := (.leaf certificateQuadLayers3Mask234)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0464 : QuadLayer := (.leaf certificateQuadLayers3Mask235)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0465 : QuadLayer := (.node layer3_0Part0463 layer3_0Part0464)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0466 : QuadLayer := (.node layer3_0Part0462 layer3_0Part0465)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0467 : QuadLayer := (.leaf certificateQuadLayers3Mask236)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0468 : QuadLayer := (.leaf certificateQuadLayers3Mask237)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0469 : QuadLayer := (.node layer3_0Part0467 layer3_0Part0468)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0470 : QuadLayer := (.leaf certificateQuadLayers3Mask238)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0471 : QuadLayer := (.leaf certificateQuadLayers3Mask239)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0472 : QuadLayer := (.node layer3_0Part0470 layer3_0Part0471)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0473 : QuadLayer := (.node layer3_0Part0469 layer3_0Part0472)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0474 : QuadLayer := (.node layer3_0Part0466 layer3_0Part0473)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0475 : QuadLayer := (.node layer3_0Part0459 layer3_0Part0474)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0476 : QuadLayer := (.leaf certificateQuadLayers3Mask240)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0477 : QuadLayer := (.leaf certificateQuadLayers3Mask241)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0478 : QuadLayer := (.node layer3_0Part0476 layer3_0Part0477)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0479 : QuadLayer := (.leaf certificateQuadLayers3Mask242)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0480 : QuadLayer := (.leaf certificateQuadLayers3Mask243)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0481 : QuadLayer := (.node layer3_0Part0479 layer3_0Part0480)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0482 : QuadLayer := (.node layer3_0Part0478 layer3_0Part0481)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0483 : QuadLayer := (.leaf certificateQuadLayers3Mask244)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0484 : QuadLayer := (.leaf certificateQuadLayers3Mask245)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0485 : QuadLayer := (.node layer3_0Part0483 layer3_0Part0484)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0486 : QuadLayer := (.leaf certificateQuadLayers3Mask246)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0487 : QuadLayer := (.leaf certificateQuadLayers3Mask247)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0488 : QuadLayer := (.node layer3_0Part0486 layer3_0Part0487)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0489 : QuadLayer := (.node layer3_0Part0485 layer3_0Part0488)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0490 : QuadLayer := (.node layer3_0Part0482 layer3_0Part0489)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0491 : QuadLayer := (.leaf certificateQuadLayers3Mask248)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0492 : QuadLayer := (.leaf certificateQuadLayers3Mask249)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0493 : QuadLayer := (.node layer3_0Part0491 layer3_0Part0492)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0494 : QuadLayer := (.leaf certificateQuadLayers3Mask250)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0495 : QuadLayer := (.leaf certificateQuadLayers3Mask251)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0496 : QuadLayer := (.node layer3_0Part0494 layer3_0Part0495)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0497 : QuadLayer := (.node layer3_0Part0493 layer3_0Part0496)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0498 : QuadLayer := (.leaf certificateQuadLayers3Mask252)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0499 : QuadLayer := (.leaf certificateQuadLayers3Mask253)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0500 : QuadLayer := (.node layer3_0Part0498 layer3_0Part0499)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0501 : QuadLayer := (.leaf certificateQuadLayers3Mask254)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0502 : QuadLayer := (.leaf certificateQuadLayers3Mask255)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0503 : QuadLayer := (.node layer3_0Part0501 layer3_0Part0502)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0504 : QuadLayer := (.node layer3_0Part0500 layer3_0Part0503)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0505 : QuadLayer := (.node layer3_0Part0497 layer3_0Part0504)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0506 : QuadLayer := (.node layer3_0Part0490 layer3_0Part0505)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0507 : QuadLayer := (.node layer3_0Part0475 layer3_0Part0506)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0508 : QuadLayer := (.node layer3_0Part0444 layer3_0Part0507)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0509 : QuadLayer := (.node layer3_0Part0381 layer3_0Part0508)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0510 : QuadLayer := (.node layer3_0Part0254 layer3_0Part0509)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0511 : QuadLayer := (.leaf certificateQuadLayers3Mask256)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0512 : QuadLayer := (.leaf certificateQuadLayers3Mask257)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0513 : QuadLayer := (.node layer3_0Part0511 layer3_0Part0512)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0514 : QuadLayer := (.leaf certificateQuadLayers3Mask258)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0515 : QuadLayer := (.leaf certificateQuadLayers3Mask259)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0516 : QuadLayer := (.node layer3_0Part0514 layer3_0Part0515)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0517 : QuadLayer := (.node layer3_0Part0513 layer3_0Part0516)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0518 : QuadLayer := (.leaf certificateQuadLayers3Mask260)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0519 : QuadLayer := (.leaf certificateQuadLayers3Mask261)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0520 : QuadLayer := (.node layer3_0Part0518 layer3_0Part0519)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0521 : QuadLayer := (.leaf certificateQuadLayers3Mask262)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0522 : QuadLayer := (.leaf certificateQuadLayers3Mask263)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0523 : QuadLayer := (.node layer3_0Part0521 layer3_0Part0522)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0524 : QuadLayer := (.node layer3_0Part0520 layer3_0Part0523)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0525 : QuadLayer := (.node layer3_0Part0517 layer3_0Part0524)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0526 : QuadLayer := (.leaf certificateQuadLayers3Mask264)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0527 : QuadLayer := (.leaf certificateQuadLayers3Mask265)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0528 : QuadLayer := (.node layer3_0Part0526 layer3_0Part0527)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0529 : QuadLayer := (.leaf certificateQuadLayers3Mask266)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0530 : QuadLayer := (.leaf certificateQuadLayers3Mask267)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0531 : QuadLayer := (.node layer3_0Part0529 layer3_0Part0530)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0532 : QuadLayer := (.node layer3_0Part0528 layer3_0Part0531)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0533 : QuadLayer := (.leaf certificateQuadLayers3Mask268)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0534 : QuadLayer := (.leaf certificateQuadLayers3Mask269)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0535 : QuadLayer := (.node layer3_0Part0533 layer3_0Part0534)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0536 : QuadLayer := (.leaf certificateQuadLayers3Mask270)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0537 : QuadLayer := (.leaf certificateQuadLayers3Mask271)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0538 : QuadLayer := (.node layer3_0Part0536 layer3_0Part0537)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0539 : QuadLayer := (.node layer3_0Part0535 layer3_0Part0538)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0540 : QuadLayer := (.node layer3_0Part0532 layer3_0Part0539)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0541 : QuadLayer := (.node layer3_0Part0525 layer3_0Part0540)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0542 : QuadLayer := (.leaf certificateQuadLayers3Mask272)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0543 : QuadLayer := (.leaf certificateQuadLayers3Mask273)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0544 : QuadLayer := (.node layer3_0Part0542 layer3_0Part0543)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0545 : QuadLayer := (.leaf certificateQuadLayers3Mask274)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0546 : QuadLayer := (.leaf certificateQuadLayers3Mask275)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0547 : QuadLayer := (.node layer3_0Part0545 layer3_0Part0546)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0548 : QuadLayer := (.node layer3_0Part0544 layer3_0Part0547)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0549 : QuadLayer := (.leaf certificateQuadLayers3Mask276)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0550 : QuadLayer := (.leaf certificateQuadLayers3Mask277)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0551 : QuadLayer := (.node layer3_0Part0549 layer3_0Part0550)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0552 : QuadLayer := (.leaf certificateQuadLayers3Mask278)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0553 : QuadLayer := (.leaf certificateQuadLayers3Mask279)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0554 : QuadLayer := (.node layer3_0Part0552 layer3_0Part0553)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0555 : QuadLayer := (.node layer3_0Part0551 layer3_0Part0554)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0556 : QuadLayer := (.node layer3_0Part0548 layer3_0Part0555)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0557 : QuadLayer := (.leaf certificateQuadLayers3Mask280)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0558 : QuadLayer := (.leaf certificateQuadLayers3Mask281)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0559 : QuadLayer := (.node layer3_0Part0557 layer3_0Part0558)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0560 : QuadLayer := (.leaf certificateQuadLayers3Mask282)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0561 : QuadLayer := (.leaf certificateQuadLayers3Mask283)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0562 : QuadLayer := (.node layer3_0Part0560 layer3_0Part0561)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0563 : QuadLayer := (.node layer3_0Part0559 layer3_0Part0562)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0564 : QuadLayer := (.leaf certificateQuadLayers3Mask284)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0565 : QuadLayer := (.leaf certificateQuadLayers3Mask285)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0566 : QuadLayer := (.node layer3_0Part0564 layer3_0Part0565)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0567 : QuadLayer := (.leaf certificateQuadLayers3Mask286)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0568 : QuadLayer := (.leaf certificateQuadLayers3Mask287)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0569 : QuadLayer := (.node layer3_0Part0567 layer3_0Part0568)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0570 : QuadLayer := (.node layer3_0Part0566 layer3_0Part0569)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0571 : QuadLayer := (.node layer3_0Part0563 layer3_0Part0570)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0572 : QuadLayer := (.node layer3_0Part0556 layer3_0Part0571)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0573 : QuadLayer := (.node layer3_0Part0541 layer3_0Part0572)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0575 : QuadLayer := (.node layer3_0Part0573 layer3_0Part0574)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0577 : QuadLayer := (.node layer3_0Part0575 layer3_0Part0576)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0579 : QuadLayer := (.node layer3_0Part0577 layer3_0Part0578)
/-- Generated certificate helper. -/
noncomputable def layer3_0Part0580 : QuadLayer := (.node layer3_0Part0510 layer3_0Part0579)

/-- Generated certificate root. -/
noncomputable def L0 : QuadLayer := layer3_0Part0580

end Sun273568.Quad.Prune3
