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

/-- Four-prime pruning layer `L0` for the quad layers5layer0 case. -/
noncomputable def layer5x0Part0000 : QuadLayer := (.leaf certificateQuadLayers5Mask0)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0001 : QuadLayer := (.leaf certificateQuadLayers5Mask1)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0002 : QuadLayer := (.node layer5x0Part0000 layer5x0Part0001)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0003 : QuadLayer := (.leaf certificateQuadLayers5Mask2)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0004 : QuadLayer := (.leaf certificateQuadLayers5Mask3)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0005 : QuadLayer := (.node layer5x0Part0003 layer5x0Part0004)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0006 : QuadLayer := (.node layer5x0Part0002 layer5x0Part0005)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0007 : QuadLayer := (.leaf certificateQuadLayers5Mask4)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0008 : QuadLayer := (.leaf certificateQuadLayers5Mask5)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0009 : QuadLayer := (.node layer5x0Part0007 layer5x0Part0008)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0010 : QuadLayer := (.leaf certificateQuadLayers5Mask6)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0011 : QuadLayer := (.leaf certificateQuadLayers5Mask7)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0012 : QuadLayer := (.node layer5x0Part0010 layer5x0Part0011)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0013 : QuadLayer := (.node layer5x0Part0009 layer5x0Part0012)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0014 : QuadLayer := (.node layer5x0Part0006 layer5x0Part0013)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0015 : QuadLayer := (.leaf certificateQuadLayers5Mask8)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0016 : QuadLayer := (.leaf certificateQuadLayers5Mask9)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0017 : QuadLayer := (.node layer5x0Part0015 layer5x0Part0016)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0018 : QuadLayer := (.leaf certificateQuadLayers5Mask10)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0019 : QuadLayer := (.leaf certificateQuadLayers5Mask11)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0020 : QuadLayer := (.node layer5x0Part0018 layer5x0Part0019)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0021 : QuadLayer := (.node layer5x0Part0017 layer5x0Part0020)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0022 : QuadLayer := (.leaf certificateQuadLayers5Mask12)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0023 : QuadLayer := (.leaf certificateQuadLayers5Mask13)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0024 : QuadLayer := (.node layer5x0Part0022 layer5x0Part0023)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0025 : QuadLayer := (.leaf certificateQuadLayers5Mask14)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0026 : QuadLayer := (.leaf certificateQuadLayers5Mask15)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0027 : QuadLayer := (.node layer5x0Part0025 layer5x0Part0026)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0028 : QuadLayer := (.node layer5x0Part0024 layer5x0Part0027)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0029 : QuadLayer := (.node layer5x0Part0021 layer5x0Part0028)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0030 : QuadLayer := (.node layer5x0Part0014 layer5x0Part0029)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0031 : QuadLayer := (.leaf certificateQuadLayers5Mask16)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0032 : QuadLayer := (.leaf certificateQuadLayers5Mask17)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0033 : QuadLayer := (.node layer5x0Part0031 layer5x0Part0032)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0034 : QuadLayer := (.leaf certificateQuadLayers5Mask18)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0035 : QuadLayer := (.leaf certificateQuadLayers5Mask19)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0036 : QuadLayer := (.node layer5x0Part0034 layer5x0Part0035)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0037 : QuadLayer := (.node layer5x0Part0033 layer5x0Part0036)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0038 : QuadLayer := (.leaf certificateQuadLayers5Mask20)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0039 : QuadLayer := (.leaf certificateQuadLayers5Mask21)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0040 : QuadLayer := (.node layer5x0Part0038 layer5x0Part0039)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0041 : QuadLayer := (.leaf certificateQuadLayers5Mask22)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0042 : QuadLayer := (.leaf certificateQuadLayers5Mask23)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0043 : QuadLayer := (.node layer5x0Part0041 layer5x0Part0042)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0044 : QuadLayer := (.node layer5x0Part0040 layer5x0Part0043)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0045 : QuadLayer := (.node layer5x0Part0037 layer5x0Part0044)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0046 : QuadLayer := (.leaf certificateQuadLayers5Mask24)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0047 : QuadLayer := (.leaf certificateQuadLayers5Mask25)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0048 : QuadLayer := (.node layer5x0Part0046 layer5x0Part0047)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0049 : QuadLayer := (.leaf certificateQuadLayers5Mask26)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0050 : QuadLayer := (.leaf certificateQuadLayers5Mask27)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0051 : QuadLayer := (.node layer5x0Part0049 layer5x0Part0050)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0052 : QuadLayer := (.node layer5x0Part0048 layer5x0Part0051)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0053 : QuadLayer := (.leaf certificateQuadLayers5Mask28)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0054 : QuadLayer := (.leaf certificateQuadLayers5Mask29)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0055 : QuadLayer := (.node layer5x0Part0053 layer5x0Part0054)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0056 : QuadLayer := (.leaf certificateQuadLayers5Mask30)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0057 : QuadLayer := (.leaf certificateQuadLayers5Mask31)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0058 : QuadLayer := (.node layer5x0Part0056 layer5x0Part0057)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0059 : QuadLayer := (.node layer5x0Part0055 layer5x0Part0058)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0060 : QuadLayer := (.node layer5x0Part0052 layer5x0Part0059)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0061 : QuadLayer := (.node layer5x0Part0045 layer5x0Part0060)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0062 : QuadLayer := (.node layer5x0Part0030 layer5x0Part0061)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0063 : QuadLayer := (.leaf certificateQuadLayers5Mask32)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0064 : QuadLayer := (.leaf certificateQuadLayers5Mask33)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0065 : QuadLayer := (.node layer5x0Part0063 layer5x0Part0064)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0066 : QuadLayer := (.leaf certificateQuadLayers5Mask34)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0067 : QuadLayer := (.leaf certificateQuadLayers5Mask35)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0068 : QuadLayer := (.node layer5x0Part0066 layer5x0Part0067)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0069 : QuadLayer := (.node layer5x0Part0065 layer5x0Part0068)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0070 : QuadLayer := (.leaf certificateQuadLayers5Mask36)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0071 : QuadLayer := (.leaf certificateQuadLayers5Mask37)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0072 : QuadLayer := (.node layer5x0Part0070 layer5x0Part0071)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0073 : QuadLayer := (.leaf certificateQuadLayers5Mask38)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0074 : QuadLayer := (.leaf certificateQuadLayers5Mask39)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0075 : QuadLayer := (.node layer5x0Part0073 layer5x0Part0074)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0076 : QuadLayer := (.node layer5x0Part0072 layer5x0Part0075)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0077 : QuadLayer := (.node layer5x0Part0069 layer5x0Part0076)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0078 : QuadLayer := (.leaf certificateQuadLayers5Mask40)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0079 : QuadLayer := (.leaf certificateQuadLayers5Mask41)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0080 : QuadLayer := (.node layer5x0Part0078 layer5x0Part0079)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0081 : QuadLayer := (.leaf certificateQuadLayers5Mask42)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0082 : QuadLayer := (.leaf certificateQuadLayers5Mask43)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0083 : QuadLayer := (.node layer5x0Part0081 layer5x0Part0082)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0084 : QuadLayer := (.node layer5x0Part0080 layer5x0Part0083)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0085 : QuadLayer := (.leaf certificateQuadLayers5Mask44)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0086 : QuadLayer := (.leaf certificateQuadLayers5Mask45)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0087 : QuadLayer := (.node layer5x0Part0085 layer5x0Part0086)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0088 : QuadLayer := (.leaf certificateQuadLayers5Mask46)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0089 : QuadLayer := (.leaf certificateQuadLayers5Mask47)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0090 : QuadLayer := (.node layer5x0Part0088 layer5x0Part0089)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0091 : QuadLayer := (.node layer5x0Part0087 layer5x0Part0090)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0092 : QuadLayer := (.node layer5x0Part0084 layer5x0Part0091)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0093 : QuadLayer := (.node layer5x0Part0077 layer5x0Part0092)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0094 : QuadLayer := (.leaf certificateQuadLayers5Mask48)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0095 : QuadLayer := (.leaf certificateQuadLayers5Mask49)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0096 : QuadLayer := (.node layer5x0Part0094 layer5x0Part0095)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0097 : QuadLayer := (.leaf certificateQuadLayers5Mask50)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0098 : QuadLayer := (.leaf certificateQuadLayers5Mask51)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0099 : QuadLayer := (.node layer5x0Part0097 layer5x0Part0098)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0100 : QuadLayer := (.node layer5x0Part0096 layer5x0Part0099)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0101 : QuadLayer := (.leaf certificateQuadLayers5Mask52)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0102 : QuadLayer := (.leaf certificateQuadLayers5Mask53)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0103 : QuadLayer := (.node layer5x0Part0101 layer5x0Part0102)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0104 : QuadLayer := (.leaf certificateQuadLayers5Mask54)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0105 : QuadLayer := (.leaf certificateQuadLayers5Mask55)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0106 : QuadLayer := (.node layer5x0Part0104 layer5x0Part0105)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0107 : QuadLayer := (.node layer5x0Part0103 layer5x0Part0106)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0108 : QuadLayer := (.node layer5x0Part0100 layer5x0Part0107)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0109 : QuadLayer := (.leaf certificateQuadLayers5Mask56)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0110 : QuadLayer := (.leaf certificateQuadLayers5Mask57)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0111 : QuadLayer := (.node layer5x0Part0109 layer5x0Part0110)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0112 : QuadLayer := (.leaf certificateQuadLayers5Mask58)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0113 : QuadLayer := (.leaf certificateQuadLayers5Mask59)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0114 : QuadLayer := (.node layer5x0Part0112 layer5x0Part0113)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0115 : QuadLayer := (.node layer5x0Part0111 layer5x0Part0114)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0116 : QuadLayer := (.leaf certificateQuadLayers5Mask60)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0117 : QuadLayer := (.leaf certificateQuadLayers5Mask61)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0118 : QuadLayer := (.node layer5x0Part0116 layer5x0Part0117)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0119 : QuadLayer := (.leaf certificateQuadLayers5Mask62)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0120 : QuadLayer := (.leaf certificateQuadLayers5Mask63)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0121 : QuadLayer := (.node layer5x0Part0119 layer5x0Part0120)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0122 : QuadLayer := (.node layer5x0Part0118 layer5x0Part0121)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0123 : QuadLayer := (.node layer5x0Part0115 layer5x0Part0122)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0124 : QuadLayer := (.node layer5x0Part0108 layer5x0Part0123)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0125 : QuadLayer := (.node layer5x0Part0093 layer5x0Part0124)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0126 : QuadLayer := (.node layer5x0Part0062 layer5x0Part0125)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0127 : QuadLayer := (.leaf certificateQuadLayers5Mask64)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0128 : QuadLayer := (.leaf certificateQuadLayers5Mask65)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0129 : QuadLayer := (.node layer5x0Part0127 layer5x0Part0128)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0130 : QuadLayer := (.leaf certificateQuadLayers5Mask66)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0131 : QuadLayer := (.leaf certificateQuadLayers5Mask67)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0132 : QuadLayer := (.node layer5x0Part0130 layer5x0Part0131)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0133 : QuadLayer := (.node layer5x0Part0129 layer5x0Part0132)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0134 : QuadLayer := (.leaf certificateQuadLayers5Mask68)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0135 : QuadLayer := (.leaf certificateQuadLayers5Mask69)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0136 : QuadLayer := (.node layer5x0Part0134 layer5x0Part0135)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0137 : QuadLayer := (.leaf certificateQuadLayers5Mask70)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0138 : QuadLayer := (.leaf certificateQuadLayers5Mask71)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0139 : QuadLayer := (.node layer5x0Part0137 layer5x0Part0138)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0140 : QuadLayer := (.node layer5x0Part0136 layer5x0Part0139)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0141 : QuadLayer := (.node layer5x0Part0133 layer5x0Part0140)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0142 : QuadLayer := (.leaf certificateQuadLayers5Mask72)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0143 : QuadLayer := (.leaf certificateQuadLayers5Mask73)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0144 : QuadLayer := (.node layer5x0Part0142 layer5x0Part0143)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0145 : QuadLayer := (.leaf certificateQuadLayers5Mask74)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0146 : QuadLayer := (.leaf certificateQuadLayers5Mask75)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0147 : QuadLayer := (.node layer5x0Part0145 layer5x0Part0146)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0148 : QuadLayer := (.node layer5x0Part0144 layer5x0Part0147)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0149 : QuadLayer := (.leaf certificateQuadLayers5Mask76)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0150 : QuadLayer := (.leaf certificateQuadLayers5Mask77)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0151 : QuadLayer := (.node layer5x0Part0149 layer5x0Part0150)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0152 : QuadLayer := (.leaf certificateQuadLayers5Mask78)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0153 : QuadLayer := (.leaf certificateQuadLayers5Mask79)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0154 : QuadLayer := (.node layer5x0Part0152 layer5x0Part0153)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0155 : QuadLayer := (.node layer5x0Part0151 layer5x0Part0154)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0156 : QuadLayer := (.node layer5x0Part0148 layer5x0Part0155)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0157 : QuadLayer := (.node layer5x0Part0141 layer5x0Part0156)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0158 : QuadLayer := (.leaf certificateQuadLayers5Mask80)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0159 : QuadLayer := (.leaf certificateQuadLayers5Mask81)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0160 : QuadLayer := (.node layer5x0Part0158 layer5x0Part0159)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0161 : QuadLayer := (.leaf certificateQuadLayers5Mask82)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0162 : QuadLayer := (.leaf certificateQuadLayers5Mask83)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0163 : QuadLayer := (.node layer5x0Part0161 layer5x0Part0162)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0164 : QuadLayer := (.node layer5x0Part0160 layer5x0Part0163)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0165 : QuadLayer := (.leaf certificateQuadLayers5Mask84)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0166 : QuadLayer := (.leaf certificateQuadLayers5Mask85)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0167 : QuadLayer := (.node layer5x0Part0165 layer5x0Part0166)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0168 : QuadLayer := (.leaf certificateQuadLayers5Mask86)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0169 : QuadLayer := (.leaf certificateQuadLayers5Mask87)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0170 : QuadLayer := (.node layer5x0Part0168 layer5x0Part0169)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0171 : QuadLayer := (.node layer5x0Part0167 layer5x0Part0170)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0172 : QuadLayer := (.node layer5x0Part0164 layer5x0Part0171)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0173 : QuadLayer := (.leaf certificateQuadLayers5Mask88)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0174 : QuadLayer := (.leaf certificateQuadLayers5Mask89)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0175 : QuadLayer := (.node layer5x0Part0173 layer5x0Part0174)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0176 : QuadLayer := (.leaf certificateQuadLayers5Mask90)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0177 : QuadLayer := (.leaf certificateQuadLayers5Mask91)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0178 : QuadLayer := (.node layer5x0Part0176 layer5x0Part0177)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0179 : QuadLayer := (.node layer5x0Part0175 layer5x0Part0178)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0180 : QuadLayer := (.leaf certificateQuadLayers5Mask92)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0181 : QuadLayer := (.leaf certificateQuadLayers5Mask93)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0182 : QuadLayer := (.node layer5x0Part0180 layer5x0Part0181)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0183 : QuadLayer := (.leaf certificateQuadLayers5Mask94)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0184 : QuadLayer := (.leaf certificateQuadLayers5Mask95)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0185 : QuadLayer := (.node layer5x0Part0183 layer5x0Part0184)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0186 : QuadLayer := (.node layer5x0Part0182 layer5x0Part0185)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0187 : QuadLayer := (.node layer5x0Part0179 layer5x0Part0186)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0188 : QuadLayer := (.node layer5x0Part0172 layer5x0Part0187)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0189 : QuadLayer := (.node layer5x0Part0157 layer5x0Part0188)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0190 : QuadLayer := (.leaf certificateQuadLayers5Mask96)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0191 : QuadLayer := (.leaf certificateQuadLayers5Mask97)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0192 : QuadLayer := (.node layer5x0Part0190 layer5x0Part0191)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0193 : QuadLayer := (.leaf certificateQuadLayers5Mask98)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0194 : QuadLayer := (.leaf certificateQuadLayers5Mask99)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0195 : QuadLayer := (.node layer5x0Part0193 layer5x0Part0194)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0196 : QuadLayer := (.node layer5x0Part0192 layer5x0Part0195)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0197 : QuadLayer := (.leaf certificateQuadLayers5Mask100)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0198 : QuadLayer := (.leaf certificateQuadLayers5Mask101)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0199 : QuadLayer := (.node layer5x0Part0197 layer5x0Part0198)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0200 : QuadLayer := (.leaf certificateQuadLayers5Mask102)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0201 : QuadLayer := (.leaf certificateQuadLayers5Mask103)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0202 : QuadLayer := (.node layer5x0Part0200 layer5x0Part0201)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0203 : QuadLayer := (.node layer5x0Part0199 layer5x0Part0202)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0204 : QuadLayer := (.node layer5x0Part0196 layer5x0Part0203)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0205 : QuadLayer := (.leaf certificateQuadLayers5Mask104)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0206 : QuadLayer := (.leaf certificateQuadLayers5Mask105)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0207 : QuadLayer := (.node layer5x0Part0205 layer5x0Part0206)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0208 : QuadLayer := (.leaf certificateQuadLayers5Mask106)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0209 : QuadLayer := (.leaf certificateQuadLayers5Mask107)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0210 : QuadLayer := (.node layer5x0Part0208 layer5x0Part0209)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0211 : QuadLayer := (.node layer5x0Part0207 layer5x0Part0210)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0212 : QuadLayer := (.leaf certificateQuadLayers5Mask108)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0213 : QuadLayer := (.leaf certificateQuadLayers5Mask109)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0214 : QuadLayer := (.node layer5x0Part0212 layer5x0Part0213)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0215 : QuadLayer := (.leaf certificateQuadLayers5Mask110)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0216 : QuadLayer := (.leaf certificateQuadLayers5Mask111)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0217 : QuadLayer := (.node layer5x0Part0215 layer5x0Part0216)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0218 : QuadLayer := (.node layer5x0Part0214 layer5x0Part0217)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0219 : QuadLayer := (.node layer5x0Part0211 layer5x0Part0218)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0220 : QuadLayer := (.node layer5x0Part0204 layer5x0Part0219)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0221 : QuadLayer := (.leaf certificateQuadLayers5Mask112)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0222 : QuadLayer := (.leaf certificateQuadLayers5Mask113)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0223 : QuadLayer := (.node layer5x0Part0221 layer5x0Part0222)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0224 : QuadLayer := (.leaf certificateQuadLayers5Mask114)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0225 : QuadLayer := (.leaf certificateQuadLayers5Mask115)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0226 : QuadLayer := (.node layer5x0Part0224 layer5x0Part0225)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0227 : QuadLayer := (.node layer5x0Part0223 layer5x0Part0226)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0228 : QuadLayer := (.leaf certificateQuadLayers5Mask116)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0229 : QuadLayer := (.leaf certificateQuadLayers5Mask117)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0230 : QuadLayer := (.node layer5x0Part0228 layer5x0Part0229)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0231 : QuadLayer := (.leaf certificateQuadLayers5Mask118)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0232 : QuadLayer := (.leaf certificateQuadLayers5Mask119)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0233 : QuadLayer := (.node layer5x0Part0231 layer5x0Part0232)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0234 : QuadLayer := (.node layer5x0Part0230 layer5x0Part0233)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0235 : QuadLayer := (.node layer5x0Part0227 layer5x0Part0234)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0236 : QuadLayer := (.leaf certificateQuadLayers5Mask120)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0237 : QuadLayer := (.leaf certificateQuadLayers5Mask121)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0238 : QuadLayer := (.node layer5x0Part0236 layer5x0Part0237)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0239 : QuadLayer := (.leaf certificateQuadLayers5Mask122)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0240 : QuadLayer := (.leaf certificateQuadLayers5Mask123)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0241 : QuadLayer := (.node layer5x0Part0239 layer5x0Part0240)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0242 : QuadLayer := (.node layer5x0Part0238 layer5x0Part0241)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0243 : QuadLayer := (.leaf certificateQuadLayers5Mask124)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0244 : QuadLayer := (.leaf certificateQuadLayers5Mask125)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0245 : QuadLayer := (.node layer5x0Part0243 layer5x0Part0244)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0246 : QuadLayer := (.leaf certificateQuadLayers5Mask126)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0247 : QuadLayer := (.leaf certificateQuadLayers5Mask127)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0248 : QuadLayer := (.node layer5x0Part0246 layer5x0Part0247)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0249 : QuadLayer := (.node layer5x0Part0245 layer5x0Part0248)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0250 : QuadLayer := (.node layer5x0Part0242 layer5x0Part0249)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0251 : QuadLayer := (.node layer5x0Part0235 layer5x0Part0250)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0252 : QuadLayer := (.node layer5x0Part0220 layer5x0Part0251)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0253 : QuadLayer := (.node layer5x0Part0189 layer5x0Part0252)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0254 : QuadLayer := (.node layer5x0Part0126 layer5x0Part0253)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0255 : QuadLayer := (.leaf certificateQuadLayers5Mask128)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0256 : QuadLayer := (.leaf certificateQuadLayers5Mask129)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0257 : QuadLayer := (.node layer5x0Part0255 layer5x0Part0256)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0258 : QuadLayer := (.leaf certificateQuadLayers5Mask130)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0259 : QuadLayer := (.leaf certificateQuadLayers5Mask131)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0260 : QuadLayer := (.node layer5x0Part0258 layer5x0Part0259)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0261 : QuadLayer := (.node layer5x0Part0257 layer5x0Part0260)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0262 : QuadLayer := (.leaf certificateQuadLayers5Mask132)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0263 : QuadLayer := (.leaf certificateQuadLayers5Mask133)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0264 : QuadLayer := (.node layer5x0Part0262 layer5x0Part0263)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0265 : QuadLayer := (.leaf certificateQuadLayers5Mask134)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0266 : QuadLayer := (.leaf certificateQuadLayers5Mask135)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0267 : QuadLayer := (.node layer5x0Part0265 layer5x0Part0266)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0268 : QuadLayer := (.node layer5x0Part0264 layer5x0Part0267)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0269 : QuadLayer := (.node layer5x0Part0261 layer5x0Part0268)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0270 : QuadLayer := (.leaf certificateQuadLayers5Mask136)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0271 : QuadLayer := (.leaf certificateQuadLayers5Mask137)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0272 : QuadLayer := (.node layer5x0Part0270 layer5x0Part0271)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0273 : QuadLayer := (.leaf certificateQuadLayers5Mask138)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0274 : QuadLayer := (.leaf certificateQuadLayers5Mask139)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0275 : QuadLayer := (.node layer5x0Part0273 layer5x0Part0274)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0276 : QuadLayer := (.node layer5x0Part0272 layer5x0Part0275)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0277 : QuadLayer := (.leaf certificateQuadLayers5Mask140)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0278 : QuadLayer := (.leaf certificateQuadLayers5Mask141)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0279 : QuadLayer := (.node layer5x0Part0277 layer5x0Part0278)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0280 : QuadLayer := (.leaf certificateQuadLayers5Mask142)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0281 : QuadLayer := (.leaf certificateQuadLayers5Mask143)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0282 : QuadLayer := (.node layer5x0Part0280 layer5x0Part0281)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0283 : QuadLayer := (.node layer5x0Part0279 layer5x0Part0282)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0284 : QuadLayer := (.node layer5x0Part0276 layer5x0Part0283)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0285 : QuadLayer := (.node layer5x0Part0269 layer5x0Part0284)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0286 : QuadLayer := (.leaf certificateQuadLayers5Mask144)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0287 : QuadLayer := (.leaf certificateQuadLayers5Mask145)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0288 : QuadLayer := (.node layer5x0Part0286 layer5x0Part0287)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0289 : QuadLayer := (.leaf certificateQuadLayers5Mask146)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0290 : QuadLayer := (.leaf certificateQuadLayers5Mask147)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0291 : QuadLayer := (.node layer5x0Part0289 layer5x0Part0290)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0292 : QuadLayer := (.node layer5x0Part0288 layer5x0Part0291)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0293 : QuadLayer := (.leaf certificateQuadLayers5Mask148)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0294 : QuadLayer := (.leaf certificateQuadLayers5Mask149)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0295 : QuadLayer := (.node layer5x0Part0293 layer5x0Part0294)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0296 : QuadLayer := (.leaf certificateQuadLayers5Mask150)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0297 : QuadLayer := (.leaf certificateQuadLayers5Mask151)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0298 : QuadLayer := (.node layer5x0Part0296 layer5x0Part0297)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0299 : QuadLayer := (.node layer5x0Part0295 layer5x0Part0298)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0300 : QuadLayer := (.node layer5x0Part0292 layer5x0Part0299)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0301 : QuadLayer := (.leaf certificateQuadLayers5Mask152)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0302 : QuadLayer := (.leaf certificateQuadLayers5Mask153)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0303 : QuadLayer := (.node layer5x0Part0301 layer5x0Part0302)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0304 : QuadLayer := (.leaf certificateQuadLayers5Mask154)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0305 : QuadLayer := (.leaf certificateQuadLayers5Mask155)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0306 : QuadLayer := (.node layer5x0Part0304 layer5x0Part0305)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0307 : QuadLayer := (.node layer5x0Part0303 layer5x0Part0306)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0308 : QuadLayer := (.leaf certificateQuadLayers5Mask156)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0309 : QuadLayer := (.leaf certificateQuadLayers5Mask157)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0310 : QuadLayer := (.node layer5x0Part0308 layer5x0Part0309)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0311 : QuadLayer := (.leaf certificateQuadLayers5Mask158)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0312 : QuadLayer := (.leaf certificateQuadLayers5Mask159)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0313 : QuadLayer := (.node layer5x0Part0311 layer5x0Part0312)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0314 : QuadLayer := (.node layer5x0Part0310 layer5x0Part0313)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0315 : QuadLayer := (.node layer5x0Part0307 layer5x0Part0314)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0316 : QuadLayer := (.node layer5x0Part0300 layer5x0Part0315)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0317 : QuadLayer := (.node layer5x0Part0285 layer5x0Part0316)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0318 : QuadLayer := (.leaf certificateQuadLayers5Mask160)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0319 : QuadLayer := (.leaf certificateQuadLayers5Mask161)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0320 : QuadLayer := (.node layer5x0Part0318 layer5x0Part0319)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0321 : QuadLayer := (.leaf certificateQuadLayers5Mask162)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0322 : QuadLayer := (.leaf certificateQuadLayers5Mask163)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0323 : QuadLayer := (.node layer5x0Part0321 layer5x0Part0322)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0324 : QuadLayer := (.node layer5x0Part0320 layer5x0Part0323)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0325 : QuadLayer := (.leaf certificateQuadLayers5Mask164)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0326 : QuadLayer := (.leaf certificateQuadLayers5Mask165)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0327 : QuadLayer := (.node layer5x0Part0325 layer5x0Part0326)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0328 : QuadLayer := (.leaf certificateQuadLayers5Mask166)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0329 : QuadLayer := (.leaf certificateQuadLayers5Mask167)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0330 : QuadLayer := (.node layer5x0Part0328 layer5x0Part0329)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0331 : QuadLayer := (.node layer5x0Part0327 layer5x0Part0330)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0332 : QuadLayer := (.node layer5x0Part0324 layer5x0Part0331)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0333 : QuadLayer := (.leaf certificateQuadLayers5Mask168)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0334 : QuadLayer := (.leaf certificateQuadLayers5Mask169)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0335 : QuadLayer := (.node layer5x0Part0333 layer5x0Part0334)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0336 : QuadLayer := (.leaf certificateQuadLayers5Mask170)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0337 : QuadLayer := (.leaf certificateQuadLayers5Mask171)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0338 : QuadLayer := (.node layer5x0Part0336 layer5x0Part0337)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0339 : QuadLayer := (.node layer5x0Part0335 layer5x0Part0338)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0340 : QuadLayer := (.leaf certificateQuadLayers5Mask172)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0341 : QuadLayer := (.leaf certificateQuadLayers5Mask173)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0342 : QuadLayer := (.node layer5x0Part0340 layer5x0Part0341)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0343 : QuadLayer := (.leaf certificateQuadLayers5Mask174)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0344 : QuadLayer := (.leaf certificateQuadLayers5Mask175)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0345 : QuadLayer := (.node layer5x0Part0343 layer5x0Part0344)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0346 : QuadLayer := (.node layer5x0Part0342 layer5x0Part0345)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0347 : QuadLayer := (.node layer5x0Part0339 layer5x0Part0346)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0348 : QuadLayer := (.node layer5x0Part0332 layer5x0Part0347)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0349 : QuadLayer := (.leaf certificateQuadLayers5Mask176)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0350 : QuadLayer := (.leaf certificateQuadLayers5Mask177)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0351 : QuadLayer := (.node layer5x0Part0349 layer5x0Part0350)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0352 : QuadLayer := (.leaf certificateQuadLayers5Mask178)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0353 : QuadLayer := (.leaf certificateQuadLayers5Mask179)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0354 : QuadLayer := (.node layer5x0Part0352 layer5x0Part0353)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0355 : QuadLayer := (.node layer5x0Part0351 layer5x0Part0354)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0356 : QuadLayer := (.leaf certificateQuadLayers5Mask180)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0357 : QuadLayer := (.leaf certificateQuadLayers5Mask181)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0358 : QuadLayer := (.node layer5x0Part0356 layer5x0Part0357)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0359 : QuadLayer := (.leaf certificateQuadLayers5Mask182)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0360 : QuadLayer := (.leaf certificateQuadLayers5Mask183)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0361 : QuadLayer := (.node layer5x0Part0359 layer5x0Part0360)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0362 : QuadLayer := (.node layer5x0Part0358 layer5x0Part0361)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0363 : QuadLayer := (.node layer5x0Part0355 layer5x0Part0362)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0364 : QuadLayer := (.leaf certificateQuadLayers5Mask184)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0365 : QuadLayer := (.leaf certificateQuadLayers5Mask185)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0366 : QuadLayer := (.node layer5x0Part0364 layer5x0Part0365)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0367 : QuadLayer := (.leaf certificateQuadLayers5Mask186)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0368 : QuadLayer := (.leaf certificateQuadLayers5Mask187)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0369 : QuadLayer := (.node layer5x0Part0367 layer5x0Part0368)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0370 : QuadLayer := (.node layer5x0Part0366 layer5x0Part0369)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0371 : QuadLayer := (.leaf certificateQuadLayers5Mask188)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0372 : QuadLayer := (.leaf certificateQuadLayers5Mask189)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0373 : QuadLayer := (.node layer5x0Part0371 layer5x0Part0372)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0374 : QuadLayer := (.leaf certificateQuadLayers5Mask190)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0375 : QuadLayer := (.leaf certificateQuadLayers5Mask191)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0376 : QuadLayer := (.node layer5x0Part0374 layer5x0Part0375)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0377 : QuadLayer := (.node layer5x0Part0373 layer5x0Part0376)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0378 : QuadLayer := (.node layer5x0Part0370 layer5x0Part0377)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0379 : QuadLayer := (.node layer5x0Part0363 layer5x0Part0378)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0380 : QuadLayer := (.node layer5x0Part0348 layer5x0Part0379)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0381 : QuadLayer := (.node layer5x0Part0317 layer5x0Part0380)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0382 : QuadLayer := (.leaf certificateQuadLayers5Mask192)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0383 : QuadLayer := (.leaf certificateQuadLayers5Mask193)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0384 : QuadLayer := (.node layer5x0Part0382 layer5x0Part0383)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0385 : QuadLayer := (.leaf certificateQuadLayers5Mask194)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0386 : QuadLayer := (.leaf certificateQuadLayers5Mask195)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0387 : QuadLayer := (.node layer5x0Part0385 layer5x0Part0386)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0388 : QuadLayer := (.node layer5x0Part0384 layer5x0Part0387)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0389 : QuadLayer := (.leaf certificateQuadLayers5Mask196)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0390 : QuadLayer := (.leaf certificateQuadLayers5Mask197)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0391 : QuadLayer := (.node layer5x0Part0389 layer5x0Part0390)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0392 : QuadLayer := (.leaf certificateQuadLayers5Mask198)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0393 : QuadLayer := (.leaf certificateQuadLayers5Mask199)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0394 : QuadLayer := (.node layer5x0Part0392 layer5x0Part0393)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0395 : QuadLayer := (.node layer5x0Part0391 layer5x0Part0394)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0396 : QuadLayer := (.node layer5x0Part0388 layer5x0Part0395)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0397 : QuadLayer := (.leaf certificateQuadLayers5Mask200)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0398 : QuadLayer := (.leaf certificateQuadLayers5Mask201)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0399 : QuadLayer := (.node layer5x0Part0397 layer5x0Part0398)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0400 : QuadLayer := (.leaf certificateQuadLayers5Mask202)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0401 : QuadLayer := (.leaf certificateQuadLayers5Mask203)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0402 : QuadLayer := (.node layer5x0Part0400 layer5x0Part0401)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0403 : QuadLayer := (.node layer5x0Part0399 layer5x0Part0402)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0404 : QuadLayer := (.leaf certificateQuadLayers5Mask204)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0405 : QuadLayer := (.leaf certificateQuadLayers5Mask205)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0406 : QuadLayer := (.node layer5x0Part0404 layer5x0Part0405)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0407 : QuadLayer := (.leaf certificateQuadLayers5Mask206)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0408 : QuadLayer := (.leaf certificateQuadLayers5Mask207)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0409 : QuadLayer := (.node layer5x0Part0407 layer5x0Part0408)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0410 : QuadLayer := (.node layer5x0Part0406 layer5x0Part0409)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0411 : QuadLayer := (.node layer5x0Part0403 layer5x0Part0410)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0412 : QuadLayer := (.node layer5x0Part0396 layer5x0Part0411)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0413 : QuadLayer := (.leaf certificateQuadLayers5Mask208)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0414 : QuadLayer := (.leaf certificateQuadLayers5Mask209)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0415 : QuadLayer := (.node layer5x0Part0413 layer5x0Part0414)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0416 : QuadLayer := (.leaf certificateQuadLayers5Mask210)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0417 : QuadLayer := (.leaf certificateQuadLayers5Mask211)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0418 : QuadLayer := (.node layer5x0Part0416 layer5x0Part0417)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0419 : QuadLayer := (.node layer5x0Part0415 layer5x0Part0418)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0420 : QuadLayer := (.leaf certificateQuadLayers5Mask212)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0421 : QuadLayer := (.leaf certificateQuadLayers5Mask213)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0422 : QuadLayer := (.node layer5x0Part0420 layer5x0Part0421)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0423 : QuadLayer := (.leaf certificateQuadLayers5Mask214)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0424 : QuadLayer := (.leaf certificateQuadLayers5Mask215)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0425 : QuadLayer := (.node layer5x0Part0423 layer5x0Part0424)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0426 : QuadLayer := (.node layer5x0Part0422 layer5x0Part0425)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0427 : QuadLayer := (.node layer5x0Part0419 layer5x0Part0426)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0428 : QuadLayer := (.leaf certificateQuadLayers5Mask216)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0429 : QuadLayer := (.leaf certificateQuadLayers5Mask217)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0430 : QuadLayer := (.node layer5x0Part0428 layer5x0Part0429)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0431 : QuadLayer := (.leaf certificateQuadLayers5Mask218)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0432 : QuadLayer := (.leaf certificateQuadLayers5Mask219)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0433 : QuadLayer := (.node layer5x0Part0431 layer5x0Part0432)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0434 : QuadLayer := (.node layer5x0Part0430 layer5x0Part0433)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0435 : QuadLayer := (.leaf certificateQuadLayers5Mask220)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0436 : QuadLayer := (.leaf certificateQuadLayers5Mask221)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0437 : QuadLayer := (.node layer5x0Part0435 layer5x0Part0436)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0438 : QuadLayer := (.leaf certificateQuadLayers5Mask222)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0439 : QuadLayer := (.leaf certificateQuadLayers5Mask223)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0440 : QuadLayer := (.node layer5x0Part0438 layer5x0Part0439)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0441 : QuadLayer := (.node layer5x0Part0437 layer5x0Part0440)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0442 : QuadLayer := (.node layer5x0Part0434 layer5x0Part0441)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0443 : QuadLayer := (.node layer5x0Part0427 layer5x0Part0442)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0444 : QuadLayer := (.node layer5x0Part0412 layer5x0Part0443)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0445 : QuadLayer := (.leaf certificateQuadLayers5Mask224)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0446 : QuadLayer := (.leaf certificateQuadLayers5Mask225)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0447 : QuadLayer := (.node layer5x0Part0445 layer5x0Part0446)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0448 : QuadLayer := (.leaf certificateQuadLayers5Mask226)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0449 : QuadLayer := (.leaf certificateQuadLayers5Mask227)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0450 : QuadLayer := (.node layer5x0Part0448 layer5x0Part0449)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0451 : QuadLayer := (.node layer5x0Part0447 layer5x0Part0450)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0452 : QuadLayer := (.leaf certificateQuadLayers5Mask228)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0453 : QuadLayer := (.leaf certificateQuadLayers5Mask229)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0454 : QuadLayer := (.node layer5x0Part0452 layer5x0Part0453)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0455 : QuadLayer := (.leaf certificateQuadLayers5Mask230)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0456 : QuadLayer := (.leaf certificateQuadLayers5Mask231)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0457 : QuadLayer := (.node layer5x0Part0455 layer5x0Part0456)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0458 : QuadLayer := (.node layer5x0Part0454 layer5x0Part0457)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0459 : QuadLayer := (.node layer5x0Part0451 layer5x0Part0458)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0460 : QuadLayer := (.leaf certificateQuadLayers5Mask232)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0461 : QuadLayer := (.leaf certificateQuadLayers5Mask233)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0462 : QuadLayer := (.node layer5x0Part0460 layer5x0Part0461)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0463 : QuadLayer := (.leaf certificateQuadLayers5Mask234)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0464 : QuadLayer := (.leaf certificateQuadLayers5Mask235)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0465 : QuadLayer := (.node layer5x0Part0463 layer5x0Part0464)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0466 : QuadLayer := (.node layer5x0Part0462 layer5x0Part0465)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0467 : QuadLayer := (.leaf certificateQuadLayers5Mask236)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0468 : QuadLayer := (.leaf certificateQuadLayers5Mask237)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0469 : QuadLayer := (.node layer5x0Part0467 layer5x0Part0468)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0470 : QuadLayer := (.leaf certificateQuadLayers5Mask238)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0471 : QuadLayer := (.leaf certificateQuadLayers5Mask239)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0472 : QuadLayer := (.node layer5x0Part0470 layer5x0Part0471)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0473 : QuadLayer := (.node layer5x0Part0469 layer5x0Part0472)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0474 : QuadLayer := (.node layer5x0Part0466 layer5x0Part0473)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0475 : QuadLayer := (.node layer5x0Part0459 layer5x0Part0474)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0476 : QuadLayer := (.leaf certificateQuadLayers5Mask240)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0477 : QuadLayer := (.leaf certificateQuadLayers5Mask241)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0478 : QuadLayer := (.node layer5x0Part0476 layer5x0Part0477)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0479 : QuadLayer := (.leaf certificateQuadLayers5Mask242)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0480 : QuadLayer := (.leaf certificateQuadLayers5Mask243)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0481 : QuadLayer := (.node layer5x0Part0479 layer5x0Part0480)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0482 : QuadLayer := (.node layer5x0Part0478 layer5x0Part0481)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0483 : QuadLayer := (.leaf certificateQuadLayers5Mask244)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0484 : QuadLayer := (.leaf certificateQuadLayers5Mask245)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0485 : QuadLayer := (.node layer5x0Part0483 layer5x0Part0484)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0486 : QuadLayer := (.leaf certificateQuadLayers5Mask246)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0487 : QuadLayer := (.leaf certificateQuadLayers5Mask247)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0488 : QuadLayer := (.node layer5x0Part0486 layer5x0Part0487)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0489 : QuadLayer := (.node layer5x0Part0485 layer5x0Part0488)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0490 : QuadLayer := (.node layer5x0Part0482 layer5x0Part0489)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0491 : QuadLayer := (.leaf certificateQuadLayers5Mask248)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0492 : QuadLayer := (.leaf certificateQuadLayers5Mask249)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0493 : QuadLayer := (.node layer5x0Part0491 layer5x0Part0492)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0494 : QuadLayer := (.leaf certificateQuadLayers5Mask250)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0495 : QuadLayer := (.leaf certificateQuadLayers5Mask251)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0496 : QuadLayer := (.node layer5x0Part0494 layer5x0Part0495)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0497 : QuadLayer := (.node layer5x0Part0493 layer5x0Part0496)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0498 : QuadLayer := (.leaf certificateQuadLayers5Mask252)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0499 : QuadLayer := (.leaf certificateQuadLayers5Mask253)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0500 : QuadLayer := (.node layer5x0Part0498 layer5x0Part0499)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0501 : QuadLayer := (.leaf certificateQuadLayers5Mask254)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0502 : QuadLayer := (.leaf certificateQuadLayers5Mask255)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0503 : QuadLayer := (.node layer5x0Part0501 layer5x0Part0502)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0504 : QuadLayer := (.node layer5x0Part0500 layer5x0Part0503)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0505 : QuadLayer := (.node layer5x0Part0497 layer5x0Part0504)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0506 : QuadLayer := (.node layer5x0Part0490 layer5x0Part0505)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0507 : QuadLayer := (.node layer5x0Part0475 layer5x0Part0506)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0508 : QuadLayer := (.node layer5x0Part0444 layer5x0Part0507)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0509 : QuadLayer := (.node layer5x0Part0381 layer5x0Part0508)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0510 : QuadLayer := (.node layer5x0Part0254 layer5x0Part0509)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0511 : QuadLayer := (.leaf certificateQuadLayers5Mask256)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0512 : QuadLayer := (.leaf certificateQuadLayers5Mask257)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0513 : QuadLayer := (.node layer5x0Part0511 layer5x0Part0512)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0514 : QuadLayer := (.leaf certificateQuadLayers5Mask258)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0515 : QuadLayer := (.leaf certificateQuadLayers5Mask259)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0516 : QuadLayer := (.node layer5x0Part0514 layer5x0Part0515)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0517 : QuadLayer := (.node layer5x0Part0513 layer5x0Part0516)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0518 : QuadLayer := (.leaf certificateQuadLayers5Mask260)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0519 : QuadLayer := (.leaf certificateQuadLayers5Mask261)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0520 : QuadLayer := (.node layer5x0Part0518 layer5x0Part0519)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0521 : QuadLayer := (.leaf certificateQuadLayers5Mask262)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0522 : QuadLayer := (.leaf certificateQuadLayers5Mask263)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0523 : QuadLayer := (.node layer5x0Part0521 layer5x0Part0522)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0524 : QuadLayer := (.node layer5x0Part0520 layer5x0Part0523)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0525 : QuadLayer := (.node layer5x0Part0517 layer5x0Part0524)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0526 : QuadLayer := (.leaf certificateQuadLayers5Mask264)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0527 : QuadLayer := (.leaf certificateQuadLayers5Mask265)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0528 : QuadLayer := (.node layer5x0Part0526 layer5x0Part0527)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0529 : QuadLayer := (.leaf certificateQuadLayers5Mask266)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0530 : QuadLayer := (.leaf certificateQuadLayers5Mask267)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0531 : QuadLayer := (.node layer5x0Part0529 layer5x0Part0530)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0532 : QuadLayer := (.node layer5x0Part0528 layer5x0Part0531)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0533 : QuadLayer := (.leaf certificateQuadLayers5Mask268)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0534 : QuadLayer := (.leaf certificateQuadLayers5Mask269)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0535 : QuadLayer := (.node layer5x0Part0533 layer5x0Part0534)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0536 : QuadLayer := (.leaf certificateQuadLayers5Mask270)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0537 : QuadLayer := (.leaf certificateQuadLayers5Mask271)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0538 : QuadLayer := (.node layer5x0Part0536 layer5x0Part0537)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0539 : QuadLayer := (.node layer5x0Part0535 layer5x0Part0538)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0540 : QuadLayer := (.node layer5x0Part0532 layer5x0Part0539)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0541 : QuadLayer := (.node layer5x0Part0525 layer5x0Part0540)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0542 : QuadLayer := (.leaf certificateQuadLayers5Mask272)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0543 : QuadLayer := (.leaf certificateQuadLayers5Mask273)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0544 : QuadLayer := (.node layer5x0Part0542 layer5x0Part0543)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0545 : QuadLayer := (.leaf certificateQuadLayers5Mask274)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0546 : QuadLayer := (.leaf certificateQuadLayers5Mask275)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0547 : QuadLayer := (.node layer5x0Part0545 layer5x0Part0546)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0548 : QuadLayer := (.node layer5x0Part0544 layer5x0Part0547)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0549 : QuadLayer := (.leaf certificateQuadLayers5Mask276)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0550 : QuadLayer := (.leaf certificateQuadLayers5Mask277)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0551 : QuadLayer := (.node layer5x0Part0549 layer5x0Part0550)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0552 : QuadLayer := (.leaf certificateQuadLayers5Mask278)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0553 : QuadLayer := (.leaf certificateQuadLayers5Mask279)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0554 : QuadLayer := (.node layer5x0Part0552 layer5x0Part0553)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0555 : QuadLayer := (.node layer5x0Part0551 layer5x0Part0554)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0556 : QuadLayer := (.node layer5x0Part0548 layer5x0Part0555)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0557 : QuadLayer := (.leaf certificateQuadLayers5Mask280)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0558 : QuadLayer := (.leaf certificateQuadLayers5Mask281)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0559 : QuadLayer := (.node layer5x0Part0557 layer5x0Part0558)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0560 : QuadLayer := (.leaf certificateQuadLayers5Mask282)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0561 : QuadLayer := (.leaf certificateQuadLayers5Mask283)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0562 : QuadLayer := (.node layer5x0Part0560 layer5x0Part0561)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0563 : QuadLayer := (.node layer5x0Part0559 layer5x0Part0562)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0564 : QuadLayer := (.leaf certificateQuadLayers5Mask284)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0565 : QuadLayer := (.leaf certificateQuadLayers5Mask285)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0566 : QuadLayer := (.node layer5x0Part0564 layer5x0Part0565)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0567 : QuadLayer := (.leaf certificateQuadLayers5Mask286)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0568 : QuadLayer := (.leaf certificateQuadLayers5Mask287)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0569 : QuadLayer := (.node layer5x0Part0567 layer5x0Part0568)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0570 : QuadLayer := (.node layer5x0Part0566 layer5x0Part0569)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0571 : QuadLayer := (.node layer5x0Part0563 layer5x0Part0570)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0572 : QuadLayer := (.node layer5x0Part0556 layer5x0Part0571)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0573 : QuadLayer := (.node layer5x0Part0541 layer5x0Part0572)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0575 : QuadLayer := (.node layer5x0Part0573 layer5x0Part0574)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0577 : QuadLayer := (.node layer5x0Part0575 layer5x0Part0576)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0579 : QuadLayer := (.node layer5x0Part0577 layer5x0Part0578)
/-- Generated certificate helper. -/
noncomputable def layer5x0Part0580 : QuadLayer := (.node layer5x0Part0510 layer5x0Part0579)

/-- Generated certificate root. -/
noncomputable def L0 : QuadLayer := layer5x0Part0580

end Sun273568.Quad.Prune5
