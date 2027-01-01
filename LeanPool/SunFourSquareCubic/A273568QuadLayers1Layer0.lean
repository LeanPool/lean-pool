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

/-- Four-prime pruning layer `L0` for the quad layers1layer0 case. -/
noncomputable def layer1_0_part_0000 : QuadLayer := (.leaf certificateQuadLayers1Mask0)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0001 : QuadLayer := (.leaf certificateQuadLayers1Mask1)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0002 : QuadLayer := (.node layer1_0_part_0000 layer1_0_part_0001)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0003 : QuadLayer := (.leaf certificateQuadLayers1Mask2)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0004 : QuadLayer := (.leaf certificateQuadLayers1Mask3)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0005 : QuadLayer := (.node layer1_0_part_0003 layer1_0_part_0004)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0006 : QuadLayer := (.node layer1_0_part_0002 layer1_0_part_0005)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0007 : QuadLayer := (.leaf certificateQuadLayers1Mask4)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0008 : QuadLayer := (.leaf certificateQuadLayers1Mask5)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0009 : QuadLayer := (.node layer1_0_part_0007 layer1_0_part_0008)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0010 : QuadLayer := (.leaf certificateQuadLayers1Mask6)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0011 : QuadLayer := (.leaf certificateQuadLayers1Mask7)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0012 : QuadLayer := (.node layer1_0_part_0010 layer1_0_part_0011)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0013 : QuadLayer := (.node layer1_0_part_0009 layer1_0_part_0012)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0014 : QuadLayer := (.node layer1_0_part_0006 layer1_0_part_0013)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0015 : QuadLayer := (.leaf certificateQuadLayers1Mask8)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0016 : QuadLayer := (.leaf certificateQuadLayers1Mask9)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0017 : QuadLayer := (.node layer1_0_part_0015 layer1_0_part_0016)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0018 : QuadLayer := (.leaf certificateQuadLayers1Mask10)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0019 : QuadLayer := (.leaf certificateQuadLayers1Mask11)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0020 : QuadLayer := (.node layer1_0_part_0018 layer1_0_part_0019)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0021 : QuadLayer := (.node layer1_0_part_0017 layer1_0_part_0020)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0022 : QuadLayer := (.leaf certificateQuadLayers1Mask12)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0023 : QuadLayer := (.leaf certificateQuadLayers1Mask13)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0024 : QuadLayer := (.node layer1_0_part_0022 layer1_0_part_0023)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0025 : QuadLayer := (.leaf certificateQuadLayers1Mask14)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0026 : QuadLayer := (.leaf certificateQuadLayers1Mask15)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0027 : QuadLayer := (.node layer1_0_part_0025 layer1_0_part_0026)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0028 : QuadLayer := (.node layer1_0_part_0024 layer1_0_part_0027)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0029 : QuadLayer := (.node layer1_0_part_0021 layer1_0_part_0028)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0030 : QuadLayer := (.node layer1_0_part_0014 layer1_0_part_0029)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0031 : QuadLayer := (.leaf certificateQuadLayers1Mask16)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0032 : QuadLayer := (.leaf certificateQuadLayers1Mask17)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0033 : QuadLayer := (.node layer1_0_part_0031 layer1_0_part_0032)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0034 : QuadLayer := (.leaf certificateQuadLayers1Mask18)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0035 : QuadLayer := (.leaf certificateQuadLayers1Mask19)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0036 : QuadLayer := (.node layer1_0_part_0034 layer1_0_part_0035)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0037 : QuadLayer := (.node layer1_0_part_0033 layer1_0_part_0036)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0038 : QuadLayer := (.leaf certificateQuadLayers1Mask20)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0039 : QuadLayer := (.leaf certificateQuadLayers1Mask21)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0040 : QuadLayer := (.node layer1_0_part_0038 layer1_0_part_0039)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0041 : QuadLayer := (.leaf certificateQuadLayers1Mask22)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0042 : QuadLayer := (.leaf certificateQuadLayers1Mask23)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0043 : QuadLayer := (.node layer1_0_part_0041 layer1_0_part_0042)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0044 : QuadLayer := (.node layer1_0_part_0040 layer1_0_part_0043)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0045 : QuadLayer := (.node layer1_0_part_0037 layer1_0_part_0044)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0046 : QuadLayer := (.leaf certificateQuadLayers1Mask24)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0047 : QuadLayer := (.leaf certificateQuadLayers1Mask25)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0048 : QuadLayer := (.node layer1_0_part_0046 layer1_0_part_0047)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0049 : QuadLayer := (.leaf certificateQuadLayers1Mask26)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0050 : QuadLayer := (.leaf certificateQuadLayers1Mask27)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0051 : QuadLayer := (.node layer1_0_part_0049 layer1_0_part_0050)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0052 : QuadLayer := (.node layer1_0_part_0048 layer1_0_part_0051)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0053 : QuadLayer := (.leaf certificateQuadLayers1Mask28)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0054 : QuadLayer := (.leaf certificateQuadLayers1Mask29)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0055 : QuadLayer := (.node layer1_0_part_0053 layer1_0_part_0054)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0056 : QuadLayer := (.leaf certificateQuadLayers1Mask30)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0057 : QuadLayer := (.leaf certificateQuadLayers1Mask31)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0058 : QuadLayer := (.node layer1_0_part_0056 layer1_0_part_0057)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0059 : QuadLayer := (.node layer1_0_part_0055 layer1_0_part_0058)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0060 : QuadLayer := (.node layer1_0_part_0052 layer1_0_part_0059)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0061 : QuadLayer := (.node layer1_0_part_0045 layer1_0_part_0060)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0062 : QuadLayer := (.node layer1_0_part_0030 layer1_0_part_0061)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0063 : QuadLayer := (.leaf certificateQuadLayers1Mask32)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0064 : QuadLayer := (.leaf certificateQuadLayers1Mask33)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0065 : QuadLayer := (.node layer1_0_part_0063 layer1_0_part_0064)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0066 : QuadLayer := (.leaf certificateQuadLayers1Mask34)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0067 : QuadLayer := (.leaf certificateQuadLayers1Mask35)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0068 : QuadLayer := (.node layer1_0_part_0066 layer1_0_part_0067)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0069 : QuadLayer := (.node layer1_0_part_0065 layer1_0_part_0068)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0070 : QuadLayer := (.leaf certificateQuadLayers1Mask36)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0071 : QuadLayer := (.leaf certificateQuadLayers1Mask37)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0072 : QuadLayer := (.node layer1_0_part_0070 layer1_0_part_0071)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0073 : QuadLayer := (.leaf certificateQuadLayers1Mask38)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0074 : QuadLayer := (.leaf certificateQuadLayers1Mask39)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0075 : QuadLayer := (.node layer1_0_part_0073 layer1_0_part_0074)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0076 : QuadLayer := (.node layer1_0_part_0072 layer1_0_part_0075)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0077 : QuadLayer := (.node layer1_0_part_0069 layer1_0_part_0076)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0078 : QuadLayer := (.leaf certificateQuadLayers1Mask40)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0079 : QuadLayer := (.leaf certificateQuadLayers1Mask41)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0080 : QuadLayer := (.node layer1_0_part_0078 layer1_0_part_0079)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0081 : QuadLayer := (.leaf certificateQuadLayers1Mask42)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0082 : QuadLayer := (.leaf certificateQuadLayers1Mask43)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0083 : QuadLayer := (.node layer1_0_part_0081 layer1_0_part_0082)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0084 : QuadLayer := (.node layer1_0_part_0080 layer1_0_part_0083)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0085 : QuadLayer := (.leaf certificateQuadLayers1Mask44)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0086 : QuadLayer := (.leaf certificateQuadLayers1Mask45)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0087 : QuadLayer := (.node layer1_0_part_0085 layer1_0_part_0086)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0088 : QuadLayer := (.leaf certificateQuadLayers1Mask46)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0089 : QuadLayer := (.leaf certificateQuadLayers1Mask47)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0090 : QuadLayer := (.node layer1_0_part_0088 layer1_0_part_0089)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0091 : QuadLayer := (.node layer1_0_part_0087 layer1_0_part_0090)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0092 : QuadLayer := (.node layer1_0_part_0084 layer1_0_part_0091)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0093 : QuadLayer := (.node layer1_0_part_0077 layer1_0_part_0092)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0094 : QuadLayer := (.leaf certificateQuadLayers1Mask48)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0095 : QuadLayer := (.leaf certificateQuadLayers1Mask49)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0096 : QuadLayer := (.node layer1_0_part_0094 layer1_0_part_0095)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0097 : QuadLayer := (.leaf certificateQuadLayers1Mask50)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0098 : QuadLayer := (.leaf certificateQuadLayers1Mask51)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0099 : QuadLayer := (.node layer1_0_part_0097 layer1_0_part_0098)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0100 : QuadLayer := (.node layer1_0_part_0096 layer1_0_part_0099)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0101 : QuadLayer := (.leaf certificateQuadLayers1Mask52)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0102 : QuadLayer := (.leaf certificateQuadLayers1Mask53)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0103 : QuadLayer := (.node layer1_0_part_0101 layer1_0_part_0102)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0104 : QuadLayer := (.leaf certificateQuadLayers1Mask54)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0105 : QuadLayer := (.leaf certificateQuadLayers1Mask55)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0106 : QuadLayer := (.node layer1_0_part_0104 layer1_0_part_0105)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0107 : QuadLayer := (.node layer1_0_part_0103 layer1_0_part_0106)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0108 : QuadLayer := (.node layer1_0_part_0100 layer1_0_part_0107)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0109 : QuadLayer := (.leaf certificateQuadLayers1Mask56)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0110 : QuadLayer := (.leaf certificateQuadLayers1Mask57)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0111 : QuadLayer := (.node layer1_0_part_0109 layer1_0_part_0110)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0112 : QuadLayer := (.leaf certificateQuadLayers1Mask58)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0113 : QuadLayer := (.leaf certificateQuadLayers1Mask59)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0114 : QuadLayer := (.node layer1_0_part_0112 layer1_0_part_0113)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0115 : QuadLayer := (.node layer1_0_part_0111 layer1_0_part_0114)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0116 : QuadLayer := (.leaf certificateQuadLayers1Mask60)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0117 : QuadLayer := (.leaf certificateQuadLayers1Mask61)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0118 : QuadLayer := (.node layer1_0_part_0116 layer1_0_part_0117)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0119 : QuadLayer := (.leaf certificateQuadLayers1Mask62)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0120 : QuadLayer := (.leaf certificateQuadLayers1Mask63)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0121 : QuadLayer := (.node layer1_0_part_0119 layer1_0_part_0120)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0122 : QuadLayer := (.node layer1_0_part_0118 layer1_0_part_0121)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0123 : QuadLayer := (.node layer1_0_part_0115 layer1_0_part_0122)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0124 : QuadLayer := (.node layer1_0_part_0108 layer1_0_part_0123)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0125 : QuadLayer := (.node layer1_0_part_0093 layer1_0_part_0124)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0126 : QuadLayer := (.node layer1_0_part_0062 layer1_0_part_0125)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0127 : QuadLayer := (.leaf certificateQuadLayers1Mask64)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0128 : QuadLayer := (.leaf certificateQuadLayers1Mask65)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0129 : QuadLayer := (.node layer1_0_part_0127 layer1_0_part_0128)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0130 : QuadLayer := (.leaf certificateQuadLayers1Mask66)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0131 : QuadLayer := (.leaf certificateQuadLayers1Mask67)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0132 : QuadLayer := (.node layer1_0_part_0130 layer1_0_part_0131)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0133 : QuadLayer := (.node layer1_0_part_0129 layer1_0_part_0132)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0134 : QuadLayer := (.leaf certificateQuadLayers1Mask68)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0135 : QuadLayer := (.leaf certificateQuadLayers1Mask69)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0136 : QuadLayer := (.node layer1_0_part_0134 layer1_0_part_0135)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0137 : QuadLayer := (.leaf certificateQuadLayers1Mask70)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0138 : QuadLayer := (.leaf certificateQuadLayers1Mask71)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0139 : QuadLayer := (.node layer1_0_part_0137 layer1_0_part_0138)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0140 : QuadLayer := (.node layer1_0_part_0136 layer1_0_part_0139)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0141 : QuadLayer := (.node layer1_0_part_0133 layer1_0_part_0140)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0142 : QuadLayer := (.leaf certificateQuadLayers1Mask72)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0143 : QuadLayer := (.leaf certificateQuadLayers1Mask73)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0144 : QuadLayer := (.node layer1_0_part_0142 layer1_0_part_0143)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0145 : QuadLayer := (.leaf certificateQuadLayers1Mask74)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0146 : QuadLayer := (.leaf certificateQuadLayers1Mask75)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0147 : QuadLayer := (.node layer1_0_part_0145 layer1_0_part_0146)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0148 : QuadLayer := (.node layer1_0_part_0144 layer1_0_part_0147)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0149 : QuadLayer := (.leaf certificateQuadLayers1Mask76)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0150 : QuadLayer := (.leaf certificateQuadLayers1Mask77)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0151 : QuadLayer := (.node layer1_0_part_0149 layer1_0_part_0150)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0152 : QuadLayer := (.leaf certificateQuadLayers1Mask78)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0153 : QuadLayer := (.leaf certificateQuadLayers1Mask79)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0154 : QuadLayer := (.node layer1_0_part_0152 layer1_0_part_0153)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0155 : QuadLayer := (.node layer1_0_part_0151 layer1_0_part_0154)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0156 : QuadLayer := (.node layer1_0_part_0148 layer1_0_part_0155)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0157 : QuadLayer := (.node layer1_0_part_0141 layer1_0_part_0156)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0158 : QuadLayer := (.leaf certificateQuadLayers1Mask80)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0159 : QuadLayer := (.leaf certificateQuadLayers1Mask81)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0160 : QuadLayer := (.node layer1_0_part_0158 layer1_0_part_0159)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0161 : QuadLayer := (.leaf certificateQuadLayers1Mask82)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0162 : QuadLayer := (.leaf certificateQuadLayers1Mask83)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0163 : QuadLayer := (.node layer1_0_part_0161 layer1_0_part_0162)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0164 : QuadLayer := (.node layer1_0_part_0160 layer1_0_part_0163)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0165 : QuadLayer := (.leaf certificateQuadLayers1Mask84)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0166 : QuadLayer := (.leaf certificateQuadLayers1Mask85)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0167 : QuadLayer := (.node layer1_0_part_0165 layer1_0_part_0166)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0168 : QuadLayer := (.leaf certificateQuadLayers1Mask86)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0169 : QuadLayer := (.leaf certificateQuadLayers1Mask87)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0170 : QuadLayer := (.node layer1_0_part_0168 layer1_0_part_0169)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0171 : QuadLayer := (.node layer1_0_part_0167 layer1_0_part_0170)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0172 : QuadLayer := (.node layer1_0_part_0164 layer1_0_part_0171)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0173 : QuadLayer := (.leaf certificateQuadLayers1Mask88)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0174 : QuadLayer := (.leaf certificateQuadLayers1Mask89)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0175 : QuadLayer := (.node layer1_0_part_0173 layer1_0_part_0174)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0176 : QuadLayer := (.leaf certificateQuadLayers1Mask90)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0177 : QuadLayer := (.leaf certificateQuadLayers1Mask91)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0178 : QuadLayer := (.node layer1_0_part_0176 layer1_0_part_0177)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0179 : QuadLayer := (.node layer1_0_part_0175 layer1_0_part_0178)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0180 : QuadLayer := (.leaf certificateQuadLayers1Mask92)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0181 : QuadLayer := (.leaf certificateQuadLayers1Mask93)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0182 : QuadLayer := (.node layer1_0_part_0180 layer1_0_part_0181)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0183 : QuadLayer := (.leaf certificateQuadLayers1Mask94)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0184 : QuadLayer := (.leaf certificateQuadLayers1Mask95)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0185 : QuadLayer := (.node layer1_0_part_0183 layer1_0_part_0184)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0186 : QuadLayer := (.node layer1_0_part_0182 layer1_0_part_0185)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0187 : QuadLayer := (.node layer1_0_part_0179 layer1_0_part_0186)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0188 : QuadLayer := (.node layer1_0_part_0172 layer1_0_part_0187)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0189 : QuadLayer := (.node layer1_0_part_0157 layer1_0_part_0188)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0190 : QuadLayer := (.leaf certificateQuadLayers1Mask96)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0191 : QuadLayer := (.leaf certificateQuadLayers1Mask97)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0192 : QuadLayer := (.node layer1_0_part_0190 layer1_0_part_0191)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0193 : QuadLayer := (.leaf certificateQuadLayers1Mask98)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0194 : QuadLayer := (.leaf certificateQuadLayers1Mask99)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0195 : QuadLayer := (.node layer1_0_part_0193 layer1_0_part_0194)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0196 : QuadLayer := (.node layer1_0_part_0192 layer1_0_part_0195)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0197 : QuadLayer := (.leaf certificateQuadLayers1Mask100)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0198 : QuadLayer := (.leaf certificateQuadLayers1Mask101)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0199 : QuadLayer := (.node layer1_0_part_0197 layer1_0_part_0198)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0200 : QuadLayer := (.leaf certificateQuadLayers1Mask102)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0201 : QuadLayer := (.leaf certificateQuadLayers1Mask103)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0202 : QuadLayer := (.node layer1_0_part_0200 layer1_0_part_0201)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0203 : QuadLayer := (.node layer1_0_part_0199 layer1_0_part_0202)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0204 : QuadLayer := (.node layer1_0_part_0196 layer1_0_part_0203)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0205 : QuadLayer := (.leaf certificateQuadLayers1Mask104)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0206 : QuadLayer := (.leaf certificateQuadLayers1Mask105)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0207 : QuadLayer := (.node layer1_0_part_0205 layer1_0_part_0206)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0208 : QuadLayer := (.leaf certificateQuadLayers1Mask106)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0209 : QuadLayer := (.leaf certificateQuadLayers1Mask107)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0210 : QuadLayer := (.node layer1_0_part_0208 layer1_0_part_0209)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0211 : QuadLayer := (.node layer1_0_part_0207 layer1_0_part_0210)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0212 : QuadLayer := (.leaf certificateQuadLayers1Mask108)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0213 : QuadLayer := (.leaf certificateQuadLayers1Mask109)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0214 : QuadLayer := (.node layer1_0_part_0212 layer1_0_part_0213)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0215 : QuadLayer := (.leaf certificateQuadLayers1Mask110)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0216 : QuadLayer := (.leaf certificateQuadLayers1Mask111)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0217 : QuadLayer := (.node layer1_0_part_0215 layer1_0_part_0216)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0218 : QuadLayer := (.node layer1_0_part_0214 layer1_0_part_0217)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0219 : QuadLayer := (.node layer1_0_part_0211 layer1_0_part_0218)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0220 : QuadLayer := (.node layer1_0_part_0204 layer1_0_part_0219)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0221 : QuadLayer := (.leaf certificateQuadLayers1Mask112)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0222 : QuadLayer := (.leaf certificateQuadLayers1Mask113)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0223 : QuadLayer := (.node layer1_0_part_0221 layer1_0_part_0222)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0224 : QuadLayer := (.leaf certificateQuadLayers1Mask114)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0225 : QuadLayer := (.leaf certificateQuadLayers1Mask115)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0226 : QuadLayer := (.node layer1_0_part_0224 layer1_0_part_0225)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0227 : QuadLayer := (.node layer1_0_part_0223 layer1_0_part_0226)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0228 : QuadLayer := (.leaf certificateQuadLayers1Mask116)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0229 : QuadLayer := (.leaf certificateQuadLayers1Mask117)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0230 : QuadLayer := (.node layer1_0_part_0228 layer1_0_part_0229)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0231 : QuadLayer := (.leaf certificateQuadLayers1Mask118)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0232 : QuadLayer := (.leaf certificateQuadLayers1Mask119)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0233 : QuadLayer := (.node layer1_0_part_0231 layer1_0_part_0232)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0234 : QuadLayer := (.node layer1_0_part_0230 layer1_0_part_0233)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0235 : QuadLayer := (.node layer1_0_part_0227 layer1_0_part_0234)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0236 : QuadLayer := (.leaf certificateQuadLayers1Mask120)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0237 : QuadLayer := (.leaf certificateQuadLayers1Mask121)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0238 : QuadLayer := (.node layer1_0_part_0236 layer1_0_part_0237)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0239 : QuadLayer := (.leaf certificateQuadLayers1Mask122)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0240 : QuadLayer := (.leaf certificateQuadLayers1Mask123)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0241 : QuadLayer := (.node layer1_0_part_0239 layer1_0_part_0240)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0242 : QuadLayer := (.node layer1_0_part_0238 layer1_0_part_0241)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0243 : QuadLayer := (.leaf certificateQuadLayers1Mask124)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0244 : QuadLayer := (.leaf certificateQuadLayers1Mask125)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0245 : QuadLayer := (.node layer1_0_part_0243 layer1_0_part_0244)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0246 : QuadLayer := (.leaf certificateQuadLayers1Mask126)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0247 : QuadLayer := (.leaf certificateQuadLayers1Mask127)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0248 : QuadLayer := (.node layer1_0_part_0246 layer1_0_part_0247)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0249 : QuadLayer := (.node layer1_0_part_0245 layer1_0_part_0248)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0250 : QuadLayer := (.node layer1_0_part_0242 layer1_0_part_0249)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0251 : QuadLayer := (.node layer1_0_part_0235 layer1_0_part_0250)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0252 : QuadLayer := (.node layer1_0_part_0220 layer1_0_part_0251)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0253 : QuadLayer := (.node layer1_0_part_0189 layer1_0_part_0252)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0254 : QuadLayer := (.node layer1_0_part_0126 layer1_0_part_0253)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0255 : QuadLayer := (.leaf certificateQuadLayers1Mask128)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0256 : QuadLayer := (.leaf certificateQuadLayers1Mask129)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0257 : QuadLayer := (.node layer1_0_part_0255 layer1_0_part_0256)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0258 : QuadLayer := (.leaf certificateQuadLayers1Mask130)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0259 : QuadLayer := (.leaf certificateQuadLayers1Mask131)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0260 : QuadLayer := (.node layer1_0_part_0258 layer1_0_part_0259)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0261 : QuadLayer := (.node layer1_0_part_0257 layer1_0_part_0260)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0262 : QuadLayer := (.leaf certificateQuadLayers1Mask132)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0263 : QuadLayer := (.leaf certificateQuadLayers1Mask133)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0264 : QuadLayer := (.node layer1_0_part_0262 layer1_0_part_0263)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0265 : QuadLayer := (.leaf certificateQuadLayers1Mask134)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0266 : QuadLayer := (.leaf certificateQuadLayers1Mask135)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0267 : QuadLayer := (.node layer1_0_part_0265 layer1_0_part_0266)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0268 : QuadLayer := (.node layer1_0_part_0264 layer1_0_part_0267)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0269 : QuadLayer := (.node layer1_0_part_0261 layer1_0_part_0268)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0270 : QuadLayer := (.leaf certificateQuadLayers1Mask136)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0271 : QuadLayer := (.leaf certificateQuadLayers1Mask137)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0272 : QuadLayer := (.node layer1_0_part_0270 layer1_0_part_0271)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0273 : QuadLayer := (.leaf certificateQuadLayers1Mask138)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0274 : QuadLayer := (.leaf certificateQuadLayers1Mask139)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0275 : QuadLayer := (.node layer1_0_part_0273 layer1_0_part_0274)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0276 : QuadLayer := (.node layer1_0_part_0272 layer1_0_part_0275)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0277 : QuadLayer := (.leaf certificateQuadLayers1Mask140)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0278 : QuadLayer := (.leaf certificateQuadLayers1Mask141)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0279 : QuadLayer := (.node layer1_0_part_0277 layer1_0_part_0278)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0280 : QuadLayer := (.leaf certificateQuadLayers1Mask142)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0281 : QuadLayer := (.leaf certificateQuadLayers1Mask143)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0282 : QuadLayer := (.node layer1_0_part_0280 layer1_0_part_0281)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0283 : QuadLayer := (.node layer1_0_part_0279 layer1_0_part_0282)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0284 : QuadLayer := (.node layer1_0_part_0276 layer1_0_part_0283)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0285 : QuadLayer := (.node layer1_0_part_0269 layer1_0_part_0284)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0286 : QuadLayer := (.leaf certificateQuadLayers1Mask144)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0287 : QuadLayer := (.leaf certificateQuadLayers1Mask145)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0288 : QuadLayer := (.node layer1_0_part_0286 layer1_0_part_0287)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0289 : QuadLayer := (.leaf certificateQuadLayers1Mask146)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0290 : QuadLayer := (.leaf certificateQuadLayers1Mask147)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0291 : QuadLayer := (.node layer1_0_part_0289 layer1_0_part_0290)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0292 : QuadLayer := (.node layer1_0_part_0288 layer1_0_part_0291)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0293 : QuadLayer := (.leaf certificateQuadLayers1Mask148)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0294 : QuadLayer := (.leaf certificateQuadLayers1Mask149)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0295 : QuadLayer := (.node layer1_0_part_0293 layer1_0_part_0294)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0296 : QuadLayer := (.leaf certificateQuadLayers1Mask150)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0297 : QuadLayer := (.leaf certificateQuadLayers1Mask151)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0298 : QuadLayer := (.node layer1_0_part_0296 layer1_0_part_0297)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0299 : QuadLayer := (.node layer1_0_part_0295 layer1_0_part_0298)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0300 : QuadLayer := (.node layer1_0_part_0292 layer1_0_part_0299)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0301 : QuadLayer := (.leaf certificateQuadLayers1Mask152)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0302 : QuadLayer := (.leaf certificateQuadLayers1Mask153)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0303 : QuadLayer := (.node layer1_0_part_0301 layer1_0_part_0302)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0304 : QuadLayer := (.leaf certificateQuadLayers1Mask154)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0305 : QuadLayer := (.leaf certificateQuadLayers1Mask155)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0306 : QuadLayer := (.node layer1_0_part_0304 layer1_0_part_0305)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0307 : QuadLayer := (.node layer1_0_part_0303 layer1_0_part_0306)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0308 : QuadLayer := (.leaf certificateQuadLayers1Mask156)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0309 : QuadLayer := (.leaf certificateQuadLayers1Mask157)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0310 : QuadLayer := (.node layer1_0_part_0308 layer1_0_part_0309)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0311 : QuadLayer := (.leaf certificateQuadLayers1Mask158)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0312 : QuadLayer := (.leaf certificateQuadLayers1Mask159)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0313 : QuadLayer := (.node layer1_0_part_0311 layer1_0_part_0312)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0314 : QuadLayer := (.node layer1_0_part_0310 layer1_0_part_0313)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0315 : QuadLayer := (.node layer1_0_part_0307 layer1_0_part_0314)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0316 : QuadLayer := (.node layer1_0_part_0300 layer1_0_part_0315)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0317 : QuadLayer := (.node layer1_0_part_0285 layer1_0_part_0316)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0318 : QuadLayer := (.leaf certificateQuadLayers1Mask160)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0319 : QuadLayer := (.leaf certificateQuadLayers1Mask161)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0320 : QuadLayer := (.node layer1_0_part_0318 layer1_0_part_0319)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0321 : QuadLayer := (.leaf certificateQuadLayers1Mask162)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0322 : QuadLayer := (.leaf certificateQuadLayers1Mask163)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0323 : QuadLayer := (.node layer1_0_part_0321 layer1_0_part_0322)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0324 : QuadLayer := (.node layer1_0_part_0320 layer1_0_part_0323)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0325 : QuadLayer := (.leaf certificateQuadLayers1Mask164)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0326 : QuadLayer := (.leaf certificateQuadLayers1Mask165)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0327 : QuadLayer := (.node layer1_0_part_0325 layer1_0_part_0326)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0328 : QuadLayer := (.leaf certificateQuadLayers1Mask166)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0329 : QuadLayer := (.leaf certificateQuadLayers1Mask167)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0330 : QuadLayer := (.node layer1_0_part_0328 layer1_0_part_0329)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0331 : QuadLayer := (.node layer1_0_part_0327 layer1_0_part_0330)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0332 : QuadLayer := (.node layer1_0_part_0324 layer1_0_part_0331)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0333 : QuadLayer := (.leaf certificateQuadLayers1Mask168)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0334 : QuadLayer := (.leaf certificateQuadLayers1Mask169)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0335 : QuadLayer := (.node layer1_0_part_0333 layer1_0_part_0334)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0336 : QuadLayer := (.leaf certificateQuadLayers1Mask170)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0337 : QuadLayer := (.leaf certificateQuadLayers1Mask171)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0338 : QuadLayer := (.node layer1_0_part_0336 layer1_0_part_0337)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0339 : QuadLayer := (.node layer1_0_part_0335 layer1_0_part_0338)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0340 : QuadLayer := (.leaf certificateQuadLayers1Mask172)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0341 : QuadLayer := (.leaf certificateQuadLayers1Mask173)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0342 : QuadLayer := (.node layer1_0_part_0340 layer1_0_part_0341)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0343 : QuadLayer := (.leaf certificateQuadLayers1Mask174)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0344 : QuadLayer := (.leaf certificateQuadLayers1Mask175)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0345 : QuadLayer := (.node layer1_0_part_0343 layer1_0_part_0344)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0346 : QuadLayer := (.node layer1_0_part_0342 layer1_0_part_0345)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0347 : QuadLayer := (.node layer1_0_part_0339 layer1_0_part_0346)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0348 : QuadLayer := (.node layer1_0_part_0332 layer1_0_part_0347)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0349 : QuadLayer := (.leaf certificateQuadLayers1Mask176)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0350 : QuadLayer := (.leaf certificateQuadLayers1Mask177)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0351 : QuadLayer := (.node layer1_0_part_0349 layer1_0_part_0350)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0352 : QuadLayer := (.leaf certificateQuadLayers1Mask178)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0353 : QuadLayer := (.leaf certificateQuadLayers1Mask179)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0354 : QuadLayer := (.node layer1_0_part_0352 layer1_0_part_0353)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0355 : QuadLayer := (.node layer1_0_part_0351 layer1_0_part_0354)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0356 : QuadLayer := (.leaf certificateQuadLayers1Mask180)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0357 : QuadLayer := (.leaf certificateQuadLayers1Mask181)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0358 : QuadLayer := (.node layer1_0_part_0356 layer1_0_part_0357)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0359 : QuadLayer := (.leaf certificateQuadLayers1Mask182)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0360 : QuadLayer := (.leaf certificateQuadLayers1Mask183)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0361 : QuadLayer := (.node layer1_0_part_0359 layer1_0_part_0360)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0362 : QuadLayer := (.node layer1_0_part_0358 layer1_0_part_0361)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0363 : QuadLayer := (.node layer1_0_part_0355 layer1_0_part_0362)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0364 : QuadLayer := (.leaf certificateQuadLayers1Mask184)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0365 : QuadLayer := (.leaf certificateQuadLayers1Mask185)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0366 : QuadLayer := (.node layer1_0_part_0364 layer1_0_part_0365)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0367 : QuadLayer := (.leaf certificateQuadLayers1Mask186)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0368 : QuadLayer := (.leaf certificateQuadLayers1Mask187)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0369 : QuadLayer := (.node layer1_0_part_0367 layer1_0_part_0368)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0370 : QuadLayer := (.node layer1_0_part_0366 layer1_0_part_0369)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0371 : QuadLayer := (.leaf certificateQuadLayers1Mask188)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0372 : QuadLayer := (.leaf certificateQuadLayers1Mask189)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0373 : QuadLayer := (.node layer1_0_part_0371 layer1_0_part_0372)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0374 : QuadLayer := (.leaf certificateQuadLayers1Mask190)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0375 : QuadLayer := (.leaf certificateQuadLayers1Mask191)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0376 : QuadLayer := (.node layer1_0_part_0374 layer1_0_part_0375)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0377 : QuadLayer := (.node layer1_0_part_0373 layer1_0_part_0376)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0378 : QuadLayer := (.node layer1_0_part_0370 layer1_0_part_0377)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0379 : QuadLayer := (.node layer1_0_part_0363 layer1_0_part_0378)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0380 : QuadLayer := (.node layer1_0_part_0348 layer1_0_part_0379)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0381 : QuadLayer := (.node layer1_0_part_0317 layer1_0_part_0380)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0382 : QuadLayer := (.leaf certificateQuadLayers1Mask192)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0383 : QuadLayer := (.leaf certificateQuadLayers1Mask193)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0384 : QuadLayer := (.node layer1_0_part_0382 layer1_0_part_0383)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0385 : QuadLayer := (.leaf certificateQuadLayers1Mask194)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0386 : QuadLayer := (.leaf certificateQuadLayers1Mask195)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0387 : QuadLayer := (.node layer1_0_part_0385 layer1_0_part_0386)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0388 : QuadLayer := (.node layer1_0_part_0384 layer1_0_part_0387)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0389 : QuadLayer := (.leaf certificateQuadLayers1Mask196)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0390 : QuadLayer := (.leaf certificateQuadLayers1Mask197)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0391 : QuadLayer := (.node layer1_0_part_0389 layer1_0_part_0390)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0392 : QuadLayer := (.leaf certificateQuadLayers1Mask198)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0393 : QuadLayer := (.leaf certificateQuadLayers1Mask199)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0394 : QuadLayer := (.node layer1_0_part_0392 layer1_0_part_0393)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0395 : QuadLayer := (.node layer1_0_part_0391 layer1_0_part_0394)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0396 : QuadLayer := (.node layer1_0_part_0388 layer1_0_part_0395)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0397 : QuadLayer := (.leaf certificateQuadLayers1Mask200)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0398 : QuadLayer := (.leaf certificateQuadLayers1Mask201)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0399 : QuadLayer := (.node layer1_0_part_0397 layer1_0_part_0398)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0400 : QuadLayer := (.leaf certificateQuadLayers1Mask202)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0401 : QuadLayer := (.leaf certificateQuadLayers1Mask203)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0402 : QuadLayer := (.node layer1_0_part_0400 layer1_0_part_0401)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0403 : QuadLayer := (.node layer1_0_part_0399 layer1_0_part_0402)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0404 : QuadLayer := (.leaf certificateQuadLayers1Mask204)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0405 : QuadLayer := (.leaf certificateQuadLayers1Mask205)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0406 : QuadLayer := (.node layer1_0_part_0404 layer1_0_part_0405)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0407 : QuadLayer := (.leaf certificateQuadLayers1Mask206)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0408 : QuadLayer := (.leaf certificateQuadLayers1Mask207)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0409 : QuadLayer := (.node layer1_0_part_0407 layer1_0_part_0408)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0410 : QuadLayer := (.node layer1_0_part_0406 layer1_0_part_0409)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0411 : QuadLayer := (.node layer1_0_part_0403 layer1_0_part_0410)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0412 : QuadLayer := (.node layer1_0_part_0396 layer1_0_part_0411)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0413 : QuadLayer := (.leaf certificateQuadLayers1Mask208)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0414 : QuadLayer := (.leaf certificateQuadLayers1Mask209)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0415 : QuadLayer := (.node layer1_0_part_0413 layer1_0_part_0414)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0416 : QuadLayer := (.leaf certificateQuadLayers1Mask210)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0417 : QuadLayer := (.leaf certificateQuadLayers1Mask211)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0418 : QuadLayer := (.node layer1_0_part_0416 layer1_0_part_0417)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0419 : QuadLayer := (.node layer1_0_part_0415 layer1_0_part_0418)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0420 : QuadLayer := (.leaf certificateQuadLayers1Mask212)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0421 : QuadLayer := (.leaf certificateQuadLayers1Mask213)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0422 : QuadLayer := (.node layer1_0_part_0420 layer1_0_part_0421)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0423 : QuadLayer := (.leaf certificateQuadLayers1Mask214)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0424 : QuadLayer := (.leaf certificateQuadLayers1Mask215)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0425 : QuadLayer := (.node layer1_0_part_0423 layer1_0_part_0424)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0426 : QuadLayer := (.node layer1_0_part_0422 layer1_0_part_0425)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0427 : QuadLayer := (.node layer1_0_part_0419 layer1_0_part_0426)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0428 : QuadLayer := (.leaf certificateQuadLayers1Mask216)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0429 : QuadLayer := (.leaf certificateQuadLayers1Mask217)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0430 : QuadLayer := (.node layer1_0_part_0428 layer1_0_part_0429)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0431 : QuadLayer := (.leaf certificateQuadLayers1Mask218)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0432 : QuadLayer := (.leaf certificateQuadLayers1Mask219)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0433 : QuadLayer := (.node layer1_0_part_0431 layer1_0_part_0432)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0434 : QuadLayer := (.node layer1_0_part_0430 layer1_0_part_0433)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0435 : QuadLayer := (.leaf certificateQuadLayers1Mask220)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0436 : QuadLayer := (.leaf certificateQuadLayers1Mask221)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0437 : QuadLayer := (.node layer1_0_part_0435 layer1_0_part_0436)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0438 : QuadLayer := (.leaf certificateQuadLayers1Mask222)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0439 : QuadLayer := (.leaf certificateQuadLayers1Mask223)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0440 : QuadLayer := (.node layer1_0_part_0438 layer1_0_part_0439)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0441 : QuadLayer := (.node layer1_0_part_0437 layer1_0_part_0440)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0442 : QuadLayer := (.node layer1_0_part_0434 layer1_0_part_0441)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0443 : QuadLayer := (.node layer1_0_part_0427 layer1_0_part_0442)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0444 : QuadLayer := (.node layer1_0_part_0412 layer1_0_part_0443)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0445 : QuadLayer := (.leaf certificateQuadLayers1Mask224)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0446 : QuadLayer := (.leaf certificateQuadLayers1Mask225)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0447 : QuadLayer := (.node layer1_0_part_0445 layer1_0_part_0446)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0448 : QuadLayer := (.leaf certificateQuadLayers1Mask226)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0449 : QuadLayer := (.leaf certificateQuadLayers1Mask227)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0450 : QuadLayer := (.node layer1_0_part_0448 layer1_0_part_0449)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0451 : QuadLayer := (.node layer1_0_part_0447 layer1_0_part_0450)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0452 : QuadLayer := (.leaf certificateQuadLayers1Mask228)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0453 : QuadLayer := (.leaf certificateQuadLayers1Mask229)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0454 : QuadLayer := (.node layer1_0_part_0452 layer1_0_part_0453)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0455 : QuadLayer := (.leaf certificateQuadLayers1Mask230)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0456 : QuadLayer := (.leaf certificateQuadLayers1Mask231)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0457 : QuadLayer := (.node layer1_0_part_0455 layer1_0_part_0456)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0458 : QuadLayer := (.node layer1_0_part_0454 layer1_0_part_0457)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0459 : QuadLayer := (.node layer1_0_part_0451 layer1_0_part_0458)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0460 : QuadLayer := (.leaf certificateQuadLayers1Mask232)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0461 : QuadLayer := (.leaf certificateQuadLayers1Mask233)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0462 : QuadLayer := (.node layer1_0_part_0460 layer1_0_part_0461)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0463 : QuadLayer := (.leaf certificateQuadLayers1Mask234)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0464 : QuadLayer := (.leaf certificateQuadLayers1Mask235)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0465 : QuadLayer := (.node layer1_0_part_0463 layer1_0_part_0464)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0466 : QuadLayer := (.node layer1_0_part_0462 layer1_0_part_0465)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0467 : QuadLayer := (.leaf certificateQuadLayers1Mask236)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0468 : QuadLayer := (.leaf certificateQuadLayers1Mask237)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0469 : QuadLayer := (.node layer1_0_part_0467 layer1_0_part_0468)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0470 : QuadLayer := (.leaf certificateQuadLayers1Mask238)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0471 : QuadLayer := (.leaf certificateQuadLayers1Mask239)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0472 : QuadLayer := (.node layer1_0_part_0470 layer1_0_part_0471)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0473 : QuadLayer := (.node layer1_0_part_0469 layer1_0_part_0472)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0474 : QuadLayer := (.node layer1_0_part_0466 layer1_0_part_0473)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0475 : QuadLayer := (.node layer1_0_part_0459 layer1_0_part_0474)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0476 : QuadLayer := (.leaf certificateQuadLayers1Mask240)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0477 : QuadLayer := (.leaf certificateQuadLayers1Mask241)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0478 : QuadLayer := (.node layer1_0_part_0476 layer1_0_part_0477)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0479 : QuadLayer := (.leaf certificateQuadLayers1Mask242)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0480 : QuadLayer := (.leaf certificateQuadLayers1Mask243)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0481 : QuadLayer := (.node layer1_0_part_0479 layer1_0_part_0480)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0482 : QuadLayer := (.node layer1_0_part_0478 layer1_0_part_0481)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0483 : QuadLayer := (.leaf certificateQuadLayers1Mask244)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0484 : QuadLayer := (.leaf certificateQuadLayers1Mask245)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0485 : QuadLayer := (.node layer1_0_part_0483 layer1_0_part_0484)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0486 : QuadLayer := (.leaf certificateQuadLayers1Mask246)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0487 : QuadLayer := (.leaf certificateQuadLayers1Mask247)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0488 : QuadLayer := (.node layer1_0_part_0486 layer1_0_part_0487)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0489 : QuadLayer := (.node layer1_0_part_0485 layer1_0_part_0488)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0490 : QuadLayer := (.node layer1_0_part_0482 layer1_0_part_0489)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0491 : QuadLayer := (.leaf certificateQuadLayers1Mask248)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0492 : QuadLayer := (.leaf certificateQuadLayers1Mask249)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0493 : QuadLayer := (.node layer1_0_part_0491 layer1_0_part_0492)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0494 : QuadLayer := (.leaf certificateQuadLayers1Mask250)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0495 : QuadLayer := (.leaf certificateQuadLayers1Mask251)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0496 : QuadLayer := (.node layer1_0_part_0494 layer1_0_part_0495)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0497 : QuadLayer := (.node layer1_0_part_0493 layer1_0_part_0496)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0498 : QuadLayer := (.leaf certificateQuadLayers1Mask252)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0499 : QuadLayer := (.leaf certificateQuadLayers1Mask253)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0500 : QuadLayer := (.node layer1_0_part_0498 layer1_0_part_0499)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0501 : QuadLayer := (.leaf certificateQuadLayers1Mask254)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0502 : QuadLayer := (.leaf certificateQuadLayers1Mask255)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0503 : QuadLayer := (.node layer1_0_part_0501 layer1_0_part_0502)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0504 : QuadLayer := (.node layer1_0_part_0500 layer1_0_part_0503)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0505 : QuadLayer := (.node layer1_0_part_0497 layer1_0_part_0504)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0506 : QuadLayer := (.node layer1_0_part_0490 layer1_0_part_0505)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0507 : QuadLayer := (.node layer1_0_part_0475 layer1_0_part_0506)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0508 : QuadLayer := (.node layer1_0_part_0444 layer1_0_part_0507)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0509 : QuadLayer := (.node layer1_0_part_0381 layer1_0_part_0508)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0510 : QuadLayer := (.node layer1_0_part_0254 layer1_0_part_0509)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0511 : QuadLayer := (.leaf certificateQuadLayers1Mask256)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0512 : QuadLayer := (.leaf certificateQuadLayers1Mask257)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0513 : QuadLayer := (.node layer1_0_part_0511 layer1_0_part_0512)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0514 : QuadLayer := (.leaf certificateQuadLayers1Mask258)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0515 : QuadLayer := (.leaf certificateQuadLayers1Mask259)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0516 : QuadLayer := (.node layer1_0_part_0514 layer1_0_part_0515)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0517 : QuadLayer := (.node layer1_0_part_0513 layer1_0_part_0516)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0518 : QuadLayer := (.leaf certificateQuadLayers1Mask260)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0519 : QuadLayer := (.leaf certificateQuadLayers1Mask261)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0520 : QuadLayer := (.node layer1_0_part_0518 layer1_0_part_0519)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0521 : QuadLayer := (.leaf certificateQuadLayers1Mask262)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0522 : QuadLayer := (.leaf certificateQuadLayers1Mask263)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0523 : QuadLayer := (.node layer1_0_part_0521 layer1_0_part_0522)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0524 : QuadLayer := (.node layer1_0_part_0520 layer1_0_part_0523)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0525 : QuadLayer := (.node layer1_0_part_0517 layer1_0_part_0524)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0526 : QuadLayer := (.leaf certificateQuadLayers1Mask264)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0527 : QuadLayer := (.leaf certificateQuadLayers1Mask265)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0528 : QuadLayer := (.node layer1_0_part_0526 layer1_0_part_0527)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0529 : QuadLayer := (.leaf certificateQuadLayers1Mask266)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0530 : QuadLayer := (.leaf certificateQuadLayers1Mask267)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0531 : QuadLayer := (.node layer1_0_part_0529 layer1_0_part_0530)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0532 : QuadLayer := (.node layer1_0_part_0528 layer1_0_part_0531)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0533 : QuadLayer := (.leaf certificateQuadLayers1Mask268)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0534 : QuadLayer := (.leaf certificateQuadLayers1Mask269)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0535 : QuadLayer := (.node layer1_0_part_0533 layer1_0_part_0534)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0536 : QuadLayer := (.leaf certificateQuadLayers1Mask270)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0537 : QuadLayer := (.leaf certificateQuadLayers1Mask271)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0538 : QuadLayer := (.node layer1_0_part_0536 layer1_0_part_0537)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0539 : QuadLayer := (.node layer1_0_part_0535 layer1_0_part_0538)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0540 : QuadLayer := (.node layer1_0_part_0532 layer1_0_part_0539)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0541 : QuadLayer := (.node layer1_0_part_0525 layer1_0_part_0540)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0542 : QuadLayer := (.leaf certificateQuadLayers1Mask272)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0543 : QuadLayer := (.leaf certificateQuadLayers1Mask273)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0544 : QuadLayer := (.node layer1_0_part_0542 layer1_0_part_0543)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0545 : QuadLayer := (.leaf certificateQuadLayers1Mask274)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0546 : QuadLayer := (.leaf certificateQuadLayers1Mask275)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0547 : QuadLayer := (.node layer1_0_part_0545 layer1_0_part_0546)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0548 : QuadLayer := (.node layer1_0_part_0544 layer1_0_part_0547)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0549 : QuadLayer := (.leaf certificateQuadLayers1Mask276)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0550 : QuadLayer := (.leaf certificateQuadLayers1Mask277)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0551 : QuadLayer := (.node layer1_0_part_0549 layer1_0_part_0550)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0552 : QuadLayer := (.leaf certificateQuadLayers1Mask278)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0553 : QuadLayer := (.leaf certificateQuadLayers1Mask279)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0554 : QuadLayer := (.node layer1_0_part_0552 layer1_0_part_0553)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0555 : QuadLayer := (.node layer1_0_part_0551 layer1_0_part_0554)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0556 : QuadLayer := (.node layer1_0_part_0548 layer1_0_part_0555)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0557 : QuadLayer := (.leaf certificateQuadLayers1Mask280)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0558 : QuadLayer := (.leaf certificateQuadLayers1Mask281)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0559 : QuadLayer := (.node layer1_0_part_0557 layer1_0_part_0558)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0560 : QuadLayer := (.leaf certificateQuadLayers1Mask282)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0561 : QuadLayer := (.leaf certificateQuadLayers1Mask283)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0562 : QuadLayer := (.node layer1_0_part_0560 layer1_0_part_0561)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0563 : QuadLayer := (.node layer1_0_part_0559 layer1_0_part_0562)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0564 : QuadLayer := (.leaf certificateQuadLayers1Mask284)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0565 : QuadLayer := (.leaf certificateQuadLayers1Mask285)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0566 : QuadLayer := (.node layer1_0_part_0564 layer1_0_part_0565)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0567 : QuadLayer := (.leaf certificateQuadLayers1Mask286)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0568 : QuadLayer := (.leaf certificateQuadLayers1Mask287)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0569 : QuadLayer := (.node layer1_0_part_0567 layer1_0_part_0568)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0570 : QuadLayer := (.node layer1_0_part_0566 layer1_0_part_0569)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0571 : QuadLayer := (.node layer1_0_part_0563 layer1_0_part_0570)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0572 : QuadLayer := (.node layer1_0_part_0556 layer1_0_part_0571)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0573 : QuadLayer := (.node layer1_0_part_0541 layer1_0_part_0572)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0575 : QuadLayer := (.node layer1_0_part_0573 layer1_0_part_0574)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0577 : QuadLayer := (.node layer1_0_part_0575 layer1_0_part_0576)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0579 : QuadLayer := (.node layer1_0_part_0577 layer1_0_part_0578)
/-- Generated certificate helper. -/
noncomputable def layer1_0_part_0580 : QuadLayer := (.node layer1_0_part_0510 layer1_0_part_0579)

/-- Generated certificate root. -/
noncomputable def L0 : QuadLayer := layer1_0_part_0580

end Sun273568.Quad.Prune1
