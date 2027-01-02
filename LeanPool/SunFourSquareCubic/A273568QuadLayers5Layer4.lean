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

/-- Four-prime pruning layer `L4` for the quad layers5layer4 case. -/
noncomputable def layer5x4Part0000 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0001 : QuadLayer := (.leaf (sunMask%
    ["8z10332/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0002 : QuadLayer := (.node layer5x4Part0000 layer5x4Part0001)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0003 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0004 : QuadLayer := (.leaf (sunMask% ["8z10332/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0005 : QuadLayer := (.node layer5x4Part0003 layer5x4Part0004)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0006 : QuadLayer := (.node layer5x4Part0002 layer5x4Part0005)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0007 : QuadLayer := (.leaf (sunMask% ["4z11585/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0008 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0009 : QuadLayer := (.node layer5x4Part0007 layer5x4Part0008)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0010 : QuadLayer := (.leaf (sunMask% ["4z2818/2z8766/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0011 : QuadLayer := (.leaf (sunMask% ["2z8766/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0012 : QuadLayer := (.node layer5x4Part0010 layer5x4Part0011)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0013 : QuadLayer := (.node layer5x4Part0009 layer5x4Part0012)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0014 : QuadLayer := (.node layer5x4Part0006 layer5x4Part0013)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0015 : QuadLayer := (.leaf (sunMask% ["1z11801/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0016 : QuadLayer := (.leaf (sunMask% ["1z1468/8z10332/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0017 : QuadLayer := (.node layer5x4Part0015 layer5x4Part0016)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0018 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0019 : QuadLayer := (.leaf (sunMask% ["8z10332/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0020 : QuadLayer := (.node layer5x4Part0018 layer5x4Part0019)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0021 : QuadLayer := (.node layer5x4Part0017 layer5x4Part0020)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0022 : QuadLayer := (.leaf (sunMask% ["4z11585/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0023 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0024 : QuadLayer := (.node layer5x4Part0022 layer5x4Part0023)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0025 : QuadLayer := (.leaf (sunMask% ["4z11585/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0026 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0027 : QuadLayer := (.node layer5x4Part0025 layer5x4Part0026)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0028 : QuadLayer := (.node layer5x4Part0024 layer5x4Part0027)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0029 : QuadLayer := (.node layer5x4Part0021 layer5x4Part0028)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0030 : QuadLayer := (.node layer5x4Part0014 layer5x4Part0029)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0031 : QuadLayer := (.leaf (sunMask% ["1z3736/2z6933/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0032 : QuadLayer := (.leaf (sunMask% ["1z3736/2z6933/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0033 : QuadLayer := (.node layer5x4Part0031 layer5x4Part0032)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0034 : QuadLayer := (.leaf (sunMask%
    ["2z3623/2z4011/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0035 : QuadLayer := (.leaf (sunMask% ["2z3623/2z4011/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0036 : QuadLayer := (.node layer5x4Part0034 layer5x4Part0035)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0037 : QuadLayer := (.node layer5x4Part0033 layer5x4Part0036)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0038 : QuadLayer := (.leaf (sunMask% ["2z5815/2z2248/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0039 : QuadLayer := (.leaf (sunMask% ["2z37/2z8064/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0040 : QuadLayer := (.node layer5x4Part0038 layer5x4Part0039)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0041 : QuadLayer := (.leaf (sunMask% ["2z2959/2z5142/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0042 : QuadLayer := (.leaf (sunMask% ["2z1084/2z4057/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0043 : QuadLayer := (.node layer5x4Part0041 layer5x4Part0042)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0044 : QuadLayer := (.node layer5x4Part0040 layer5x4Part0043)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0045 : QuadLayer := (.node layer5x4Part0037 layer5x4Part0044)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0046 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0047 : QuadLayer := (.leaf (sunMask% ["1z7541/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0048 : QuadLayer := (.node layer5x4Part0046 layer5x4Part0047)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0049 : QuadLayer := (.leaf (sunMask% ["8z1791/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0050 : QuadLayer := (.leaf (sunMask% ["1z1778/1z2710/1z7541/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0051 : QuadLayer := (.node layer5x4Part0049 layer5x4Part0050)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0052 : QuadLayer := (.node layer5x4Part0048 layer5x4Part0051)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0053 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0054 : QuadLayer := (.leaf (sunMask%
    ["8z770/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0055 : QuadLayer := (.node layer5x4Part0053 layer5x4Part0054)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0056 : QuadLayer := (.leaf (sunMask% ["4z10691/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0057 : QuadLayer := (.leaf (sunMask%
    ["4z438/1z3536/1z6715/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0058 : QuadLayer := (.node layer5x4Part0056 layer5x4Part0057)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0059 : QuadLayer := (.node layer5x4Part0055 layer5x4Part0058)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0060 : QuadLayer := (.node layer5x4Part0052 layer5x4Part0059)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0061 : QuadLayer := (.node layer5x4Part0045 layer5x4Part0060)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0062 : QuadLayer := (.node layer5x4Part0030 layer5x4Part0061)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0063 : QuadLayer := (.leaf (sunMask%
    ["4z1813/4z4353/1z5476/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0064 : QuadLayer := (.leaf (sunMask% ["4z9830/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0065 : QuadLayer := (.node layer5x4Part0063 layer5x4Part0064)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0066 : QuadLayer := (.leaf (sunMask%
    ["2z1183/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0067 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0068 : QuadLayer := (.node layer5x4Part0066 layer5x4Part0067)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0069 : QuadLayer := (.node layer5x4Part0065 layer5x4Part0068)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0070 : QuadLayer := (.leaf (sunMask% ["4z3065/1z3792/1z4785/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0071 : QuadLayer := (.leaf (sunMask% ["2z240/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0072 : QuadLayer := (.node layer5x4Part0070 layer5x4Part0071)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0073 : QuadLayer := (.leaf (sunMask% ["1z4785/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0074 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0075 : QuadLayer := (.node layer5x4Part0073 layer5x4Part0074)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0076 : QuadLayer := (.node layer5x4Part0072 layer5x4Part0075)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0077 : QuadLayer := (.node layer5x4Part0069 layer5x4Part0076)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0078 : QuadLayer := (.leaf (sunMask% ["1z4106/1z279/4z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0079 : QuadLayer := (.leaf (sunMask% ["1z7541/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0080 : QuadLayer := (.node layer5x4Part0078 layer5x4Part0079)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0081 : QuadLayer := (.leaf (sunMask% ["1z4785/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0082 : QuadLayer := (.leaf (sunMask% ["1z6535/1z326/1z678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0083 : QuadLayer := (.node layer5x4Part0081 layer5x4Part0082)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0084 : QuadLayer := (.node layer5x4Part0080 layer5x4Part0083)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0085 : QuadLayer := (.leaf (sunMask% ["4z8720/2z16/8z1092/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0086 : QuadLayer := (.leaf (sunMask% ["4z9830/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0087 : QuadLayer := (.node layer5x4Part0085 layer5x4Part0086)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0088 : QuadLayer := (.leaf (sunMask% ["4z10691/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0089 : QuadLayer := (.leaf (sunMask% ["4z9137/8z443/2z1109/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0090 : QuadLayer := (.node layer5x4Part0088 layer5x4Part0089)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0091 : QuadLayer := (.node layer5x4Part0087 layer5x4Part0090)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0092 : QuadLayer := (.node layer5x4Part0084 layer5x4Part0091)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0093 : QuadLayer := (.node layer5x4Part0077 layer5x4Part0092)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0094 : QuadLayer := (.leaf (sunMask% ["8z2249/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0095 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0096 : QuadLayer := (.node layer5x4Part0094 layer5x4Part0095)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0097 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0098 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0099 : QuadLayer := (.node layer5x4Part0097 layer5x4Part0098)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0100 : QuadLayer := (.node layer5x4Part0096 layer5x4Part0099)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0101 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0102 : QuadLayer := (.leaf (sunMask% ["8z12492/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0103 : QuadLayer := (.node layer5x4Part0101 layer5x4Part0102)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0104 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0105 : QuadLayer := (.leaf (sunMask%
    ["4z7864/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0106 : QuadLayer := (.node layer5x4Part0104 layer5x4Part0105)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0107 : QuadLayer := (.node layer5x4Part0103 layer5x4Part0106)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0108 : QuadLayer := (.node layer5x4Part0100 layer5x4Part0107)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0109 : QuadLayer := (.leaf (sunMask% ["8z8858/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0110 : QuadLayer := (.leaf (sunMask%
    ["8z994/2z2638/8z2826/2z6031/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0111 : QuadLayer := (.node layer5x4Part0109 layer5x4Part0110)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0112 : QuadLayer := (.leaf (sunMask% ["2z5289/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0113 : QuadLayer := (.leaf (sunMask%
    ["2z158/1z3473/4z2574/2z5289/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0114 : QuadLayer := (.node layer5x4Part0112 layer5x4Part0113)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0115 : QuadLayer := (.node layer5x4Part0111 layer5x4Part0114)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0116 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0117 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0118 : QuadLayer := (.node layer5x4Part0116 layer5x4Part0117)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0119 : QuadLayer := (.leaf (sunMask% ["4z3257/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0120 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0121 : QuadLayer := (.node layer5x4Part0119 layer5x4Part0120)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0122 : QuadLayer := (.node layer5x4Part0118 layer5x4Part0121)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0123 : QuadLayer := (.node layer5x4Part0115 layer5x4Part0122)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0124 : QuadLayer := (.node layer5x4Part0108 layer5x4Part0123)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0125 : QuadLayer := (.node layer5x4Part0093 layer5x4Part0124)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0126 : QuadLayer := (.node layer5x4Part0062 layer5x4Part0125)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0127 : QuadLayer := (.leaf (sunMask% ["8z8858/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0128 : QuadLayer := (.leaf (sunMask% ["8z2327/8z2678/4z3851/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0129 : QuadLayer := (.node layer5x4Part0127 layer5x4Part0128)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0130 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0131 : QuadLayer := (.leaf (sunMask% ["1z11338/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0132 : QuadLayer := (.node layer5x4Part0130 layer5x4Part0131)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0133 : QuadLayer := (.node layer5x4Part0129 layer5x4Part0132)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0134 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0135 : QuadLayer := (.leaf (sunMask% ["2z6031/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0136 : QuadLayer := (.node layer5x4Part0134 layer5x4Part0135)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0137 : QuadLayer := (.leaf (sunMask% ["2z5289/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0138 : QuadLayer := (.leaf (sunMask% ["1z4459/2z2389/8z2899/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0139 : QuadLayer := (.node layer5x4Part0137 layer5x4Part0138)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0140 : QuadLayer := (.node layer5x4Part0136 layer5x4Part0139)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0141 : QuadLayer := (.node layer5x4Part0133 layer5x4Part0140)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0142 : QuadLayer := (.leaf (sunMask% ["4z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0143 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0144 : QuadLayer := (.node layer5x4Part0142 layer5x4Part0143)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0145 : QuadLayer := (.leaf (sunMask%
    ["8z8883/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0146 : QuadLayer := (.leaf (sunMask% ["4z2178/4z1576/4z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0147 : QuadLayer := (.node layer5x4Part0145 layer5x4Part0146)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0148 : QuadLayer := (.node layer5x4Part0144 layer5x4Part0147)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0149 : QuadLayer := (.leaf (sunMask%
    ["8z4570/4z4938/4z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0150 : QuadLayer := (.leaf (sunMask% ["8z4570/4z6023/4z1282/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0151 : QuadLayer := (.node layer5x4Part0149 layer5x4Part0150)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0152 : QuadLayer := (.leaf (sunMask%
    ["2z2451/8z1576/4z5118/4z2187/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0153 : QuadLayer := (.leaf (sunMask% ["2z4028/4z4938/4z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0154 : QuadLayer := (.node layer5x4Part0152 layer5x4Part0153)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0155 : QuadLayer := (.node layer5x4Part0151 layer5x4Part0154)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0156 : QuadLayer := (.node layer5x4Part0148 layer5x4Part0155)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0157 : QuadLayer := (.node layer5x4Part0141 layer5x4Part0156)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0158 : QuadLayer := (.leaf (sunMask% ["2z6507/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0159 : QuadLayer := (.leaf (sunMask%
    ["4z8620/4z1282/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0160 : QuadLayer := (.node layer5x4Part0158 layer5x4Part0159)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0161 : QuadLayer := (.leaf (sunMask%
    ["2z509/8z1941/8z2375/2z6507/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0162 : QuadLayer := (.leaf (sunMask% ["2z11335/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0163 : QuadLayer := (.node layer5x4Part0161 layer5x4Part0162)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0164 : QuadLayer := (.node layer5x4Part0160 layer5x4Part0163)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0165 : QuadLayer := (.leaf (sunMask% ["8z11877/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0166 : QuadLayer := (.leaf (sunMask%
    ["8z11877/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0167 : QuadLayer := (.node layer5x4Part0165 layer5x4Part0166)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0168 : QuadLayer := (.leaf (sunMask% ["8z8883/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0169 : QuadLayer := (.leaf (sunMask%
    ["2z1976/4z3944/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0170 : QuadLayer := (.node layer5x4Part0168 layer5x4Part0169)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0171 : QuadLayer := (.node layer5x4Part0167 layer5x4Part0170)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0172 : QuadLayer := (.node layer5x4Part0164 layer5x4Part0171)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0173 : QuadLayer := (.leaf (sunMask% ["2z6507/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0174 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0175 : QuadLayer := (.node layer5x4Part0173 layer5x4Part0174)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0176 : QuadLayer := (.leaf (sunMask%
    ["4z1429/8z2375/2z4454/8z2052/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0177 : QuadLayer := (.leaf (sunMask% ["2z5921/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0178 : QuadLayer := (.node layer5x4Part0176 layer5x4Part0177)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0179 : QuadLayer := (.node layer5x4Part0175 layer5x4Part0178)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0180 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0181 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0182 : QuadLayer := (.node layer5x4Part0180 layer5x4Part0181)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0183 : QuadLayer := (.leaf (sunMask% ["8z8883/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0184 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0185 : QuadLayer := (.node layer5x4Part0183 layer5x4Part0184)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0186 : QuadLayer := (.node layer5x4Part0182 layer5x4Part0185)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0187 : QuadLayer := (.node layer5x4Part0179 layer5x4Part0186)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0188 : QuadLayer := (.node layer5x4Part0172 layer5x4Part0187)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0189 : QuadLayer := (.node layer5x4Part0157 layer5x4Part0188)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0190 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0191 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0192 : QuadLayer := (.node layer5x4Part0190 layer5x4Part0191)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0193 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0194 : QuadLayer := (.leaf (sunMask% ["2z9554/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0195 : QuadLayer := (.node layer5x4Part0193 layer5x4Part0194)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0196 : QuadLayer := (.node layer5x4Part0192 layer5x4Part0195)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0197 : QuadLayer := (.leaf (sunMask% ["4z4163/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0198 : QuadLayer := (.leaf (sunMask%
    ["8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0199 : QuadLayer := (.node layer5x4Part0197 layer5x4Part0198)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0200 : QuadLayer := (.leaf (sunMask% ["4z2186/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0201 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0202 : QuadLayer := (.node layer5x4Part0200 layer5x4Part0201)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0203 : QuadLayer := (.node layer5x4Part0199 layer5x4Part0202)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0204 : QuadLayer := (.node layer5x4Part0196 layer5x4Part0203)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0205 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0206 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0207 : QuadLayer := (.node layer5x4Part0205 layer5x4Part0206)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0208 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0209 : QuadLayer := (.leaf (sunMask% ["2z3612/1z5941/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0210 : QuadLayer := (.node layer5x4Part0208 layer5x4Part0209)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0211 : QuadLayer := (.node layer5x4Part0207 layer5x4Part0210)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0212 : QuadLayer := (.leaf (sunMask% ["4z4163/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0213 : QuadLayer := (.leaf (sunMask% ["2z7780/8z1453/8z522/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0214 : QuadLayer := (.node layer5x4Part0212 layer5x4Part0213)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0215 : QuadLayer := (.leaf (sunMask% ["2z3462/4z2186/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0216 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0217 : QuadLayer := (.node layer5x4Part0215 layer5x4Part0216)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0218 : QuadLayer := (.node layer5x4Part0214 layer5x4Part0217)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0219 : QuadLayer := (.node layer5x4Part0211 layer5x4Part0218)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0220 : QuadLayer := (.node layer5x4Part0204 layer5x4Part0219)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0221 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0222 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0223 : QuadLayer := (.node layer5x4Part0221 layer5x4Part0222)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0224 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0225 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0226 : QuadLayer := (.node layer5x4Part0224 layer5x4Part0225)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0227 : QuadLayer := (.node layer5x4Part0223 layer5x4Part0226)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0228 : QuadLayer := (.leaf (sunMask% ["4z3959/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0229 : QuadLayer := (.leaf (sunMask% ["2z1031/2z8725/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0230 : QuadLayer := (.node layer5x4Part0228 layer5x4Part0229)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0231 : QuadLayer := (.leaf (sunMask%
    ["4z11525/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0232 : QuadLayer := (.leaf (sunMask% ["1z731/2z5209/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0233 : QuadLayer := (.node layer5x4Part0231 layer5x4Part0232)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0234 : QuadLayer := (.node layer5x4Part0230 layer5x4Part0233)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0235 : QuadLayer := (.node layer5x4Part0227 layer5x4Part0234)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0236 : QuadLayer := (.leaf (sunMask%
    ["2z1261/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0237 : QuadLayer := (.leaf (sunMask% ["1z11054/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0238 : QuadLayer := (.node layer5x4Part0236 layer5x4Part0237)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0239 : QuadLayer := (.leaf (sunMask%
    ["1z7172/4z4330/1z859/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0240 : QuadLayer := (.leaf (sunMask% ["4z3723/2z919/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0241 : QuadLayer := (.node layer5x4Part0239 layer5x4Part0240)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0242 : QuadLayer := (.node layer5x4Part0238 layer5x4Part0241)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0243 : QuadLayer := (.leaf (sunMask% ["2z1261/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0244 : QuadLayer := (.leaf (sunMask% ["2z3246/4z5359/1z1508/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0245 : QuadLayer := (.node layer5x4Part0243 layer5x4Part0244)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0246 : QuadLayer := (.leaf (sunMask%
    ["8z7635/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0247 : QuadLayer := (.leaf (sunMask% ["2z9250/8z317/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0248 : QuadLayer := (.node layer5x4Part0246 layer5x4Part0247)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0249 : QuadLayer := (.node layer5x4Part0245 layer5x4Part0248)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0250 : QuadLayer := (.node layer5x4Part0242 layer5x4Part0249)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0251 : QuadLayer := (.node layer5x4Part0235 layer5x4Part0250)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0252 : QuadLayer := (.node layer5x4Part0220 layer5x4Part0251)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0253 : QuadLayer := (.node layer5x4Part0189 layer5x4Part0252)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0254 : QuadLayer := (.node layer5x4Part0126 layer5x4Part0253)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0255 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0256 : QuadLayer := (.leaf (sunMask% ["2z10115/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0257 : QuadLayer := (.node layer5x4Part0255 layer5x4Part0256)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0258 : QuadLayer := (.leaf (sunMask%
    ["2z2097/8z6775/1z859/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0259 : QuadLayer := (.leaf (sunMask% ["2z381/2z9733/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0260 : QuadLayer := (.node layer5x4Part0258 layer5x4Part0259)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0261 : QuadLayer := (.node layer5x4Part0257 layer5x4Part0260)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0262 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0263 : QuadLayer := (.leaf (sunMask% ["1z5948/2z3596/1z1508/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0264 : QuadLayer := (.node layer5x4Part0262 layer5x4Part0263)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0265 : QuadLayer := (.leaf (sunMask% ["4z5190/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0266 : QuadLayer := (.leaf (sunMask% ["4z84/2z5105/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0267 : QuadLayer := (.node layer5x4Part0265 layer5x4Part0266)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0268 : QuadLayer := (.node layer5x4Part0264 layer5x4Part0267)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0269 : QuadLayer := (.node layer5x4Part0261 layer5x4Part0268)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0270 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0271 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0272 : QuadLayer := (.node layer5x4Part0270 layer5x4Part0271)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0273 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0274 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0275 : QuadLayer := (.node layer5x4Part0273 layer5x4Part0274)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0276 : QuadLayer := (.node layer5x4Part0272 layer5x4Part0275)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0277 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0278 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0279 : QuadLayer := (.node layer5x4Part0277 layer5x4Part0278)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0280 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0281 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0282 : QuadLayer := (.node layer5x4Part0280 layer5x4Part0281)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0283 : QuadLayer := (.node layer5x4Part0279 layer5x4Part0282)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0284 : QuadLayer := (.node layer5x4Part0276 layer5x4Part0283)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0285 : QuadLayer := (.node layer5x4Part0269 layer5x4Part0284)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0286 : QuadLayer := (.leaf (sunMask% ["4z3332/2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0287 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0288 : QuadLayer := (.node layer5x4Part0286 layer5x4Part0287)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0289 : QuadLayer := (.leaf (sunMask% ["4z6876/1z267/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0290 : QuadLayer := (.leaf (sunMask% ["8z2469/2z1288/2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0291 : QuadLayer := (.node layer5x4Part0289 layer5x4Part0290)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0292 : QuadLayer := (.node layer5x4Part0288 layer5x4Part0291)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0293 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0294 : QuadLayer := (.leaf (sunMask% ["2z2504/4z776/4z8384/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0295 : QuadLayer := (.node layer5x4Part0293 layer5x4Part0294)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0296 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0297 : QuadLayer := (.leaf (sunMask%
    ["4z2888/1z1171/2z5100/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0298 : QuadLayer := (.node layer5x4Part0296 layer5x4Part0297)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0299 : QuadLayer := (.node layer5x4Part0295 layer5x4Part0298)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0300 : QuadLayer := (.node layer5x4Part0292 layer5x4Part0299)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0301 : QuadLayer := (.leaf (sunMask% ["2z1398/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0302 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0303 : QuadLayer := (.node layer5x4Part0301 layer5x4Part0302)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0304 : QuadLayer := (.leaf (sunMask% ["1z267/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0305 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0306 : QuadLayer := (.node layer5x4Part0304 layer5x4Part0305)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0307 : QuadLayer := (.node layer5x4Part0303 layer5x4Part0306)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0308 : QuadLayer := (.leaf (sunMask%
    ["8z9102/2z1398/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0309 : QuadLayer := (.leaf (sunMask% ["8z3569/4z5456/8z2927/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0310 : QuadLayer := (.node layer5x4Part0308 layer5x4Part0309)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0311 : QuadLayer := (.leaf (sunMask%
    ["8z7573/8z2927/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0312 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0313 : QuadLayer := (.node layer5x4Part0311 layer5x4Part0312)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0314 : QuadLayer := (.node layer5x4Part0310 layer5x4Part0313)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0315 : QuadLayer := (.node layer5x4Part0307 layer5x4Part0314)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0316 : QuadLayer := (.node layer5x4Part0300 layer5x4Part0315)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0317 : QuadLayer := (.node layer5x4Part0285 layer5x4Part0316)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0318 : QuadLayer := (.leaf (sunMask%
    ["4z3332/2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0319 : QuadLayer := (.leaf (sunMask% ["2z11666/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0320 : QuadLayer := (.node layer5x4Part0318 layer5x4Part0319)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0321 : QuadLayer := (.leaf (sunMask% ["4z7144/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0322 : QuadLayer := (.leaf (sunMask% ["2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0323 : QuadLayer := (.node layer5x4Part0321 layer5x4Part0322)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0324 : QuadLayer := (.node layer5x4Part0320 layer5x4Part0323)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0325 : QuadLayer := (.leaf (sunMask% ["8z10501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0326 : QuadLayer := (.leaf (sunMask% ["8z2927/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0327 : QuadLayer := (.node layer5x4Part0325 layer5x4Part0326)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0328 : QuadLayer := (.leaf (sunMask% ["8z7573/8z2927/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0329 : QuadLayer := (.leaf (sunMask%
    ["1z6272/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0330 : QuadLayer := (.node layer5x4Part0328 layer5x4Part0329)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0331 : QuadLayer := (.node layer5x4Part0327 layer5x4Part0330)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0332 : QuadLayer := (.node layer5x4Part0324 layer5x4Part0331)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0333 : QuadLayer := (.leaf (sunMask% ["4z8295/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0334 : QuadLayer := (.leaf (sunMask%
    ["8z8156/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0335 : QuadLayer := (.node layer5x4Part0333 layer5x4Part0334)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0336 : QuadLayer := (.leaf (sunMask% ["8z5868/1z715/1z3438/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0337 : QuadLayer := (.leaf (sunMask%
    ["4z4846/1z2712/1z4154/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0338 : QuadLayer := (.node layer5x4Part0336 layer5x4Part0337)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0339 : QuadLayer := (.node layer5x4Part0335 layer5x4Part0338)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0340 : QuadLayer := (.leaf (sunMask% ["4z1191/8z7103/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0341 : QuadLayer := (.leaf (sunMask% ["2z1999/8z7960/4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0342 : QuadLayer := (.node layer5x4Part0340 layer5x4Part0341)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0343 : QuadLayer := (.leaf (sunMask%
    ["2z1505/8z5868/1z475/8z2109/4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0344 : QuadLayer := (.leaf (sunMask% ["1z8309/1z475/8z3678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0345 : QuadLayer := (.node layer5x4Part0343 layer5x4Part0344)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0346 : QuadLayer := (.node layer5x4Part0342 layer5x4Part0345)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0347 : QuadLayer := (.node layer5x4Part0339 layer5x4Part0346)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0348 : QuadLayer := (.node layer5x4Part0332 layer5x4Part0347)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0349 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0350 : QuadLayer := (.leaf (sunMask% ["4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0351 : QuadLayer := (.node layer5x4Part0349 layer5x4Part0350)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0352 : QuadLayer := (.leaf (sunMask% ["4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0353 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0354 : QuadLayer := (.node layer5x4Part0352 layer5x4Part0353)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0355 : QuadLayer := (.node layer5x4Part0351 layer5x4Part0354)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0356 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0357 : QuadLayer := (.leaf (sunMask%
    ["8z8156/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0358 : QuadLayer := (.node layer5x4Part0356 layer5x4Part0357)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0359 : QuadLayer := (.leaf (sunMask% ["8z10227/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0360 : QuadLayer := (.leaf (sunMask% ["2z8539/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0361 : QuadLayer := (.node layer5x4Part0359 layer5x4Part0360)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0362 : QuadLayer := (.node layer5x4Part0358 layer5x4Part0361)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0363 : QuadLayer := (.node layer5x4Part0355 layer5x4Part0362)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0364 : QuadLayer := (.leaf (sunMask% ["1z6055/2z811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0365 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0366 : QuadLayer := (.node layer5x4Part0364 layer5x4Part0365)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0367 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0368 : QuadLayer := (.leaf (sunMask% ["2z1671/1z6867/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0369 : QuadLayer := (.node layer5x4Part0367 layer5x4Part0368)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0370 : QuadLayer := (.node layer5x4Part0366 layer5x4Part0369)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0371 : QuadLayer := (.leaf (sunMask% ["2z811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0372 : QuadLayer := (.leaf (sunMask% ["2z11529/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0373 : QuadLayer := (.node layer5x4Part0371 layer5x4Part0372)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0374 : QuadLayer := (.leaf (sunMask% ["2z7850/8z3678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0375 : QuadLayer := (.leaf (sunMask%
    ["8z3678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0376 : QuadLayer := (.node layer5x4Part0374 layer5x4Part0375)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0377 : QuadLayer := (.node layer5x4Part0373 layer5x4Part0376)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0378 : QuadLayer := (.node layer5x4Part0370 layer5x4Part0377)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0379 : QuadLayer := (.node layer5x4Part0363 layer5x4Part0378)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0380 : QuadLayer := (.node layer5x4Part0348 layer5x4Part0379)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0381 : QuadLayer := (.node layer5x4Part0317 layer5x4Part0380)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0382 : QuadLayer := (.leaf (sunMask%
    ["4z499/4z548/4z9133/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0383 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0384 : QuadLayer := (.node layer5x4Part0382 layer5x4Part0383)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0385 : QuadLayer := (.leaf (sunMask% ["8z264/4z984/1z8148/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0386 : QuadLayer := (.leaf (sunMask% ["4z9682/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0387 : QuadLayer := (.node layer5x4Part0385 layer5x4Part0386)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0388 : QuadLayer := (.node layer5x4Part0384 layer5x4Part0387)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0389 : QuadLayer := (.leaf (sunMask%
    ["4z2932/1z2311/4z1409/8z3027/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0390 : QuadLayer := (.leaf (sunMask% ["1z6428/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0391 : QuadLayer := (.node layer5x4Part0389 layer5x4Part0390)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0392 : QuadLayer := (.leaf (sunMask%
    ["8z2969/1z1990/4z562/8z3874/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0393 : QuadLayer := (.leaf (sunMask% ["4z9682/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0394 : QuadLayer := (.node layer5x4Part0392 layer5x4Part0393)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0395 : QuadLayer := (.node layer5x4Part0391 layer5x4Part0394)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0396 : QuadLayer := (.node layer5x4Part0388 layer5x4Part0395)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0397 : QuadLayer := (.leaf (sunMask% ["8z1431/8z12/8z1582/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0398 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0399 : QuadLayer := (.node layer5x4Part0397 layer5x4Part0398)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0400 : QuadLayer := (.leaf (sunMask%
    ["8z2291/8z1037/1z544/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0401 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0402 : QuadLayer := (.node layer5x4Part0400 layer5x4Part0401)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0403 : QuadLayer := (.node layer5x4Part0399 layer5x4Part0402)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0404 : QuadLayer := (.leaf (sunMask%
    ["2z3969/4z2383/1z6749/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0405 : QuadLayer := (.leaf (sunMask% ["1z6428/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0406 : QuadLayer := (.node layer5x4Part0404 layer5x4Part0405)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0407 : QuadLayer := (.leaf (sunMask%
    ["4z2184/2z519/1z6428/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0408 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0409 : QuadLayer := (.node layer5x4Part0407 layer5x4Part0408)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0410 : QuadLayer := (.node layer5x4Part0406 layer5x4Part0409)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0411 : QuadLayer := (.node layer5x4Part0403 layer5x4Part0410)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0412 : QuadLayer := (.node layer5x4Part0396 layer5x4Part0411)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0413 : QuadLayer := (.leaf (sunMask%
    ["8z1595/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0414 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0415 : QuadLayer := (.node layer5x4Part0413 layer5x4Part0414)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0416 : QuadLayer := (.leaf (sunMask% ["4z12321/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0417 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0418 : QuadLayer := (.node layer5x4Part0416 layer5x4Part0417)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0419 : QuadLayer := (.node layer5x4Part0415 layer5x4Part0418)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0420 : QuadLayer := (.leaf (sunMask% ["2z7362/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0421 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0422 : QuadLayer := (.node layer5x4Part0420 layer5x4Part0421)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0423 : QuadLayer := (.leaf (sunMask% ["1z544/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0424 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0425 : QuadLayer := (.node layer5x4Part0423 layer5x4Part0424)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0426 : QuadLayer := (.node layer5x4Part0422 layer5x4Part0425)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0427 : QuadLayer := (.node layer5x4Part0419 layer5x4Part0426)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0428 : QuadLayer := (.leaf (sunMask% ["4z3501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0429 : QuadLayer := (.leaf (sunMask%
    ["1z5299/2z5881/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0430 : QuadLayer := (.node layer5x4Part0428 layer5x4Part0429)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0431 : QuadLayer := (.leaf (sunMask% ["4z11024/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0432 : QuadLayer := (.leaf (sunMask%
    ["4z564/4z245/4z7522/4z3501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0433 : QuadLayer := (.node layer5x4Part0431 layer5x4Part0432)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0434 : QuadLayer := (.node layer5x4Part0430 layer5x4Part0433)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0435 : QuadLayer := (.leaf (sunMask% ["1z4916/4z2050/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0436 : QuadLayer := (.leaf (sunMask% ["4z7407/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0437 : QuadLayer := (.node layer5x4Part0435 layer5x4Part0436)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0438 : QuadLayer := (.leaf (sunMask% ["1z4916/4z2050/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0439 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0440 : QuadLayer := (.node layer5x4Part0438 layer5x4Part0439)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0441 : QuadLayer := (.node layer5x4Part0437 layer5x4Part0440)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0442 : QuadLayer := (.node layer5x4Part0434 layer5x4Part0441)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0443 : QuadLayer := (.node layer5x4Part0427 layer5x4Part0442)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0444 : QuadLayer := (.node layer5x4Part0412 layer5x4Part0443)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0445 : QuadLayer := (.leaf (sunMask% ["2z5857/4z3501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0446 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0447 : QuadLayer := (.node layer5x4Part0445 layer5x4Part0446)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0448 : QuadLayer := (.leaf (sunMask% ["4z928/4z6545/8z2667/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0449 : QuadLayer := (.leaf (sunMask% ["4z5711/4z3501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0450 : QuadLayer := (.node layer5x4Part0448 layer5x4Part0449)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0451 : QuadLayer := (.node layer5x4Part0447 layer5x4Part0450)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0452 : QuadLayer := (.leaf (sunMask% ["2z9359/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0453 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0454 : QuadLayer := (.node layer5x4Part0452 layer5x4Part0453)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0455 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0456 : QuadLayer := (.leaf (sunMask%
    ["1z9512/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0457 : QuadLayer := (.node layer5x4Part0455 layer5x4Part0456)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0458 : QuadLayer := (.node layer5x4Part0454 layer5x4Part0457)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0459 : QuadLayer := (.node layer5x4Part0451 layer5x4Part0458)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0460 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0461 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0462 : QuadLayer := (.node layer5x4Part0460 layer5x4Part0461)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0463 : QuadLayer := (.leaf (sunMask%
    ["1z9604/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0464 : QuadLayer := (.leaf (sunMask% ["1z9512/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0465 : QuadLayer := (.node layer5x4Part0463 layer5x4Part0464)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0466 : QuadLayer := (.node layer5x4Part0462 layer5x4Part0465)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0467 : QuadLayer := (.leaf (sunMask%
    ["1z4916/4z2050/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0468 : QuadLayer := (.leaf (sunMask% ["1z3773/4z7407/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0469 : QuadLayer := (.node layer5x4Part0467 layer5x4Part0468)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0470 : QuadLayer := (.leaf (sunMask%
    ["4z881/4z928/4z2245/1z4916/4z2050/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0471 : QuadLayer := (.leaf (sunMask% ["4z1810/4z9213/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0472 : QuadLayer := (.node layer5x4Part0470 layer5x4Part0471)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0473 : QuadLayer := (.node layer5x4Part0469 layer5x4Part0472)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0474 : QuadLayer := (.node layer5x4Part0466 layer5x4Part0473)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0475 : QuadLayer := (.node layer5x4Part0459 layer5x4Part0474)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0476 : QuadLayer := (.leaf (sunMask% ["2z12256/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0477 : QuadLayer := (.leaf (sunMask% ["2z1275/1z10980/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0478 : QuadLayer := (.node layer5x4Part0476 layer5x4Part0477)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0479 : QuadLayer := (.leaf (sunMask% ["2z745/1z258/8z10721/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0480 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0481 : QuadLayer := (.node layer5x4Part0479 layer5x4Part0480)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0482 : QuadLayer := (.node layer5x4Part0478 layer5x4Part0481)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0483 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0484 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0485 : QuadLayer := (.node layer5x4Part0483 layer5x4Part0484)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0486 : QuadLayer := (.leaf (sunMask% ["8z10721/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0487 : QuadLayer := (.leaf (sunMask% ["8z4456/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0488 : QuadLayer := (.node layer5x4Part0486 layer5x4Part0487)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0489 : QuadLayer := (.node layer5x4Part0485 layer5x4Part0488)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0490 : QuadLayer := (.node layer5x4Part0482 layer5x4Part0489)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0491 : QuadLayer := (.leaf (sunMask% ["2z1385/8z3247/1z7622/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0492 : QuadLayer := (.leaf (sunMask%
    ["2z4633/1z3607/4z4014/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0493 : QuadLayer := (.node layer5x4Part0491 layer5x4Part0492)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0494 : QuadLayer := (.leaf (sunMask% ["1z5399/1z3607/4z4014/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0495 : QuadLayer := (.leaf (sunMask%
    ["8z3247/1z6088/4z413/4z1119/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0496 : QuadLayer := (.node layer5x4Part0494 layer5x4Part0495)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0497 : QuadLayer := (.node layer5x4Part0493 layer5x4Part0496)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0498 : QuadLayer := (.leaf (sunMask% ["8z3010/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0499 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0500 : QuadLayer := (.node layer5x4Part0498 layer5x4Part0499)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0501 : QuadLayer := (.leaf (sunMask% ["2z1081/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0502 : QuadLayer := (.leaf (sunMask% ["8z3693/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0503 : QuadLayer := (.node layer5x4Part0501 layer5x4Part0502)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0504 : QuadLayer := (.node layer5x4Part0500 layer5x4Part0503)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0505 : QuadLayer := (.node layer5x4Part0497 layer5x4Part0504)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0506 : QuadLayer := (.node layer5x4Part0490 layer5x4Part0505)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0507 : QuadLayer := (.node layer5x4Part0475 layer5x4Part0506)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0508 : QuadLayer := (.node layer5x4Part0444 layer5x4Part0507)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0509 : QuadLayer := (.node layer5x4Part0381 layer5x4Part0508)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0510 : QuadLayer := (.node layer5x4Part0254 layer5x4Part0509)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0511 : QuadLayer := (.leaf (sunMask% ["8z3010/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0512 : QuadLayer := (.leaf (sunMask% ["4z1740/1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0513 : QuadLayer := (.node layer5x4Part0511 layer5x4Part0512)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0514 : QuadLayer := (.leaf (sunMask% ["4z325/1z1414/1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0515 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0516 : QuadLayer := (.node layer5x4Part0514 layer5x4Part0515)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0517 : QuadLayer := (.node layer5x4Part0513 layer5x4Part0516)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0518 : QuadLayer := (.leaf (sunMask% ["8z10870/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0519 : QuadLayer := (.leaf (sunMask% ["1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0520 : QuadLayer := (.node layer5x4Part0518 layer5x4Part0519)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0521 : QuadLayer := (.leaf (sunMask%
    ["1z1295/2z2727/1z6724/1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0522 : QuadLayer := (.leaf (sunMask%
    ["8z1871/1z4541/8z762/8z3693/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0523 : QuadLayer := (.node layer5x4Part0521 layer5x4Part0522)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0524 : QuadLayer := (.node layer5x4Part0520 layer5x4Part0523)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0525 : QuadLayer := (.node layer5x4Part0517 layer5x4Part0524)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0526 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0527 : QuadLayer := (.leaf (sunMask%
    ["1z2258/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0528 : QuadLayer := (.node layer5x4Part0526 layer5x4Part0527)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0529 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0530 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0531 : QuadLayer := (.node layer5x4Part0529 layer5x4Part0530)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0532 : QuadLayer := (.node layer5x4Part0528 layer5x4Part0531)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0533 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0534 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0535 : QuadLayer := (.node layer5x4Part0533 layer5x4Part0534)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0536 : QuadLayer := (.leaf (sunMask% ["2z2025/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0537 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0538 : QuadLayer := (.node layer5x4Part0536 layer5x4Part0537)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0539 : QuadLayer := (.node layer5x4Part0535 layer5x4Part0538)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0540 : QuadLayer := (.node layer5x4Part0532 layer5x4Part0539)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0541 : QuadLayer := (.node layer5x4Part0525 layer5x4Part0540)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0542 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0543 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0544 : QuadLayer := (.node layer5x4Part0542 layer5x4Part0543)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0545 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0546 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0547 : QuadLayer := (.node layer5x4Part0545 layer5x4Part0546)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0548 : QuadLayer := (.node layer5x4Part0544 layer5x4Part0547)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0549 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0550 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0551 : QuadLayer := (.node layer5x4Part0549 layer5x4Part0550)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0552 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0553 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0554 : QuadLayer := (.node layer5x4Part0552 layer5x4Part0553)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0555 : QuadLayer := (.node layer5x4Part0551 layer5x4Part0554)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0556 : QuadLayer := (.node layer5x4Part0548 layer5x4Part0555)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0557 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0558 : QuadLayer := (.leaf (sunMask% ["1z3596/2z9208/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0559 : QuadLayer := (.node layer5x4Part0557 layer5x4Part0558)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0560 : QuadLayer := (.leaf (sunMask% ["1z3596/2z1002/4z8205/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0561 : QuadLayer := (.leaf (sunMask% ["1z10255/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0562 : QuadLayer := (.node layer5x4Part0560 layer5x4Part0561)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0563 : QuadLayer := (.node layer5x4Part0559 layer5x4Part0562)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0564 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0565 : QuadLayer := (.leaf (sunMask% ["1z1100/2z2495/2z9208/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0566 : QuadLayer := (.node layer5x4Part0564 layer5x4Part0565)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0567 : QuadLayer := (.leaf (sunMask%
    ["1z3596/2z9208/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0568 : QuadLayer := (.leaf (sunMask% ["1z10255/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0569 : QuadLayer := (.node layer5x4Part0567 layer5x4Part0568)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0570 : QuadLayer := (.node layer5x4Part0566 layer5x4Part0569)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0571 : QuadLayer := (.node layer5x4Part0563 layer5x4Part0570)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0572 : QuadLayer := (.node layer5x4Part0556 layer5x4Part0571)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0573 : QuadLayer := (.node layer5x4Part0541 layer5x4Part0572)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0575 : QuadLayer := (.node layer5x4Part0573 layer5x4Part0574)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0577 : QuadLayer := (.node layer5x4Part0575 layer5x4Part0576)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0579 : QuadLayer := (.node layer5x4Part0577 layer5x4Part0578)
/-- Generated certificate helper. -/
noncomputable def layer5x4Part0580 : QuadLayer := (.node layer5x4Part0510 layer5x4Part0579)

/-- Generated certificate root. -/
noncomputable def L4 : QuadLayer := layer5x4Part0580

end Sun273568.Quad.Prune5
