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

/-- Four-prime pruning layer `L3` for the quad layers5layer3 case. -/
noncomputable def layer5_3Part0000 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0001 : QuadLayer := (.leaf (sunMask%
    ["8z10332/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0002 : QuadLayer := (.node layer5_3Part0000 layer5_3Part0001)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0003 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0004 : QuadLayer := (.leaf (sunMask% ["8z10332/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0005 : QuadLayer := (.node layer5_3Part0003 layer5_3Part0004)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0006 : QuadLayer := (.node layer5_3Part0002 layer5_3Part0005)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0007 : QuadLayer := (.leaf (sunMask% ["4z11585/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0008 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0009 : QuadLayer := (.node layer5_3Part0007 layer5_3Part0008)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0010 : QuadLayer := (.leaf (sunMask% ["4z2818/2z8766/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0011 : QuadLayer := (.leaf (sunMask% ["2z4708/2z4057/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0012 : QuadLayer := (.node layer5_3Part0010 layer5_3Part0011)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0013 : QuadLayer := (.node layer5_3Part0009 layer5_3Part0012)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0014 : QuadLayer := (.node layer5_3Part0006 layer5_3Part0013)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0015 : QuadLayer := (.leaf (sunMask% ["1z9552/2z2248/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0016 : QuadLayer := (.leaf (sunMask% ["1z1468/8z10332/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0017 : QuadLayer := (.node layer5_3Part0015 layer5_3Part0016)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0018 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0019 : QuadLayer := (.leaf (sunMask% ["8z10332/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0020 : QuadLayer := (.node layer5_3Part0018 layer5_3Part0019)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0021 : QuadLayer := (.node layer5_3Part0017 layer5_3Part0020)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0022 : QuadLayer := (.leaf (sunMask% ["4z11585/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0023 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0024 : QuadLayer := (.node layer5_3Part0022 layer5_3Part0023)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0025 : QuadLayer := (.leaf (sunMask%
    ["4z11585/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0026 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0027 : QuadLayer := (.node layer5_3Part0025 layer5_3Part0026)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0028 : QuadLayer := (.node layer5_3Part0024 layer5_3Part0027)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0029 : QuadLayer := (.node layer5_3Part0021 layer5_3Part0028)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0030 : QuadLayer := (.node layer5_3Part0014 layer5_3Part0029)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0031 : QuadLayer := (.leaf (sunMask%
    ["1z3736/2z6933/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0032 : QuadLayer := (.leaf (sunMask% ["1z3736/2z6933/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0033 : QuadLayer := (.node layer5_3Part0031 layer5_3Part0032)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0034 : QuadLayer := (.leaf (sunMask% ["2z3623/2z4011/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0035 : QuadLayer := (.leaf (sunMask% ["2z3623/2z4011/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0036 : QuadLayer := (.node layer5_3Part0034 layer5_3Part0035)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0037 : QuadLayer := (.node layer5_3Part0033 layer5_3Part0036)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0038 : QuadLayer := (.leaf (sunMask% ["2z1406/8z4408/2z2248/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0039 : QuadLayer := (.leaf (sunMask%
    ["2z37/2z302/9z7761/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0040 : QuadLayer := (.node layer5_3Part0038 layer5_3Part0039)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0041 : QuadLayer := (.leaf (sunMask% ["2z2959/2z520/12z4620/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0042 : QuadLayer := (.leaf (sunMask% ["2z443/2z1084/2z4057/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0043 : QuadLayer := (.node layer5_3Part0041 layer5_3Part0042)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0044 : QuadLayer := (.node layer5_3Part0040 layer5_3Part0043)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0045 : QuadLayer := (.node layer5_3Part0037 layer5_3Part0044)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0046 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0047 : QuadLayer := (.leaf (sunMask%
    ["1z2710/1z5970/2z1570/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0048 : QuadLayer := (.node layer5_3Part0046 layer5_3Part0047)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0049 : QuadLayer := (.leaf (sunMask% ["8z42/9z1748/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0050 : QuadLayer := (.leaf (sunMask%
    ["1z1778/1z2710/1z7541/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0051 : QuadLayer := (.node layer5_3Part0049 layer5_3Part0050)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0052 : QuadLayer := (.node layer5_3Part0048 layer5_3Part0051)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0053 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0054 : QuadLayer := (.leaf (sunMask%
    ["2z14/2z33/8z770/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0055 : QuadLayer := (.node layer5_3Part0053 layer5_3Part0054)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0056 : QuadLayer := (.leaf (sunMask% ["4z438/1z9281/1z970/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0057 : QuadLayer := (.leaf (sunMask%
    ["4z438/1z3536/1z6715/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0058 : QuadLayer := (.node layer5_3Part0056 layer5_3Part0057)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0059 : QuadLayer := (.node layer5_3Part0055 layer5_3Part0058)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0060 : QuadLayer := (.node layer5_3Part0052 layer5_3Part0059)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0061 : QuadLayer := (.node layer5_3Part0045 layer5_3Part0060)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0062 : QuadLayer := (.node layer5_3Part0030 layer5_3Part0061)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0063 : QuadLayer := (.leaf (sunMask%
    ["4z1813/4z4353/1z5476/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0064 : QuadLayer := (.leaf (sunMask% ["4z1813/4z9480/1z349/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0065 : QuadLayer := (.node layer5_3Part0063 layer5_3Part0064)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0066 : QuadLayer := (.leaf (sunMask% ["8z12/2z25/2z1183/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0067 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0068 : QuadLayer := (.node layer5_3Part0066 layer5_3Part0067)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0069 : QuadLayer := (.node layer5_3Part0065 layer5_3Part0068)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0070 : QuadLayer := (.leaf (sunMask%
    ["4z3065/1z3792/1z4785/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0071 : QuadLayer := (.leaf (sunMask% ["2z11/12z227/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0072 : QuadLayer := (.node layer5_3Part0070 layer5_3Part0071)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0073 : QuadLayer := (.leaf (sunMask%
    ["4z6858/1z3697/2z1087/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0074 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0075 : QuadLayer := (.node layer5_3Part0073 layer5_3Part0074)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0076 : QuadLayer := (.node layer5_3Part0072 layer5_3Part0075)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0077 : QuadLayer := (.node layer5_3Part0069 layer5_3Part0076)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0078 : QuadLayer := (.leaf (sunMask%
    ["1z4106/1z68/1z210/4z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0079 : QuadLayer := (.leaf (sunMask% ["2z791/1z2546/4z4994/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0080 : QuadLayer := (.node layer5_3Part0078 layer5_3Part0079)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0081 : QuadLayer := (.leaf (sunMask% ["2z4988/1z2546/1z4785/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0082 : QuadLayer := (.leaf (sunMask% ["1z6535/1z50/1z275/1z678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0083 : QuadLayer := (.node layer5_3Part0081 layer5_3Part0082)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0084 : QuadLayer := (.node layer5_3Part0080 layer5_3Part0083)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0085 : QuadLayer := (.leaf (sunMask% ["4z8720/2z16/8z1086/200000"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0086 : QuadLayer := (.leaf (sunMask%
    ["2z1052/4z3146/4z6683/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0087 : QuadLayer := (.node layer5_3Part0085 layer5_3Part0086)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0088 : QuadLayer := (.leaf (sunMask% ["4z1055/8z4080/1z5554/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0089 : QuadLayer := (.leaf (sunMask%
    ["4z8822/2z314/8z443/2z1109/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0090 : QuadLayer := (.node layer5_3Part0088 layer5_3Part0089)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0091 : QuadLayer := (.node layer5_3Part0087 layer5_3Part0090)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0092 : QuadLayer := (.node layer5_3Part0084 layer5_3Part0091)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0093 : QuadLayer := (.node layer5_3Part0077 layer5_3Part0092)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0094 : QuadLayer := (.leaf (sunMask%
    ["8z2249/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0095 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0096 : QuadLayer := (.node layer5_3Part0094 layer5_3Part0095)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0097 : QuadLayer := (.leaf (sunMask% ["4z2001/4z3309/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0098 : QuadLayer := (.leaf (sunMask%
    ["4z1465/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0099 : QuadLayer := (.node layer5_3Part0097 layer5_3Part0098)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0100 : QuadLayer := (.node layer5_3Part0096 layer5_3Part0099)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0101 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0102 : QuadLayer := (.leaf (sunMask% ["8z12492/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0103 : QuadLayer := (.node layer5_3Part0101 layer5_3Part0102)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0104 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0105 : QuadLayer := (.leaf (sunMask% ["4z7864/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0106 : QuadLayer := (.node layer5_3Part0104 layer5_3Part0105)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0107 : QuadLayer := (.node layer5_3Part0103 layer5_3Part0106)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0108 : QuadLayer := (.node layer5_3Part0100 layer5_3Part0107)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0109 : QuadLayer := (.leaf (sunMask% ["8z8858/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0110 : QuadLayer := (.leaf (sunMask%
    ["8z804/8z189/2z2638/8z2826/2z53/2z5977/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0111 : QuadLayer := (.node layer5_3Part0109 layer5_3Part0110)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0112 : QuadLayer := (.leaf (sunMask% ["2z5289/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0113 : QuadLayer := (.leaf (sunMask%
    ["2z158/1z47/2z3425/4z1608/2z965/2z5289/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0114 : QuadLayer := (.node layer5_3Part0112 layer5_3Part0113)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0115 : QuadLayer := (.node layer5_3Part0111 layer5_3Part0114)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0116 : QuadLayer := (.leaf (sunMask% ["8z6618/4z2216/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0117 : QuadLayer := (.leaf (sunMask% ["2z1140/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0118 : QuadLayer := (.node layer5_3Part0116 layer5_3Part0117)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0119 : QuadLayer := (.leaf (sunMask%
    ["4z3257/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0120 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0121 : QuadLayer := (.node layer5_3Part0119 layer5_3Part0120)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0122 : QuadLayer := (.node layer5_3Part0118 layer5_3Part0121)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0123 : QuadLayer := (.node layer5_3Part0115 layer5_3Part0122)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0124 : QuadLayer := (.node layer5_3Part0108 layer5_3Part0123)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0125 : QuadLayer := (.node layer5_3Part0093 layer5_3Part0124)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0126 : QuadLayer := (.node layer5_3Part0062 layer5_3Part0125)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0127 : QuadLayer := (.leaf (sunMask%
    ["8z8858/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0128 : QuadLayer := (.leaf (sunMask%
    ["8z2189/8z137/8z2678/4z2187/8z721/8z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0129 : QuadLayer := (.node layer5_3Part0127 layer5_3Part0128)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0130 : QuadLayer := (.leaf (sunMask% ["2z9265/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0131 : QuadLayer := (.leaf (sunMask% ["1z11338/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0132 : QuadLayer := (.node layer5_3Part0130 layer5_3Part0131)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0133 : QuadLayer := (.node layer5_3Part0129 layer5_3Part0132)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0134 : QuadLayer := (.leaf (sunMask%
    ["1z10237/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0135 : QuadLayer := (.leaf (sunMask% ["2z6031/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0136 : QuadLayer := (.node layer5_3Part0134 layer5_3Part0135)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0137 : QuadLayer := (.leaf (sunMask% ["2z5289/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0138 : QuadLayer := (.leaf (sunMask%
    ["1z137/1z4321/2z2389/8z1981/1z116/4z800/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0139 : QuadLayer := (.node layer5_3Part0137 layer5_3Part0138)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0140 : QuadLayer := (.node layer5_3Part0136 layer5_3Part0139)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0141 : QuadLayer := (.node layer5_3Part0133 layer5_3Part0140)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0142 : QuadLayer := (.leaf (sunMask% ["2z2566/4z1576/4z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0143 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0144 : QuadLayer := (.node layer5_3Part0142 layer5_3Part0143)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0145 : QuadLayer := (.leaf (sunMask%
    ["2z1898/802z11/108z8867/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0146 : QuadLayer := (.leaf (sunMask% ["4z2178/4z1576/4z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0147 : QuadLayer := (.node layer5_3Part0145 layer5_3Part0146)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0148 : QuadLayer := (.node layer5_3Part0144 layer5_3Part0147)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0149 : QuadLayer := (.leaf (sunMask% ["8z4570/4z4938/4z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0150 : QuadLayer := (.leaf (sunMask% ["8z4570/4z6023/4z1282/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0151 : QuadLayer := (.node layer5_3Part0149 layer5_3Part0150)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0152 : QuadLayer := (.leaf (sunMask%
    ["2z2175/8z275/8z1576/4z2148/8z2969/4z2187/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0153 : QuadLayer := (.leaf (sunMask%
    ["2z4028/4z4938/4z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0154 : QuadLayer := (.node layer5_3Part0152 layer5_3Part0153)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0155 : QuadLayer := (.node layer5_3Part0151 layer5_3Part0154)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0156 : QuadLayer := (.node layer5_3Part0148 layer5_3Part0155)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0157 : QuadLayer := (.node layer5_3Part0141 layer5_3Part0156)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0158 : QuadLayer := (.leaf (sunMask% ["2z6507/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0159 : QuadLayer := (.leaf (sunMask% ["4z8620/4z1282/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0160 : QuadLayer := (.node layer5_3Part0158 layer5_3Part0159)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0161 : QuadLayer := (.leaf (sunMask%
    ["2z509/8z1941/8z2375/2z6507/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0162 : QuadLayer := (.leaf (sunMask% ["2z11335/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0163 : QuadLayer := (.node layer5_3Part0161 layer5_3Part0162)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0164 : QuadLayer := (.node layer5_3Part0160 layer5_3Part0163)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0165 : QuadLayer := (.leaf (sunMask% ["8z7932/4z3944/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0166 : QuadLayer := (.leaf (sunMask% ["8z7932/4z3944/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0167 : QuadLayer := (.node layer5_3Part0165 layer5_3Part0166)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0168 : QuadLayer := (.leaf (sunMask%
    ["8z8883/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0169 : QuadLayer := (.leaf (sunMask% ["2z1976/4z3944/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0170 : QuadLayer := (.node layer5_3Part0168 layer5_3Part0169)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0171 : QuadLayer := (.node layer5_3Part0167 layer5_3Part0170)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0172 : QuadLayer := (.node layer5_3Part0164 layer5_3Part0171)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0173 : QuadLayer := (.leaf (sunMask%
    ["2z6507/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0174 : QuadLayer := (.leaf (sunMask% ["1z2353/8z3736/2z5117/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0175 : QuadLayer := (.node layer5_3Part0173 layer5_3Part0174)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0176 : QuadLayer := (.leaf (sunMask%
    ["2z1381/4z1429/8z482/8z1892/2z4454/8z2052/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0177 : QuadLayer := (.leaf (sunMask% ["2z5921/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0178 : QuadLayer := (.node layer5_3Part0176 layer5_3Part0177)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0179 : QuadLayer := (.node layer5_3Part0175 layer5_3Part0178)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0180 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0181 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0182 : QuadLayer := (.node layer5_3Part0180 layer5_3Part0181)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0183 : QuadLayer := (.leaf (sunMask% ["8z5794/2z3088/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0184 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0185 : QuadLayer := (.node layer5_3Part0183 layer5_3Part0184)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0186 : QuadLayer := (.node layer5_3Part0182 layer5_3Part0185)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0187 : QuadLayer := (.node layer5_3Part0179 layer5_3Part0186)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0188 : QuadLayer := (.node layer5_3Part0172 layer5_3Part0187)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0189 : QuadLayer := (.node layer5_3Part0157 layer5_3Part0188)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0190 : QuadLayer := (.leaf (sunMask%
    ["8z731/1z2060/2z5277/108z4499/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0191 : QuadLayer := (.leaf (sunMask% ["8z13/1z12645/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0192 : QuadLayer := (.node layer5_3Part0190 layer5_3Part0191)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0193 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0194 : QuadLayer := (.leaf (sunMask%
    ["2z4175/8z2106/4z3271/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0195 : QuadLayer := (.node layer5_3Part0193 layer5_3Part0194)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0196 : QuadLayer := (.node layer5_3Part0192 layer5_3Part0195)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0197 : QuadLayer := (.leaf (sunMask% ["4z4163/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0198 : QuadLayer := (.leaf (sunMask%
    ["8z5230/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0199 : QuadLayer := (.node layer5_3Part0197 layer5_3Part0198)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0200 : QuadLayer := (.leaf (sunMask% ["4z2186/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0201 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0202 : QuadLayer := (.node layer5_3Part0200 layer5_3Part0201)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0203 : QuadLayer := (.node layer5_3Part0199 layer5_3Part0202)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0204 : QuadLayer := (.node layer5_3Part0196 layer5_3Part0203)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0205 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0206 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0207 : QuadLayer := (.node layer5_3Part0205 layer5_3Part0206)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0208 : QuadLayer := (.leaf (sunMask% ["2z1205/2z8289/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0209 : QuadLayer := (.leaf (sunMask%
    ["1z840/2z34/2z3612/1z1975/2z3965/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0210 : QuadLayer := (.node layer5_3Part0208 layer5_3Part0209)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0211 : QuadLayer := (.node layer5_3Part0207 layer5_3Part0210)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0212 : QuadLayer := (.leaf (sunMask%
    ["4z4163/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0213 : QuadLayer := (.leaf (sunMask% ["2z7780/8z1453/8z522/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0214 : QuadLayer := (.node layer5_3Part0212 layer5_3Part0213)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0215 : QuadLayer := (.leaf (sunMask%
    ["2z3462/4z2186/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0216 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0217 : QuadLayer := (.node layer5_3Part0215 layer5_3Part0216)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0218 : QuadLayer := (.node layer5_3Part0214 layer5_3Part0217)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0219 : QuadLayer := (.node layer5_3Part0211 layer5_3Part0218)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0220 : QuadLayer := (.node layer5_3Part0204 layer5_3Part0219)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0221 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0222 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0223 : QuadLayer := (.node layer5_3Part0221 layer5_3Part0222)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0224 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0225 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0226 : QuadLayer := (.node layer5_3Part0224 layer5_3Part0225)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0227 : QuadLayer := (.node layer5_3Part0223 layer5_3Part0226)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0228 : QuadLayer := (.leaf (sunMask%
    ["1z6881/8z1676/4z3959/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0229 : QuadLayer := (.leaf (sunMask% ["2z2888/2z1031/2z8725/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0230 : QuadLayer := (.node layer5_3Part0228 layer5_3Part0229)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0231 : QuadLayer := (.leaf (sunMask% ["4z942/1z9562/8z1019/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0232 : QuadLayer := (.leaf (sunMask% ["1z731/2z1674/4z3534/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0233 : QuadLayer := (.node layer5_3Part0231 layer5_3Part0232)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0234 : QuadLayer := (.node layer5_3Part0230 layer5_3Part0233)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0235 : QuadLayer := (.node layer5_3Part0227 layer5_3Part0234)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0236 : QuadLayer := (.leaf (sunMask% ["2z714/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0237 : QuadLayer := (.leaf (sunMask% ["1z11054/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0238 : QuadLayer := (.node layer5_3Part0236 layer5_3Part0237)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0239 : QuadLayer := (.leaf (sunMask%
    ["1z95/12z7171/4z2141/1z2188/1z859/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0240 : QuadLayer := (.leaf (sunMask%
    ["4z3723/2z919/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0241 : QuadLayer := (.node layer5_3Part0239 layer5_3Part0240)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0242 : QuadLayer := (.node layer5_3Part0238 layer5_3Part0241)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0243 : QuadLayer := (.leaf (sunMask% ["2z714/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0244 : QuadLayer := (.leaf (sunMask%
    ["2z3110/8z116/1z18/4z3173/4z2185/1z1508/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0245 : QuadLayer := (.node layer5_3Part0243 layer5_3Part0244)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0246 : QuadLayer := (.leaf (sunMask%
    ["8z7635/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0247 : QuadLayer := (.leaf (sunMask% ["2z9250/8z317/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0248 : QuadLayer := (.node layer5_3Part0246 layer5_3Part0247)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0249 : QuadLayer := (.node layer5_3Part0245 layer5_3Part0248)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0250 : QuadLayer := (.node layer5_3Part0242 layer5_3Part0249)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0251 : QuadLayer := (.node layer5_3Part0235 layer5_3Part0250)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0252 : QuadLayer := (.node layer5_3Part0220 layer5_3Part0251)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0253 : QuadLayer := (.node layer5_3Part0189 layer5_3Part0252)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0254 : QuadLayer := (.node layer5_3Part0126 layer5_3Part0253)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0255 : QuadLayer := (.leaf (sunMask% ["2z12503/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0256 : QuadLayer := (.leaf (sunMask% ["2z10115/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0257 : QuadLayer := (.node layer5_3Part0255 layer5_3Part0256)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0258 : QuadLayer := (.leaf (sunMask%
    ["2z2722/2z2097/8z6775/1z859/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0259 : QuadLayer := (.leaf (sunMask%
    ["2z381/2z130/8z8700/2z901/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0260 : QuadLayer := (.node layer5_3Part0258 layer5_3Part0259)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0261 : QuadLayer := (.node layer5_3Part0257 layer5_3Part0260)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0262 : QuadLayer := (.leaf (sunMask% ["2z6966/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0263 : QuadLayer := (.leaf (sunMask%
    ["1z4064/2z1883/2z3596/1z1508/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0264 : QuadLayer := (.node layer5_3Part0262 layer5_3Part0263)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0265 : QuadLayer := (.leaf (sunMask% ["4z5190/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0266 : QuadLayer := (.leaf (sunMask% ["4z84/2z70/8z3102/2z1931/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0267 : QuadLayer := (.node layer5_3Part0265 layer5_3Part0266)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0268 : QuadLayer := (.node layer5_3Part0264 layer5_3Part0267)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0269 : QuadLayer := (.node layer5_3Part0261 layer5_3Part0268)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0270 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0271 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0272 : QuadLayer := (.node layer5_3Part0270 layer5_3Part0271)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0273 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0274 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0275 : QuadLayer := (.node layer5_3Part0273 layer5_3Part0274)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0276 : QuadLayer := (.node layer5_3Part0272 layer5_3Part0275)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0277 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0278 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0279 : QuadLayer := (.node layer5_3Part0277 layer5_3Part0278)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0280 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0281 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0282 : QuadLayer := (.node layer5_3Part0280 layer5_3Part0281)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0283 : QuadLayer := (.node layer5_3Part0279 layer5_3Part0282)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0284 : QuadLayer := (.node layer5_3Part0276 layer5_3Part0283)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0285 : QuadLayer := (.node layer5_3Part0269 layer5_3Part0284)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0286 : QuadLayer := (.leaf (sunMask%
    ["4z2630/4z14/4z348/1z337/2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0287 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0288 : QuadLayer := (.node layer5_3Part0286 layer5_3Part0287)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0289 : QuadLayer := (.leaf (sunMask%
    ["4z6876/1z267/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0290 : QuadLayer := (.leaf (sunMask% ["8z2469/2z1288/2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0291 : QuadLayer := (.node layer5_3Part0289 layer5_3Part0290)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0292 : QuadLayer := (.node layer5_3Part0288 layer5_3Part0291)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0293 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0294 : QuadLayer := (.leaf (sunMask%
    ["2z579/2z1924/4z776/4z8384/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0295 : QuadLayer := (.node layer5_3Part0293 layer5_3Part0294)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0296 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0297 : QuadLayer := (.leaf (sunMask%
    ["4z2888/1z806/2z364/2z5100/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0298 : QuadLayer := (.node layer5_3Part0296 layer5_3Part0297)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0299 : QuadLayer := (.node layer5_3Part0295 layer5_3Part0298)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0300 : QuadLayer := (.node layer5_3Part0292 layer5_3Part0299)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0301 : QuadLayer := (.leaf (sunMask% ["2z1398/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0302 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0303 : QuadLayer := (.node layer5_3Part0301 layer5_3Part0302)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0304 : QuadLayer := (.leaf (sunMask% ["1z267/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0305 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0306 : QuadLayer := (.node layer5_3Part0304 layer5_3Part0305)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0307 : QuadLayer := (.node layer5_3Part0303 layer5_3Part0306)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0308 : QuadLayer := (.leaf (sunMask% ["8z9102/2z1398/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0309 : QuadLayer := (.leaf (sunMask% ["8z3569/4z5456/8z2927/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0310 : QuadLayer := (.node layer5_3Part0308 layer5_3Part0309)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0311 : QuadLayer := (.leaf (sunMask%
    ["8z7435/20000000001z127/8z198/1z2728/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0312 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0313 : QuadLayer := (.node layer5_3Part0311 layer5_3Part0312)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0314 : QuadLayer := (.node layer5_3Part0310 layer5_3Part0313)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0315 : QuadLayer := (.node layer5_3Part0307 layer5_3Part0314)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0316 : QuadLayer := (.node layer5_3Part0300 layer5_3Part0315)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0317 : QuadLayer := (.node layer5_3Part0285 layer5_3Part0316)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0318 : QuadLayer := (.leaf (sunMask% ["4z3062/2z269/2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0319 : QuadLayer := (.leaf (sunMask% ["2z11666/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0320 : QuadLayer := (.node layer5_3Part0318 layer5_3Part0319)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0321 : QuadLayer := (.leaf (sunMask% ["4z7144/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0322 : QuadLayer := (.leaf (sunMask% ["2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0323 : QuadLayer := (.node layer5_3Part0321 layer5_3Part0322)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0324 : QuadLayer := (.node layer5_3Part0320 layer5_3Part0323)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0325 : QuadLayer := (.leaf (sunMask% ["8z10501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0326 : QuadLayer := (.leaf (sunMask% ["8z2927/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0327 : QuadLayer := (.node layer5_3Part0325 layer5_3Part0326)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0328 : QuadLayer := (.leaf (sunMask%
    ["8z7573/8z254/4z2672/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0329 : QuadLayer := (.leaf (sunMask% ["1z6272/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0330 : QuadLayer := (.node layer5_3Part0328 layer5_3Part0329)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0331 : QuadLayer := (.node layer5_3Part0327 layer5_3Part0330)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0332 : QuadLayer := (.node layer5_3Part0324 layer5_3Part0331)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0333 : QuadLayer := (.leaf (sunMask% ["4z8295/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0334 : QuadLayer := (.leaf (sunMask% ["8z1288/1z6867/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0335 : QuadLayer := (.node layer5_3Part0333 layer5_3Part0334)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0336 : QuadLayer := (.leaf (sunMask%
    ["8z5868/1z715/1z2414/1z1023/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0337 : QuadLayer := (.leaf (sunMask% ["4z4846/1z2712/1z4154/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0338 : QuadLayer := (.node layer5_3Part0336 layer5_3Part0337)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0339 : QuadLayer := (.node layer5_3Part0335 layer5_3Part0338)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0340 : QuadLayer := (.leaf (sunMask% ["8z1759/4z1191/8z7103/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0341 : QuadLayer := (.leaf (sunMask%
    ["2z1999/8z7960/4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0342 : QuadLayer := (.node layer5_3Part0340 layer5_3Part0341)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0343 : QuadLayer := (.leaf (sunMask%
    ["2z1505/8z2661/4z1006/4z1853/8z345/1z475/8z2109/4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0344 : QuadLayer := (.leaf (sunMask%
    ["1z8309/1z475/8z3678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0345 : QuadLayer := (.node layer5_3Part0343 layer5_3Part0344)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0346 : QuadLayer := (.node layer5_3Part0342 layer5_3Part0345)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0347 : QuadLayer := (.node layer5_3Part0339 layer5_3Part0346)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0348 : QuadLayer := (.node layer5_3Part0332 layer5_3Part0347)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0349 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0350 : QuadLayer := (.leaf (sunMask%
    ["4z10034/4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0351 : QuadLayer := (.node layer5_3Part0349 layer5_3Part0350)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0352 : QuadLayer := (.leaf (sunMask% ["4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0353 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0354 : QuadLayer := (.node layer5_3Part0352 layer5_3Part0353)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0355 : QuadLayer := (.node layer5_3Part0351 layer5_3Part0354)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0356 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0357 : QuadLayer := (.leaf (sunMask% ["8z8156/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0358 : QuadLayer := (.node layer5_3Part0356 layer5_3Part0357)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0359 : QuadLayer := (.leaf (sunMask% ["8z10227/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0360 : QuadLayer := (.leaf (sunMask% ["2z8539/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0361 : QuadLayer := (.node layer5_3Part0359 layer5_3Part0360)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0362 : QuadLayer := (.node layer5_3Part0358 layer5_3Part0361)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0363 : QuadLayer := (.node layer5_3Part0355 layer5_3Part0362)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0364 : QuadLayer := (.leaf (sunMask% ["1z6055/2z811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0365 : QuadLayer := (.leaf (sunMask% ["8z1230/4z11272/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0366 : QuadLayer := (.node layer5_3Part0364 layer5_3Part0365)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0367 : QuadLayer := (.leaf (sunMask% ["8z5097/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0368 : QuadLayer := (.leaf (sunMask%
    ["2z1671/1z6867/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0369 : QuadLayer := (.node layer5_3Part0367 layer5_3Part0368)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0370 : QuadLayer := (.node layer5_3Part0366 layer5_3Part0369)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0371 : QuadLayer := (.leaf (sunMask% ["8z6291/2z811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0372 : QuadLayer := (.leaf (sunMask%
    ["2z11529/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0373 : QuadLayer := (.node layer5_3Part0371 layer5_3Part0372)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0374 : QuadLayer := (.leaf (sunMask% ["8z96/2z7850/8z3678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0375 : QuadLayer := (.leaf (sunMask%
    ["8z3678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0376 : QuadLayer := (.node layer5_3Part0374 layer5_3Part0375)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0377 : QuadLayer := (.node layer5_3Part0373 layer5_3Part0376)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0378 : QuadLayer := (.node layer5_3Part0370 layer5_3Part0377)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0379 : QuadLayer := (.node layer5_3Part0363 layer5_3Part0378)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0380 : QuadLayer := (.node layer5_3Part0348 layer5_3Part0379)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0381 : QuadLayer := (.node layer5_3Part0317 layer5_3Part0380)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0382 : QuadLayer := (.leaf (sunMask%
    ["4z499/4z548/4z9133/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0383 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0384 : QuadLayer := (.node layer5_3Part0382 layer5_3Part0383)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0385 : QuadLayer := (.leaf (sunMask% ["8z264/4z984/1z8148/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0386 : QuadLayer := (.leaf (sunMask% ["4z5287/8z4394/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0387 : QuadLayer := (.node layer5_3Part0385 layer5_3Part0386)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0388 : QuadLayer := (.node layer5_3Part0384 layer5_3Part0387)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0389 : QuadLayer := (.leaf (sunMask%
    ["4z343/4z2932/1z2311/4004z1406/8z244/4z2782/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0390 : QuadLayer := (.leaf (sunMask% ["1z6428/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0391 : QuadLayer := (.node layer5_3Part0389 layer5_3Part0390)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0392 : QuadLayer := (.leaf (sunMask%
    ["8z2338/4z630/1z1990/cz492/1z69/8z3874/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0393 : QuadLayer := (.leaf (sunMask%
    ["4z9682/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0394 : QuadLayer := (.node layer5_3Part0392 layer5_3Part0393)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0395 : QuadLayer := (.node layer5_3Part0391 layer5_3Part0394)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0396 : QuadLayer := (.node layer5_3Part0388 layer5_3Part0395)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0397 : QuadLayer := (.leaf (sunMask% ["8z1374/2z56/8z12/8z1582/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0398 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0399 : QuadLayer := (.node layer5_3Part0397 layer5_3Part0398)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0400 : QuadLayer := (.leaf (sunMask% ["8z2291/8z1037/1z39/1z504/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0401 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0402 : QuadLayer := (.node layer5_3Part0400 layer5_3Part0401)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0403 : QuadLayer := (.node layer5_3Part0399 layer5_3Part0402)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0404 : QuadLayer := (.leaf (sunMask% ["2z3969/4z2383/1z6749/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0405 : QuadLayer := (.leaf (sunMask% ["1z2670/2z3757/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0406 : QuadLayer := (.node layer5_3Part0404 layer5_3Part0405)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0407 : QuadLayer := (.leaf (sunMask% ["4z2184/2z519/1z6428/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0408 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0409 : QuadLayer := (.node layer5_3Part0407 layer5_3Part0408)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0410 : QuadLayer := (.node layer5_3Part0406 layer5_3Part0409)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0411 : QuadLayer := (.node layer5_3Part0403 layer5_3Part0410)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0412 : QuadLayer := (.node layer5_3Part0396 layer5_3Part0411)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0413 : QuadLayer := (.leaf (sunMask% ["2z7854/8z1595/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0414 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0415 : QuadLayer := (.node layer5_3Part0413 layer5_3Part0414)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0416 : QuadLayer := (.leaf (sunMask%
    ["4z5296/2z7024/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0417 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0418 : QuadLayer := (.node layer5_3Part0416 layer5_3Part0417)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0419 : QuadLayer := (.node layer5_3Part0415 layer5_3Part0418)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0420 : QuadLayer := (.leaf (sunMask% ["8z2596/2z7362/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0421 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0422 : QuadLayer := (.node layer5_3Part0420 layer5_3Part0421)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0423 : QuadLayer := (.leaf (sunMask% ["4z6158/1z544/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0424 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0425 : QuadLayer := (.node layer5_3Part0423 layer5_3Part0424)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0426 : QuadLayer := (.node layer5_3Part0422 layer5_3Part0425)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0427 : QuadLayer := (.node layer5_3Part0419 layer5_3Part0426)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0428 : QuadLayer := (.leaf (sunMask% ["4z3501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0429 : QuadLayer := (.leaf (sunMask% ["1z704/1z5299/2z5881/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0430 : QuadLayer := (.node layer5_3Part0428 layer5_3Part0429)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0431 : QuadLayer := (.leaf (sunMask%
    ["4z11024/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0432 : QuadLayer := (.leaf (sunMask%
    ["4z564/4z245/4z7522/4z3501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0433 : QuadLayer := (.node layer5_3Part0431 layer5_3Part0432)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0434 : QuadLayer := (.node layer5_3Part0430 layer5_3Part0433)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0435 : QuadLayer := (.leaf (sunMask% ["1z4843/4z72/4z2050/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0436 : QuadLayer := (.leaf (sunMask%
    ["4z883/2z4195/4z379/4z4138/4z2709/2z558/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0437 : QuadLayer := (.node layer5_3Part0435 layer5_3Part0436)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0438 : QuadLayer := (.leaf (sunMask%
    ["2z376/1z4916/4z2050/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0439 : QuadLayer := (.leaf certificateQuadLayers5Mask665)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0440 : QuadLayer := (.node layer5_3Part0438 layer5_3Part0439)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0441 : QuadLayer := (.node layer5_3Part0437 layer5_3Part0440)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0442 : QuadLayer := (.node layer5_3Part0434 layer5_3Part0441)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0443 : QuadLayer := (.node layer5_3Part0427 layer5_3Part0442)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0444 : QuadLayer := (.node layer5_3Part0412 layer5_3Part0443)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0445 : QuadLayer := (.leaf (sunMask% ["2z5857/4z3501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0446 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0447 : QuadLayer := (.node layer5_3Part0445 layer5_3Part0446)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0448 : QuadLayer := (.leaf (sunMask%
    ["4z928/4z3647/8z2897/8z2667/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0449 : QuadLayer := (.leaf (sunMask%
    ["10002z2283/4z1228/4z4482/4z3501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0450 : QuadLayer := (.node layer5_3Part0448 layer5_3Part0449)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0451 : QuadLayer := (.node layer5_3Part0447 layer5_3Part0450)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0452 : QuadLayer := (.leaf (sunMask% ["2z9359/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0453 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0454 : QuadLayer := (.node layer5_3Part0452 layer5_3Part0453)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0455 : QuadLayer := (.leaf (sunMask%
    ["1z1295/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0456 : QuadLayer := (.leaf (sunMask% ["1z9512/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0457 : QuadLayer := (.node layer5_3Part0455 layer5_3Part0456)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0458 : QuadLayer := (.node layer5_3Part0454 layer5_3Part0457)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0459 : QuadLayer := (.node layer5_3Part0451 layer5_3Part0458)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0460 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0461 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0462 : QuadLayer := (.node layer5_3Part0460 layer5_3Part0461)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0463 : QuadLayer := (.leaf (sunMask% ["1z9604/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0464 : QuadLayer := (.leaf (sunMask% ["1z9512/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0465 : QuadLayer := (.node layer5_3Part0463 layer5_3Part0464)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0466 : QuadLayer := (.node layer5_3Part0462 layer5_3Part0465)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0467 : QuadLayer := (.leaf (sunMask% ["1z4916/4z2050/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0468 : QuadLayer := (.leaf (sunMask%
    ["1z1859/4z1913/4z5313/2z2093/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0469 : QuadLayer := (.node layer5_3Part0467 layer5_3Part0468)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0470 : QuadLayer := (.leaf (sunMask%
    ["8z108/4z881/4z928/4z2245/1z4916/4z2050/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0471 : QuadLayer := (.leaf (sunMask%
    ["4z1810/4z9213/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0472 : QuadLayer := (.node layer5_3Part0470 layer5_3Part0471)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0473 : QuadLayer := (.node layer5_3Part0469 layer5_3Part0472)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0474 : QuadLayer := (.node layer5_3Part0466 layer5_3Part0473)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0475 : QuadLayer := (.node layer5_3Part0459 layer5_3Part0474)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0476 : QuadLayer := (.leaf (sunMask% ["2z12256/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0477 : QuadLayer := (.leaf (sunMask%
    ["2z723/1z551/1000008z4271/1z6702/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0478 : QuadLayer := (.node layer5_3Part0476 layer5_3Part0477)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0479 : QuadLayer := (.leaf (sunMask%
    ["2z745/1z258/az9773/4z947/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0480 : QuadLayer := (.leaf (sunMask% ["4z12016/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0481 : QuadLayer := (.node layer5_3Part0479 layer5_3Part0480)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0482 : QuadLayer := (.node layer5_3Part0478 layer5_3Part0481)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0483 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0484 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0485 : QuadLayer := (.node layer5_3Part0483 layer5_3Part0484)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0486 : QuadLayer := (.leaf (sunMask% ["8z10721/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0487 : QuadLayer := (.leaf (sunMask% ["8z4456/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0488 : QuadLayer := (.node layer5_3Part0486 layer5_3Part0487)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0489 : QuadLayer := (.node layer5_3Part0485 layer5_3Part0488)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0490 : QuadLayer := (.node layer5_3Part0482 layer5_3Part0489)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0491 : QuadLayer := (.leaf (sunMask% ["2z1385/8z3247/1z7622/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0492 : QuadLayer := (.leaf (sunMask%
    ["2z4633/1z3607/4z4014/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0493 : QuadLayer := (.node layer5_3Part0491 layer5_3Part0492)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0494 : QuadLayer := (.leaf (sunMask% ["1z5399/1z3607/4z4014/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0495 : QuadLayer := (.leaf (sunMask%
    ["8z1005/1z2241/1z6088/4z413/4z1119/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0496 : QuadLayer := (.node layer5_3Part0494 layer5_3Part0495)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0497 : QuadLayer := (.node layer5_3Part0493 layer5_3Part0496)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0498 : QuadLayer := (.leaf (sunMask%
    ["8z1510/4z1499/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0499 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0500 : QuadLayer := (.node layer5_3Part0498 layer5_3Part0499)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0501 : QuadLayer := (.leaf (sunMask% ["2z1081/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0502 : QuadLayer := (.leaf (sunMask%
    ["8z3693/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0503 : QuadLayer := (.node layer5_3Part0501 layer5_3Part0502)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0504 : QuadLayer := (.node layer5_3Part0500 layer5_3Part0503)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0505 : QuadLayer := (.node layer5_3Part0497 layer5_3Part0504)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0506 : QuadLayer := (.node layer5_3Part0490 layer5_3Part0505)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0507 : QuadLayer := (.node layer5_3Part0475 layer5_3Part0506)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0508 : QuadLayer := (.node layer5_3Part0444 layer5_3Part0507)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0509 : QuadLayer := (.node layer5_3Part0381 layer5_3Part0508)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0510 : QuadLayer := (.node layer5_3Part0254 layer5_3Part0509)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0511 : QuadLayer := (.leaf (sunMask% ["2z6794/8z3010/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0512 : QuadLayer := (.leaf (sunMask% ["4z1740/1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0513 : QuadLayer := (.node layer5_3Part0511 layer5_3Part0512)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0514 : QuadLayer := (.leaf (sunMask%
    ["4z325/1z1414/1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0515 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0516 : QuadLayer := (.node layer5_3Part0514 layer5_3Part0515)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0517 : QuadLayer := (.node layer5_3Part0513 layer5_3Part0516)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0518 : QuadLayer := (.leaf (sunMask% ["8z10870/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0519 : QuadLayer := (.leaf (sunMask% ["1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0520 : QuadLayer := (.node layer5_3Part0518 layer5_3Part0519)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0521 : QuadLayer := (.leaf (sunMask%
    ["1z1295/2z2727/1z68/1z68/1z238/1z5174/1z1172/1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0522 : QuadLayer := (.leaf (sunMask%
    ["1z404/8z1871/1z4541/8z762/8z3693/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0523 : QuadLayer := (.node layer5_3Part0521 layer5_3Part0522)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0524 : QuadLayer := (.node layer5_3Part0520 layer5_3Part0523)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0525 : QuadLayer := (.node layer5_3Part0517 layer5_3Part0524)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0526 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0527 : QuadLayer := (.leaf (sunMask%
    ["8z1006/1z2258/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0528 : QuadLayer := (.node layer5_3Part0526 layer5_3Part0527)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0529 : QuadLayer := (.leaf (sunMask% ["4z12625/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0530 : QuadLayer := (.leaf (sunMask%
    ["8z11704/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0531 : QuadLayer := (.node layer5_3Part0529 layer5_3Part0530)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0532 : QuadLayer := (.node layer5_3Part0528 layer5_3Part0531)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0533 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0534 : QuadLayer := (.leaf (sunMask% ["2z7039/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0535 : QuadLayer := (.node layer5_3Part0533 layer5_3Part0534)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0536 : QuadLayer := (.leaf (sunMask% ["1z513/2z2025/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0537 : QuadLayer := (.leaf (sunMask% ["1z8200/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0538 : QuadLayer := (.node layer5_3Part0536 layer5_3Part0537)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0539 : QuadLayer := (.node layer5_3Part0535 layer5_3Part0538)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0540 : QuadLayer := (.node layer5_3Part0532 layer5_3Part0539)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0541 : QuadLayer := (.node layer5_3Part0525 layer5_3Part0540)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0542 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0543 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0544 : QuadLayer := (.node layer5_3Part0542 layer5_3Part0543)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0545 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0546 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0547 : QuadLayer := (.node layer5_3Part0545 layer5_3Part0546)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0548 : QuadLayer := (.node layer5_3Part0544 layer5_3Part0547)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0549 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0550 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0551 : QuadLayer := (.node layer5_3Part0549 layer5_3Part0550)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0552 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0553 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0554 : QuadLayer := (.node layer5_3Part0552 layer5_3Part0553)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0555 : QuadLayer := (.node layer5_3Part0551 layer5_3Part0554)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0556 : QuadLayer := (.node layer5_3Part0548 layer5_3Part0555)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0557 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0558 : QuadLayer := (.leaf (sunMask%
    ["1z3596/2z9208/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0559 : QuadLayer := (.node layer5_3Part0557 layer5_3Part0558)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0560 : QuadLayer := (.leaf (sunMask% ["1z3596/2z1002/4z8205/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0561 : QuadLayer := (.leaf (sunMask%
    ["1z8402/8z1852/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0562 : QuadLayer := (.node layer5_3Part0560 layer5_3Part0561)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0563 : QuadLayer := (.node layer5_3Part0559 layer5_3Part0562)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0564 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0565 : QuadLayer := (.leaf (sunMask%
    ["1z1100/2z2495/2z9208/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0566 : QuadLayer := (.node layer5_3Part0564 layer5_3Part0565)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0567 : QuadLayer := (.leaf (sunMask% ["1z3596/2z9208/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0568 : QuadLayer := (.leaf (sunMask%
    ["1z8402/8z1852/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0569 : QuadLayer := (.node layer5_3Part0567 layer5_3Part0568)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0570 : QuadLayer := (.node layer5_3Part0566 layer5_3Part0569)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0571 : QuadLayer := (.node layer5_3Part0563 layer5_3Part0570)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0572 : QuadLayer := (.node layer5_3Part0556 layer5_3Part0571)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0573 : QuadLayer := (.node layer5_3Part0541 layer5_3Part0572)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0575 : QuadLayer := (.node layer5_3Part0573 layer5_3Part0574)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0577 : QuadLayer := (.node layer5_3Part0575 layer5_3Part0576)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0579 : QuadLayer := (.node layer5_3Part0577 layer5_3Part0578)
/-- Generated certificate helper. -/
noncomputable def layer5_3Part0580 : QuadLayer := (.node layer5_3Part0510 layer5_3Part0579)

/-- Generated certificate root. -/
noncomputable def L3 : QuadLayer := layer5_3Part0580

end Sun273568.Quad.Prune5
