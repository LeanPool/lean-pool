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
noncomputable def layer5_3_part_0000 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0001 : QuadLayer := (.leaf (sunMask%
    ["8z10332/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0002 : QuadLayer := (.node layer5_3_part_0000 layer5_3_part_0001)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0003 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0004 : QuadLayer := (.leaf (sunMask% ["8z10332/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0005 : QuadLayer := (.node layer5_3_part_0003 layer5_3_part_0004)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0006 : QuadLayer := (.node layer5_3_part_0002 layer5_3_part_0005)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0007 : QuadLayer := (.leaf (sunMask% ["4z11585/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0008 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0009 : QuadLayer := (.node layer5_3_part_0007 layer5_3_part_0008)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0010 : QuadLayer := (.leaf (sunMask% ["4z2818/2z8766/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0011 : QuadLayer := (.leaf (sunMask% ["2z4708/2z4057/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0012 : QuadLayer := (.node layer5_3_part_0010 layer5_3_part_0011)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0013 : QuadLayer := (.node layer5_3_part_0009 layer5_3_part_0012)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0014 : QuadLayer := (.node layer5_3_part_0006 layer5_3_part_0013)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0015 : QuadLayer := (.leaf (sunMask% ["1z9552/2z2248/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0016 : QuadLayer := (.leaf (sunMask% ["1z1468/8z10332/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0017 : QuadLayer := (.node layer5_3_part_0015 layer5_3_part_0016)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0018 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0019 : QuadLayer := (.leaf (sunMask% ["8z10332/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0020 : QuadLayer := (.node layer5_3_part_0018 layer5_3_part_0019)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0021 : QuadLayer := (.node layer5_3_part_0017 layer5_3_part_0020)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0022 : QuadLayer := (.leaf (sunMask% ["4z11585/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0023 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0024 : QuadLayer := (.node layer5_3_part_0022 layer5_3_part_0023)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0025 : QuadLayer := (.leaf (sunMask%
    ["4z11585/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0026 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0027 : QuadLayer := (.node layer5_3_part_0025 layer5_3_part_0026)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0028 : QuadLayer := (.node layer5_3_part_0024 layer5_3_part_0027)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0029 : QuadLayer := (.node layer5_3_part_0021 layer5_3_part_0028)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0030 : QuadLayer := (.node layer5_3_part_0014 layer5_3_part_0029)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0031 : QuadLayer := (.leaf (sunMask%
    ["1z3736/2z6933/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0032 : QuadLayer := (.leaf (sunMask% ["1z3736/2z6933/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0033 : QuadLayer := (.node layer5_3_part_0031 layer5_3_part_0032)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0034 : QuadLayer := (.leaf (sunMask% ["2z3623/2z4011/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0035 : QuadLayer := (.leaf (sunMask% ["2z3623/2z4011/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0036 : QuadLayer := (.node layer5_3_part_0034 layer5_3_part_0035)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0037 : QuadLayer := (.node layer5_3_part_0033 layer5_3_part_0036)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0038 : QuadLayer := (.leaf (sunMask% ["2z1406/8z4408/2z2248/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0039 : QuadLayer := (.leaf (sunMask%
    ["2z37/2z302/9z7761/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0040 : QuadLayer := (.node layer5_3_part_0038 layer5_3_part_0039)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0041 : QuadLayer := (.leaf (sunMask% ["2z2959/2z520/12z4620/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0042 : QuadLayer := (.leaf (sunMask% ["2z443/2z1084/2z4057/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0043 : QuadLayer := (.node layer5_3_part_0041 layer5_3_part_0042)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0044 : QuadLayer := (.node layer5_3_part_0040 layer5_3_part_0043)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0045 : QuadLayer := (.node layer5_3_part_0037 layer5_3_part_0044)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0046 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0047 : QuadLayer := (.leaf (sunMask%
    ["1z2710/1z5970/2z1570/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0048 : QuadLayer := (.node layer5_3_part_0046 layer5_3_part_0047)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0049 : QuadLayer := (.leaf (sunMask% ["8z42/9z1748/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0050 : QuadLayer := (.leaf (sunMask%
    ["1z1778/1z2710/1z7541/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0051 : QuadLayer := (.node layer5_3_part_0049 layer5_3_part_0050)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0052 : QuadLayer := (.node layer5_3_part_0048 layer5_3_part_0051)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0053 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0054 : QuadLayer := (.leaf (sunMask%
    ["2z14/2z33/8z770/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0055 : QuadLayer := (.node layer5_3_part_0053 layer5_3_part_0054)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0056 : QuadLayer := (.leaf (sunMask% ["4z438/1z9281/1z970/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0057 : QuadLayer := (.leaf (sunMask%
    ["4z438/1z3536/1z6715/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0058 : QuadLayer := (.node layer5_3_part_0056 layer5_3_part_0057)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0059 : QuadLayer := (.node layer5_3_part_0055 layer5_3_part_0058)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0060 : QuadLayer := (.node layer5_3_part_0052 layer5_3_part_0059)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0061 : QuadLayer := (.node layer5_3_part_0045 layer5_3_part_0060)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0062 : QuadLayer := (.node layer5_3_part_0030 layer5_3_part_0061)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0063 : QuadLayer := (.leaf (sunMask%
    ["4z1813/4z4353/1z5476/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0064 : QuadLayer := (.leaf (sunMask% ["4z1813/4z9480/1z349/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0065 : QuadLayer := (.node layer5_3_part_0063 layer5_3_part_0064)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0066 : QuadLayer := (.leaf (sunMask% ["8z12/2z25/2z1183/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0067 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0068 : QuadLayer := (.node layer5_3_part_0066 layer5_3_part_0067)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0069 : QuadLayer := (.node layer5_3_part_0065 layer5_3_part_0068)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0070 : QuadLayer := (.leaf (sunMask%
    ["4z3065/1z3792/1z4785/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0071 : QuadLayer := (.leaf (sunMask% ["2z11/12z227/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0072 : QuadLayer := (.node layer5_3_part_0070 layer5_3_part_0071)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0073 : QuadLayer := (.leaf (sunMask%
    ["4z6858/1z3697/2z1087/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0074 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0075 : QuadLayer := (.node layer5_3_part_0073 layer5_3_part_0074)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0076 : QuadLayer := (.node layer5_3_part_0072 layer5_3_part_0075)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0077 : QuadLayer := (.node layer5_3_part_0069 layer5_3_part_0076)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0078 : QuadLayer := (.leaf (sunMask%
    ["1z4106/1z68/1z210/4z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0079 : QuadLayer := (.leaf (sunMask% ["2z791/1z2546/4z4994/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0080 : QuadLayer := (.node layer5_3_part_0078 layer5_3_part_0079)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0081 : QuadLayer := (.leaf (sunMask% ["2z4988/1z2546/1z4785/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0082 : QuadLayer := (.leaf (sunMask% ["1z6535/1z50/1z275/1z678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0083 : QuadLayer := (.node layer5_3_part_0081 layer5_3_part_0082)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0084 : QuadLayer := (.node layer5_3_part_0080 layer5_3_part_0083)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0085 : QuadLayer := (.leaf (sunMask% ["4z8720/2z16/8z1086/200000"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0086 : QuadLayer := (.leaf (sunMask%
    ["2z1052/4z3146/4z6683/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0087 : QuadLayer := (.node layer5_3_part_0085 layer5_3_part_0086)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0088 : QuadLayer := (.leaf (sunMask% ["4z1055/8z4080/1z5554/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0089 : QuadLayer := (.leaf (sunMask%
    ["4z8822/2z314/8z443/2z1109/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0090 : QuadLayer := (.node layer5_3_part_0088 layer5_3_part_0089)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0091 : QuadLayer := (.node layer5_3_part_0087 layer5_3_part_0090)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0092 : QuadLayer := (.node layer5_3_part_0084 layer5_3_part_0091)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0093 : QuadLayer := (.node layer5_3_part_0077 layer5_3_part_0092)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0094 : QuadLayer := (.leaf (sunMask%
    ["8z2249/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0095 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0096 : QuadLayer := (.node layer5_3_part_0094 layer5_3_part_0095)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0097 : QuadLayer := (.leaf (sunMask% ["4z2001/4z3309/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0098 : QuadLayer := (.leaf (sunMask%
    ["4z1465/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0099 : QuadLayer := (.node layer5_3_part_0097 layer5_3_part_0098)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0100 : QuadLayer := (.node layer5_3_part_0096 layer5_3_part_0099)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0101 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0102 : QuadLayer := (.leaf (sunMask% ["8z12492/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0103 : QuadLayer := (.node layer5_3_part_0101 layer5_3_part_0102)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0104 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0105 : QuadLayer := (.leaf (sunMask% ["4z7864/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0106 : QuadLayer := (.node layer5_3_part_0104 layer5_3_part_0105)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0107 : QuadLayer := (.node layer5_3_part_0103 layer5_3_part_0106)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0108 : QuadLayer := (.node layer5_3_part_0100 layer5_3_part_0107)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0109 : QuadLayer := (.leaf (sunMask% ["8z8858/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0110 : QuadLayer := (.leaf (sunMask%
    ["8z804/8z189/2z2638/8z2826/2z53/2z5977/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0111 : QuadLayer := (.node layer5_3_part_0109 layer5_3_part_0110)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0112 : QuadLayer := (.leaf (sunMask% ["2z5289/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0113 : QuadLayer := (.leaf (sunMask%
    ["2z158/1z47/2z3425/4z1608/2z965/2z5289/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0114 : QuadLayer := (.node layer5_3_part_0112 layer5_3_part_0113)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0115 : QuadLayer := (.node layer5_3_part_0111 layer5_3_part_0114)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0116 : QuadLayer := (.leaf (sunMask% ["8z6618/4z2216/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0117 : QuadLayer := (.leaf (sunMask% ["2z1140/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0118 : QuadLayer := (.node layer5_3_part_0116 layer5_3_part_0117)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0119 : QuadLayer := (.leaf (sunMask%
    ["4z3257/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0120 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0121 : QuadLayer := (.node layer5_3_part_0119 layer5_3_part_0120)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0122 : QuadLayer := (.node layer5_3_part_0118 layer5_3_part_0121)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0123 : QuadLayer := (.node layer5_3_part_0115 layer5_3_part_0122)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0124 : QuadLayer := (.node layer5_3_part_0108 layer5_3_part_0123)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0125 : QuadLayer := (.node layer5_3_part_0093 layer5_3_part_0124)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0126 : QuadLayer := (.node layer5_3_part_0062 layer5_3_part_0125)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0127 : QuadLayer := (.leaf (sunMask%
    ["8z8858/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0128 : QuadLayer := (.leaf (sunMask%
    ["8z2189/8z137/8z2678/4z2187/8z721/8z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0129 : QuadLayer := (.node layer5_3_part_0127 layer5_3_part_0128)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0130 : QuadLayer := (.leaf (sunMask% ["2z9265/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0131 : QuadLayer := (.leaf (sunMask% ["1z11338/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0132 : QuadLayer := (.node layer5_3_part_0130 layer5_3_part_0131)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0133 : QuadLayer := (.node layer5_3_part_0129 layer5_3_part_0132)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0134 : QuadLayer := (.leaf (sunMask%
    ["1z10237/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0135 : QuadLayer := (.leaf (sunMask% ["2z6031/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0136 : QuadLayer := (.node layer5_3_part_0134 layer5_3_part_0135)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0137 : QuadLayer := (.leaf (sunMask% ["2z5289/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0138 : QuadLayer := (.leaf (sunMask%
    ["1z137/1z4321/2z2389/8z1981/1z116/4z800/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0139 : QuadLayer := (.node layer5_3_part_0137 layer5_3_part_0138)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0140 : QuadLayer := (.node layer5_3_part_0136 layer5_3_part_0139)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0141 : QuadLayer := (.node layer5_3_part_0133 layer5_3_part_0140)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0142 : QuadLayer := (.leaf (sunMask% ["2z2566/4z1576/4z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0143 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0144 : QuadLayer := (.node layer5_3_part_0142 layer5_3_part_0143)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0145 : QuadLayer := (.leaf (sunMask%
    ["2z1898/802z11/108z8867/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0146 : QuadLayer := (.leaf (sunMask% ["4z2178/4z1576/4z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0147 : QuadLayer := (.node layer5_3_part_0145 layer5_3_part_0146)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0148 : QuadLayer := (.node layer5_3_part_0144 layer5_3_part_0147)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0149 : QuadLayer := (.leaf (sunMask% ["8z4570/4z4938/4z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0150 : QuadLayer := (.leaf (sunMask% ["8z4570/4z6023/4z1282/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0151 : QuadLayer := (.node layer5_3_part_0149 layer5_3_part_0150)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0152 : QuadLayer := (.leaf (sunMask%
    ["2z2175/8z275/8z1576/4z2148/8z2969/4z2187/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0153 : QuadLayer := (.leaf (sunMask%
    ["2z4028/4z4938/4z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0154 : QuadLayer := (.node layer5_3_part_0152 layer5_3_part_0153)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0155 : QuadLayer := (.node layer5_3_part_0151 layer5_3_part_0154)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0156 : QuadLayer := (.node layer5_3_part_0148 layer5_3_part_0155)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0157 : QuadLayer := (.node layer5_3_part_0141 layer5_3_part_0156)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0158 : QuadLayer := (.leaf (sunMask% ["2z6507/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0159 : QuadLayer := (.leaf (sunMask% ["4z8620/4z1282/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0160 : QuadLayer := (.node layer5_3_part_0158 layer5_3_part_0159)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0161 : QuadLayer := (.leaf (sunMask%
    ["2z509/8z1941/8z2375/2z6507/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0162 : QuadLayer := (.leaf (sunMask% ["2z11335/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0163 : QuadLayer := (.node layer5_3_part_0161 layer5_3_part_0162)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0164 : QuadLayer := (.node layer5_3_part_0160 layer5_3_part_0163)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0165 : QuadLayer := (.leaf (sunMask% ["8z7932/4z3944/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0166 : QuadLayer := (.leaf (sunMask% ["8z7932/4z3944/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0167 : QuadLayer := (.node layer5_3_part_0165 layer5_3_part_0166)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0168 : QuadLayer := (.leaf (sunMask%
    ["8z8883/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0169 : QuadLayer := (.leaf (sunMask% ["2z1976/4z3944/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0170 : QuadLayer := (.node layer5_3_part_0168 layer5_3_part_0169)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0171 : QuadLayer := (.node layer5_3_part_0167 layer5_3_part_0170)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0172 : QuadLayer := (.node layer5_3_part_0164 layer5_3_part_0171)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0173 : QuadLayer := (.leaf (sunMask%
    ["2z6507/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0174 : QuadLayer := (.leaf (sunMask% ["1z2353/8z3736/2z5117/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0175 : QuadLayer := (.node layer5_3_part_0173 layer5_3_part_0174)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0176 : QuadLayer := (.leaf (sunMask%
    ["2z1381/4z1429/8z482/8z1892/2z4454/8z2052/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0177 : QuadLayer := (.leaf (sunMask% ["2z5921/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0178 : QuadLayer := (.node layer5_3_part_0176 layer5_3_part_0177)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0179 : QuadLayer := (.node layer5_3_part_0175 layer5_3_part_0178)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0180 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0181 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0182 : QuadLayer := (.node layer5_3_part_0180 layer5_3_part_0181)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0183 : QuadLayer := (.leaf (sunMask% ["8z5794/2z3088/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0184 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0185 : QuadLayer := (.node layer5_3_part_0183 layer5_3_part_0184)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0186 : QuadLayer := (.node layer5_3_part_0182 layer5_3_part_0185)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0187 : QuadLayer := (.node layer5_3_part_0179 layer5_3_part_0186)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0188 : QuadLayer := (.node layer5_3_part_0172 layer5_3_part_0187)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0189 : QuadLayer := (.node layer5_3_part_0157 layer5_3_part_0188)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0190 : QuadLayer := (.leaf (sunMask%
    ["8z731/1z2060/2z5277/108z4499/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0191 : QuadLayer := (.leaf (sunMask% ["8z13/1z12645/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0192 : QuadLayer := (.node layer5_3_part_0190 layer5_3_part_0191)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0193 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0194 : QuadLayer := (.leaf (sunMask%
    ["2z4175/8z2106/4z3271/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0195 : QuadLayer := (.node layer5_3_part_0193 layer5_3_part_0194)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0196 : QuadLayer := (.node layer5_3_part_0192 layer5_3_part_0195)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0197 : QuadLayer := (.leaf (sunMask% ["4z4163/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0198 : QuadLayer := (.leaf (sunMask%
    ["8z5230/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0199 : QuadLayer := (.node layer5_3_part_0197 layer5_3_part_0198)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0200 : QuadLayer := (.leaf (sunMask% ["4z2186/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0201 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0202 : QuadLayer := (.node layer5_3_part_0200 layer5_3_part_0201)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0203 : QuadLayer := (.node layer5_3_part_0199 layer5_3_part_0202)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0204 : QuadLayer := (.node layer5_3_part_0196 layer5_3_part_0203)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0205 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0206 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0207 : QuadLayer := (.node layer5_3_part_0205 layer5_3_part_0206)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0208 : QuadLayer := (.leaf (sunMask% ["2z1205/2z8289/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0209 : QuadLayer := (.leaf (sunMask%
    ["1z840/2z34/2z3612/1z1975/2z3965/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0210 : QuadLayer := (.node layer5_3_part_0208 layer5_3_part_0209)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0211 : QuadLayer := (.node layer5_3_part_0207 layer5_3_part_0210)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0212 : QuadLayer := (.leaf (sunMask%
    ["4z4163/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0213 : QuadLayer := (.leaf (sunMask% ["2z7780/8z1453/8z522/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0214 : QuadLayer := (.node layer5_3_part_0212 layer5_3_part_0213)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0215 : QuadLayer := (.leaf (sunMask%
    ["2z3462/4z2186/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0216 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0217 : QuadLayer := (.node layer5_3_part_0215 layer5_3_part_0216)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0218 : QuadLayer := (.node layer5_3_part_0214 layer5_3_part_0217)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0219 : QuadLayer := (.node layer5_3_part_0211 layer5_3_part_0218)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0220 : QuadLayer := (.node layer5_3_part_0204 layer5_3_part_0219)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0221 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0222 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0223 : QuadLayer := (.node layer5_3_part_0221 layer5_3_part_0222)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0224 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0225 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0226 : QuadLayer := (.node layer5_3_part_0224 layer5_3_part_0225)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0227 : QuadLayer := (.node layer5_3_part_0223 layer5_3_part_0226)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0228 : QuadLayer := (.leaf (sunMask%
    ["1z6881/8z1676/4z3959/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0229 : QuadLayer := (.leaf (sunMask% ["2z2888/2z1031/2z8725/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0230 : QuadLayer := (.node layer5_3_part_0228 layer5_3_part_0229)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0231 : QuadLayer := (.leaf (sunMask% ["4z942/1z9562/8z1019/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0232 : QuadLayer := (.leaf (sunMask% ["1z731/2z1674/4z3534/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0233 : QuadLayer := (.node layer5_3_part_0231 layer5_3_part_0232)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0234 : QuadLayer := (.node layer5_3_part_0230 layer5_3_part_0233)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0235 : QuadLayer := (.node layer5_3_part_0227 layer5_3_part_0234)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0236 : QuadLayer := (.leaf (sunMask% ["2z714/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0237 : QuadLayer := (.leaf (sunMask% ["1z11054/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0238 : QuadLayer := (.node layer5_3_part_0236 layer5_3_part_0237)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0239 : QuadLayer := (.leaf (sunMask%
    ["1z95/12z7171/4z2141/1z2188/1z859/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0240 : QuadLayer := (.leaf (sunMask%
    ["4z3723/2z919/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0241 : QuadLayer := (.node layer5_3_part_0239 layer5_3_part_0240)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0242 : QuadLayer := (.node layer5_3_part_0238 layer5_3_part_0241)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0243 : QuadLayer := (.leaf (sunMask% ["2z714/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0244 : QuadLayer := (.leaf (sunMask%
    ["2z3110/8z116/1z18/4z3173/4z2185/1z1508/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0245 : QuadLayer := (.node layer5_3_part_0243 layer5_3_part_0244)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0246 : QuadLayer := (.leaf (sunMask%
    ["8z7635/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0247 : QuadLayer := (.leaf (sunMask% ["2z9250/8z317/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0248 : QuadLayer := (.node layer5_3_part_0246 layer5_3_part_0247)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0249 : QuadLayer := (.node layer5_3_part_0245 layer5_3_part_0248)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0250 : QuadLayer := (.node layer5_3_part_0242 layer5_3_part_0249)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0251 : QuadLayer := (.node layer5_3_part_0235 layer5_3_part_0250)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0252 : QuadLayer := (.node layer5_3_part_0220 layer5_3_part_0251)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0253 : QuadLayer := (.node layer5_3_part_0189 layer5_3_part_0252)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0254 : QuadLayer := (.node layer5_3_part_0126 layer5_3_part_0253)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0255 : QuadLayer := (.leaf (sunMask% ["2z12503/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0256 : QuadLayer := (.leaf (sunMask% ["2z10115/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0257 : QuadLayer := (.node layer5_3_part_0255 layer5_3_part_0256)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0258 : QuadLayer := (.leaf (sunMask%
    ["2z2722/2z2097/8z6775/1z859/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0259 : QuadLayer := (.leaf (sunMask%
    ["2z381/2z130/8z8700/2z901/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0260 : QuadLayer := (.node layer5_3_part_0258 layer5_3_part_0259)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0261 : QuadLayer := (.node layer5_3_part_0257 layer5_3_part_0260)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0262 : QuadLayer := (.leaf (sunMask% ["2z6966/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0263 : QuadLayer := (.leaf (sunMask%
    ["1z4064/2z1883/2z3596/1z1508/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0264 : QuadLayer := (.node layer5_3_part_0262 layer5_3_part_0263)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0265 : QuadLayer := (.leaf (sunMask% ["4z5190/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0266 : QuadLayer := (.leaf (sunMask% ["4z84/2z70/8z3102/2z1931/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0267 : QuadLayer := (.node layer5_3_part_0265 layer5_3_part_0266)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0268 : QuadLayer := (.node layer5_3_part_0264 layer5_3_part_0267)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0269 : QuadLayer := (.node layer5_3_part_0261 layer5_3_part_0268)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0270 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0271 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0272 : QuadLayer := (.node layer5_3_part_0270 layer5_3_part_0271)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0273 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0274 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0275 : QuadLayer := (.node layer5_3_part_0273 layer5_3_part_0274)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0276 : QuadLayer := (.node layer5_3_part_0272 layer5_3_part_0275)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0277 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0278 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0279 : QuadLayer := (.node layer5_3_part_0277 layer5_3_part_0278)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0280 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0281 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0282 : QuadLayer := (.node layer5_3_part_0280 layer5_3_part_0281)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0283 : QuadLayer := (.node layer5_3_part_0279 layer5_3_part_0282)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0284 : QuadLayer := (.node layer5_3_part_0276 layer5_3_part_0283)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0285 : QuadLayer := (.node layer5_3_part_0269 layer5_3_part_0284)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0286 : QuadLayer := (.leaf (sunMask%
    ["4z2630/4z14/4z348/1z337/2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0287 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0288 : QuadLayer := (.node layer5_3_part_0286 layer5_3_part_0287)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0289 : QuadLayer := (.leaf (sunMask%
    ["4z6876/1z267/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0290 : QuadLayer := (.leaf (sunMask% ["8z2469/2z1288/2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0291 : QuadLayer := (.node layer5_3_part_0289 layer5_3_part_0290)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0292 : QuadLayer := (.node layer5_3_part_0288 layer5_3_part_0291)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0293 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0294 : QuadLayer := (.leaf (sunMask%
    ["2z579/2z1924/4z776/4z8384/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0295 : QuadLayer := (.node layer5_3_part_0293 layer5_3_part_0294)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0296 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0297 : QuadLayer := (.leaf (sunMask%
    ["4z2888/1z806/2z364/2z5100/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0298 : QuadLayer := (.node layer5_3_part_0296 layer5_3_part_0297)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0299 : QuadLayer := (.node layer5_3_part_0295 layer5_3_part_0298)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0300 : QuadLayer := (.node layer5_3_part_0292 layer5_3_part_0299)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0301 : QuadLayer := (.leaf (sunMask% ["2z1398/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0302 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0303 : QuadLayer := (.node layer5_3_part_0301 layer5_3_part_0302)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0304 : QuadLayer := (.leaf (sunMask% ["1z267/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0305 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0306 : QuadLayer := (.node layer5_3_part_0304 layer5_3_part_0305)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0307 : QuadLayer := (.node layer5_3_part_0303 layer5_3_part_0306)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0308 : QuadLayer := (.leaf (sunMask% ["8z9102/2z1398/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0309 : QuadLayer := (.leaf (sunMask% ["8z3569/4z5456/8z2927/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0310 : QuadLayer := (.node layer5_3_part_0308 layer5_3_part_0309)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0311 : QuadLayer := (.leaf (sunMask%
    ["8z7435/20000000001z127/8z198/1z2728/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0312 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0313 : QuadLayer := (.node layer5_3_part_0311 layer5_3_part_0312)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0314 : QuadLayer := (.node layer5_3_part_0310 layer5_3_part_0313)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0315 : QuadLayer := (.node layer5_3_part_0307 layer5_3_part_0314)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0316 : QuadLayer := (.node layer5_3_part_0300 layer5_3_part_0315)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0317 : QuadLayer := (.node layer5_3_part_0285 layer5_3_part_0316)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0318 : QuadLayer := (.leaf (sunMask% ["4z3062/2z269/2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0319 : QuadLayer := (.leaf (sunMask% ["2z11666/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0320 : QuadLayer := (.node layer5_3_part_0318 layer5_3_part_0319)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0321 : QuadLayer := (.leaf (sunMask% ["4z7144/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0322 : QuadLayer := (.leaf (sunMask% ["2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0323 : QuadLayer := (.node layer5_3_part_0321 layer5_3_part_0322)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0324 : QuadLayer := (.node layer5_3_part_0320 layer5_3_part_0323)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0325 : QuadLayer := (.leaf (sunMask% ["8z10501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0326 : QuadLayer := (.leaf (sunMask% ["8z2927/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0327 : QuadLayer := (.node layer5_3_part_0325 layer5_3_part_0326)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0328 : QuadLayer := (.leaf (sunMask%
    ["8z7573/8z254/4z2672/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0329 : QuadLayer := (.leaf (sunMask% ["1z6272/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0330 : QuadLayer := (.node layer5_3_part_0328 layer5_3_part_0329)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0331 : QuadLayer := (.node layer5_3_part_0327 layer5_3_part_0330)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0332 : QuadLayer := (.node layer5_3_part_0324 layer5_3_part_0331)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0333 : QuadLayer := (.leaf (sunMask% ["4z8295/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0334 : QuadLayer := (.leaf (sunMask% ["8z1288/1z6867/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0335 : QuadLayer := (.node layer5_3_part_0333 layer5_3_part_0334)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0336 : QuadLayer := (.leaf (sunMask%
    ["8z5868/1z715/1z2414/1z1023/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0337 : QuadLayer := (.leaf (sunMask% ["4z4846/1z2712/1z4154/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0338 : QuadLayer := (.node layer5_3_part_0336 layer5_3_part_0337)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0339 : QuadLayer := (.node layer5_3_part_0335 layer5_3_part_0338)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0340 : QuadLayer := (.leaf (sunMask% ["8z1759/4z1191/8z7103/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0341 : QuadLayer := (.leaf (sunMask%
    ["2z1999/8z7960/4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0342 : QuadLayer := (.node layer5_3_part_0340 layer5_3_part_0341)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0343 : QuadLayer := (.leaf (sunMask%
    ["2z1505/8z2661/4z1006/4z1853/8z345/1z475/8z2109/4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0344 : QuadLayer := (.leaf (sunMask%
    ["1z8309/1z475/8z3678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0345 : QuadLayer := (.node layer5_3_part_0343 layer5_3_part_0344)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0346 : QuadLayer := (.node layer5_3_part_0342 layer5_3_part_0345)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0347 : QuadLayer := (.node layer5_3_part_0339 layer5_3_part_0346)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0348 : QuadLayer := (.node layer5_3_part_0332 layer5_3_part_0347)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0349 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0350 : QuadLayer := (.leaf (sunMask%
    ["4z10034/4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0351 : QuadLayer := (.node layer5_3_part_0349 layer5_3_part_0350)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0352 : QuadLayer := (.leaf (sunMask% ["4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0353 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0354 : QuadLayer := (.node layer5_3_part_0352 layer5_3_part_0353)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0355 : QuadLayer := (.node layer5_3_part_0351 layer5_3_part_0354)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0356 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0357 : QuadLayer := (.leaf (sunMask% ["8z8156/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0358 : QuadLayer := (.node layer5_3_part_0356 layer5_3_part_0357)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0359 : QuadLayer := (.leaf (sunMask% ["8z10227/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0360 : QuadLayer := (.leaf (sunMask% ["2z8539/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0361 : QuadLayer := (.node layer5_3_part_0359 layer5_3_part_0360)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0362 : QuadLayer := (.node layer5_3_part_0358 layer5_3_part_0361)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0363 : QuadLayer := (.node layer5_3_part_0355 layer5_3_part_0362)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0364 : QuadLayer := (.leaf (sunMask% ["1z6055/2z811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0365 : QuadLayer := (.leaf (sunMask% ["8z1230/4z11272/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0366 : QuadLayer := (.node layer5_3_part_0364 layer5_3_part_0365)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0367 : QuadLayer := (.leaf (sunMask% ["8z5097/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0368 : QuadLayer := (.leaf (sunMask%
    ["2z1671/1z6867/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0369 : QuadLayer := (.node layer5_3_part_0367 layer5_3_part_0368)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0370 : QuadLayer := (.node layer5_3_part_0366 layer5_3_part_0369)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0371 : QuadLayer := (.leaf (sunMask% ["8z6291/2z811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0372 : QuadLayer := (.leaf (sunMask%
    ["2z11529/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0373 : QuadLayer := (.node layer5_3_part_0371 layer5_3_part_0372)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0374 : QuadLayer := (.leaf (sunMask% ["8z96/2z7850/8z3678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0375 : QuadLayer := (.leaf (sunMask%
    ["8z3678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0376 : QuadLayer := (.node layer5_3_part_0374 layer5_3_part_0375)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0377 : QuadLayer := (.node layer5_3_part_0373 layer5_3_part_0376)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0378 : QuadLayer := (.node layer5_3_part_0370 layer5_3_part_0377)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0379 : QuadLayer := (.node layer5_3_part_0363 layer5_3_part_0378)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0380 : QuadLayer := (.node layer5_3_part_0348 layer5_3_part_0379)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0381 : QuadLayer := (.node layer5_3_part_0317 layer5_3_part_0380)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0382 : QuadLayer := (.leaf (sunMask%
    ["4z499/4z548/4z9133/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0383 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0384 : QuadLayer := (.node layer5_3_part_0382 layer5_3_part_0383)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0385 : QuadLayer := (.leaf (sunMask% ["8z264/4z984/1z8148/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0386 : QuadLayer := (.leaf (sunMask% ["4z5287/8z4394/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0387 : QuadLayer := (.node layer5_3_part_0385 layer5_3_part_0386)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0388 : QuadLayer := (.node layer5_3_part_0384 layer5_3_part_0387)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0389 : QuadLayer := (.leaf (sunMask%
    ["4z343/4z2932/1z2311/4004z1406/8z244/4z2782/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0390 : QuadLayer := (.leaf (sunMask% ["1z6428/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0391 : QuadLayer := (.node layer5_3_part_0389 layer5_3_part_0390)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0392 : QuadLayer := (.leaf (sunMask%
    ["8z2338/4z630/1z1990/cz492/1z69/8z3874/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0393 : QuadLayer := (.leaf (sunMask%
    ["4z9682/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0394 : QuadLayer := (.node layer5_3_part_0392 layer5_3_part_0393)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0395 : QuadLayer := (.node layer5_3_part_0391 layer5_3_part_0394)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0396 : QuadLayer := (.node layer5_3_part_0388 layer5_3_part_0395)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0397 : QuadLayer := (.leaf (sunMask% ["8z1374/2z56/8z12/8z1582/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0398 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0399 : QuadLayer := (.node layer5_3_part_0397 layer5_3_part_0398)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0400 : QuadLayer := (.leaf (sunMask% ["8z2291/8z1037/1z39/1z504/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0401 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0402 : QuadLayer := (.node layer5_3_part_0400 layer5_3_part_0401)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0403 : QuadLayer := (.node layer5_3_part_0399 layer5_3_part_0402)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0404 : QuadLayer := (.leaf (sunMask% ["2z3969/4z2383/1z6749/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0405 : QuadLayer := (.leaf (sunMask% ["1z2670/2z3757/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0406 : QuadLayer := (.node layer5_3_part_0404 layer5_3_part_0405)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0407 : QuadLayer := (.leaf (sunMask% ["4z2184/2z519/1z6428/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0408 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0409 : QuadLayer := (.node layer5_3_part_0407 layer5_3_part_0408)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0410 : QuadLayer := (.node layer5_3_part_0406 layer5_3_part_0409)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0411 : QuadLayer := (.node layer5_3_part_0403 layer5_3_part_0410)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0412 : QuadLayer := (.node layer5_3_part_0396 layer5_3_part_0411)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0413 : QuadLayer := (.leaf (sunMask% ["2z7854/8z1595/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0414 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0415 : QuadLayer := (.node layer5_3_part_0413 layer5_3_part_0414)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0416 : QuadLayer := (.leaf (sunMask%
    ["4z5296/2z7024/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0417 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0418 : QuadLayer := (.node layer5_3_part_0416 layer5_3_part_0417)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0419 : QuadLayer := (.node layer5_3_part_0415 layer5_3_part_0418)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0420 : QuadLayer := (.leaf (sunMask% ["8z2596/2z7362/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0421 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0422 : QuadLayer := (.node layer5_3_part_0420 layer5_3_part_0421)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0423 : QuadLayer := (.leaf (sunMask% ["4z6158/1z544/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0424 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0425 : QuadLayer := (.node layer5_3_part_0423 layer5_3_part_0424)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0426 : QuadLayer := (.node layer5_3_part_0422 layer5_3_part_0425)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0427 : QuadLayer := (.node layer5_3_part_0419 layer5_3_part_0426)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0428 : QuadLayer := (.leaf (sunMask% ["4z3501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0429 : QuadLayer := (.leaf (sunMask% ["1z704/1z5299/2z5881/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0430 : QuadLayer := (.node layer5_3_part_0428 layer5_3_part_0429)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0431 : QuadLayer := (.leaf (sunMask%
    ["4z11024/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0432 : QuadLayer := (.leaf (sunMask%
    ["4z564/4z245/4z7522/4z3501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0433 : QuadLayer := (.node layer5_3_part_0431 layer5_3_part_0432)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0434 : QuadLayer := (.node layer5_3_part_0430 layer5_3_part_0433)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0435 : QuadLayer := (.leaf (sunMask% ["1z4843/4z72/4z2050/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0436 : QuadLayer := (.leaf (sunMask%
    ["4z883/2z4195/4z379/4z4138/4z2709/2z558/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0437 : QuadLayer := (.node layer5_3_part_0435 layer5_3_part_0436)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0438 : QuadLayer := (.leaf (sunMask%
    ["2z376/1z4916/4z2050/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0439 : QuadLayer := (.leaf certificateQuadLayers5Mask665)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0440 : QuadLayer := (.node layer5_3_part_0438 layer5_3_part_0439)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0441 : QuadLayer := (.node layer5_3_part_0437 layer5_3_part_0440)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0442 : QuadLayer := (.node layer5_3_part_0434 layer5_3_part_0441)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0443 : QuadLayer := (.node layer5_3_part_0427 layer5_3_part_0442)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0444 : QuadLayer := (.node layer5_3_part_0412 layer5_3_part_0443)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0445 : QuadLayer := (.leaf (sunMask% ["2z5857/4z3501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0446 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0447 : QuadLayer := (.node layer5_3_part_0445 layer5_3_part_0446)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0448 : QuadLayer := (.leaf (sunMask%
    ["4z928/4z3647/8z2897/8z2667/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0449 : QuadLayer := (.leaf (sunMask%
    ["10002z2283/4z1228/4z4482/4z3501/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0450 : QuadLayer := (.node layer5_3_part_0448 layer5_3_part_0449)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0451 : QuadLayer := (.node layer5_3_part_0447 layer5_3_part_0450)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0452 : QuadLayer := (.leaf (sunMask% ["2z9359/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0453 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0454 : QuadLayer := (.node layer5_3_part_0452 layer5_3_part_0453)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0455 : QuadLayer := (.leaf (sunMask%
    ["1z1295/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0456 : QuadLayer := (.leaf (sunMask% ["1z9512/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0457 : QuadLayer := (.node layer5_3_part_0455 layer5_3_part_0456)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0458 : QuadLayer := (.node layer5_3_part_0454 layer5_3_part_0457)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0459 : QuadLayer := (.node layer5_3_part_0451 layer5_3_part_0458)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0460 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0461 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0462 : QuadLayer := (.node layer5_3_part_0460 layer5_3_part_0461)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0463 : QuadLayer := (.leaf (sunMask% ["1z9604/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0464 : QuadLayer := (.leaf (sunMask% ["1z9512/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0465 : QuadLayer := (.node layer5_3_part_0463 layer5_3_part_0464)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0466 : QuadLayer := (.node layer5_3_part_0462 layer5_3_part_0465)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0467 : QuadLayer := (.leaf (sunMask% ["1z4916/4z2050/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0468 : QuadLayer := (.leaf (sunMask%
    ["1z1859/4z1913/4z5313/2z2093/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0469 : QuadLayer := (.node layer5_3_part_0467 layer5_3_part_0468)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0470 : QuadLayer := (.leaf (sunMask%
    ["8z108/4z881/4z928/4z2245/1z4916/4z2050/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0471 : QuadLayer := (.leaf (sunMask%
    ["4z1810/4z9213/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0472 : QuadLayer := (.node layer5_3_part_0470 layer5_3_part_0471)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0473 : QuadLayer := (.node layer5_3_part_0469 layer5_3_part_0472)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0474 : QuadLayer := (.node layer5_3_part_0466 layer5_3_part_0473)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0475 : QuadLayer := (.node layer5_3_part_0459 layer5_3_part_0474)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0476 : QuadLayer := (.leaf (sunMask% ["2z12256/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0477 : QuadLayer := (.leaf (sunMask%
    ["2z723/1z551/1000008z4271/1z6702/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0478 : QuadLayer := (.node layer5_3_part_0476 layer5_3_part_0477)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0479 : QuadLayer := (.leaf (sunMask%
    ["2z745/1z258/az9773/4z947/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0480 : QuadLayer := (.leaf (sunMask% ["4z12016/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0481 : QuadLayer := (.node layer5_3_part_0479 layer5_3_part_0480)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0482 : QuadLayer := (.node layer5_3_part_0478 layer5_3_part_0481)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0483 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0484 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0485 : QuadLayer := (.node layer5_3_part_0483 layer5_3_part_0484)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0486 : QuadLayer := (.leaf (sunMask% ["8z10721/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0487 : QuadLayer := (.leaf (sunMask% ["8z4456/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0488 : QuadLayer := (.node layer5_3_part_0486 layer5_3_part_0487)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0489 : QuadLayer := (.node layer5_3_part_0485 layer5_3_part_0488)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0490 : QuadLayer := (.node layer5_3_part_0482 layer5_3_part_0489)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0491 : QuadLayer := (.leaf (sunMask% ["2z1385/8z3247/1z7622/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0492 : QuadLayer := (.leaf (sunMask%
    ["2z4633/1z3607/4z4014/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0493 : QuadLayer := (.node layer5_3_part_0491 layer5_3_part_0492)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0494 : QuadLayer := (.leaf (sunMask% ["1z5399/1z3607/4z4014/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0495 : QuadLayer := (.leaf (sunMask%
    ["8z1005/1z2241/1z6088/4z413/4z1119/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0496 : QuadLayer := (.node layer5_3_part_0494 layer5_3_part_0495)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0497 : QuadLayer := (.node layer5_3_part_0493 layer5_3_part_0496)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0498 : QuadLayer := (.leaf (sunMask%
    ["8z1510/4z1499/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0499 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0500 : QuadLayer := (.node layer5_3_part_0498 layer5_3_part_0499)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0501 : QuadLayer := (.leaf (sunMask% ["2z1081/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0502 : QuadLayer := (.leaf (sunMask%
    ["8z3693/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0503 : QuadLayer := (.node layer5_3_part_0501 layer5_3_part_0502)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0504 : QuadLayer := (.node layer5_3_part_0500 layer5_3_part_0503)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0505 : QuadLayer := (.node layer5_3_part_0497 layer5_3_part_0504)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0506 : QuadLayer := (.node layer5_3_part_0490 layer5_3_part_0505)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0507 : QuadLayer := (.node layer5_3_part_0475 layer5_3_part_0506)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0508 : QuadLayer := (.node layer5_3_part_0444 layer5_3_part_0507)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0509 : QuadLayer := (.node layer5_3_part_0381 layer5_3_part_0508)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0510 : QuadLayer := (.node layer5_3_part_0254 layer5_3_part_0509)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0511 : QuadLayer := (.leaf (sunMask% ["2z6794/8z3010/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0512 : QuadLayer := (.leaf (sunMask% ["4z1740/1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0513 : QuadLayer := (.node layer5_3_part_0511 layer5_3_part_0512)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0514 : QuadLayer := (.leaf (sunMask%
    ["4z325/1z1414/1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0515 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0516 : QuadLayer := (.node layer5_3_part_0514 layer5_3_part_0515)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0517 : QuadLayer := (.node layer5_3_part_0513 layer5_3_part_0516)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0518 : QuadLayer := (.leaf (sunMask% ["8z10870/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0519 : QuadLayer := (.leaf (sunMask% ["1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0520 : QuadLayer := (.node layer5_3_part_0518 layer5_3_part_0519)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0521 : QuadLayer := (.leaf (sunMask%
    ["1z1295/2z2727/1z68/1z68/1z238/1z5174/1z1172/1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0522 : QuadLayer := (.leaf (sunMask%
    ["1z404/8z1871/1z4541/8z762/8z3693/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0523 : QuadLayer := (.node layer5_3_part_0521 layer5_3_part_0522)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0524 : QuadLayer := (.node layer5_3_part_0520 layer5_3_part_0523)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0525 : QuadLayer := (.node layer5_3_part_0517 layer5_3_part_0524)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0526 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0527 : QuadLayer := (.leaf (sunMask%
    ["8z1006/1z2258/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0528 : QuadLayer := (.node layer5_3_part_0526 layer5_3_part_0527)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0529 : QuadLayer := (.leaf (sunMask% ["4z12625/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0530 : QuadLayer := (.leaf (sunMask%
    ["8z11704/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0531 : QuadLayer := (.node layer5_3_part_0529 layer5_3_part_0530)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0532 : QuadLayer := (.node layer5_3_part_0528 layer5_3_part_0531)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0533 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0534 : QuadLayer := (.leaf (sunMask% ["2z7039/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0535 : QuadLayer := (.node layer5_3_part_0533 layer5_3_part_0534)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0536 : QuadLayer := (.leaf (sunMask% ["1z513/2z2025/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0537 : QuadLayer := (.leaf (sunMask% ["1z8200/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0538 : QuadLayer := (.node layer5_3_part_0536 layer5_3_part_0537)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0539 : QuadLayer := (.node layer5_3_part_0535 layer5_3_part_0538)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0540 : QuadLayer := (.node layer5_3_part_0532 layer5_3_part_0539)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0541 : QuadLayer := (.node layer5_3_part_0525 layer5_3_part_0540)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0542 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0543 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0544 : QuadLayer := (.node layer5_3_part_0542 layer5_3_part_0543)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0545 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0546 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0547 : QuadLayer := (.node layer5_3_part_0545 layer5_3_part_0546)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0548 : QuadLayer := (.node layer5_3_part_0544 layer5_3_part_0547)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0549 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0550 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0551 : QuadLayer := (.node layer5_3_part_0549 layer5_3_part_0550)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0552 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0553 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0554 : QuadLayer := (.node layer5_3_part_0552 layer5_3_part_0553)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0555 : QuadLayer := (.node layer5_3_part_0551 layer5_3_part_0554)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0556 : QuadLayer := (.node layer5_3_part_0548 layer5_3_part_0555)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0557 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0558 : QuadLayer := (.leaf (sunMask%
    ["1z3596/2z9208/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0559 : QuadLayer := (.node layer5_3_part_0557 layer5_3_part_0558)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0560 : QuadLayer := (.leaf (sunMask% ["1z3596/2z1002/4z8205/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0561 : QuadLayer := (.leaf (sunMask%
    ["1z8402/8z1852/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0562 : QuadLayer := (.node layer5_3_part_0560 layer5_3_part_0561)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0563 : QuadLayer := (.node layer5_3_part_0559 layer5_3_part_0562)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0564 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0565 : QuadLayer := (.leaf (sunMask%
    ["1z1100/2z2495/2z9208/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0566 : QuadLayer := (.node layer5_3_part_0564 layer5_3_part_0565)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0567 : QuadLayer := (.leaf (sunMask% ["1z3596/2z9208/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0568 : QuadLayer := (.leaf (sunMask%
    ["1z8402/8z1852/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0569 : QuadLayer := (.node layer5_3_part_0567 layer5_3_part_0568)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0570 : QuadLayer := (.node layer5_3_part_0566 layer5_3_part_0569)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0571 : QuadLayer := (.node layer5_3_part_0563 layer5_3_part_0570)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0572 : QuadLayer := (.node layer5_3_part_0556 layer5_3_part_0571)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0573 : QuadLayer := (.node layer5_3_part_0541 layer5_3_part_0572)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0575 : QuadLayer := (.node layer5_3_part_0573 layer5_3_part_0574)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0577 : QuadLayer := (.node layer5_3_part_0575 layer5_3_part_0576)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0579 : QuadLayer := (.node layer5_3_part_0577 layer5_3_part_0578)
/-- Generated certificate helper. -/
noncomputable def layer5_3_part_0580 : QuadLayer := (.node layer5_3_part_0510 layer5_3_part_0579)

/-- Generated certificate root. -/
noncomputable def L3 : QuadLayer := layer5_3_part_0580

end Sun273568.Quad.Prune5
