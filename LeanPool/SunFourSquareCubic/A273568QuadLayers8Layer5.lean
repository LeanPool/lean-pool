/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers8 -/

@[expose] public section

namespace Sun273568.Quad.Prune8
open Sun273568.Quad Sun273568.Quad.Lite

/-- Four-prime pruning layer `L5` for the quad layers8layer5 case. -/
noncomputable def layer8x5Part0000 : QuadLayer := (.leaf (sunMask% ["2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0001 : QuadLayer := (.leaf (sunMask% ["2z22256/2z892/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0002 : QuadLayer := (.node layer8x5Part0000 layer8x5Part0001)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0003 : QuadLayer := (.leaf (sunMask% ["2z892/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0004 : QuadLayer := (.leaf (sunMask% ["2z892/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0005 : QuadLayer := (.node layer8x5Part0003 layer8x5Part0004)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0006 : QuadLayer := (.node layer8x5Part0002 layer8x5Part0005)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0007 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0008 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0009 : QuadLayer := (.node layer8x5Part0007 layer8x5Part0008)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0010 : QuadLayer := (.leaf (sunMask% ["4z1478/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0011 : QuadLayer := (.leaf (sunMask% ["8z19675/4z1478/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0012 : QuadLayer := (.node layer8x5Part0010 layer8x5Part0011)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0013 : QuadLayer := (.node layer8x5Part0009 layer8x5Part0012)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0014 : QuadLayer := (.node layer8x5Part0006 layer8x5Part0013)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0015 : QuadLayer := (.leaf (sunMask% ["8z18064/2z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0016 : QuadLayer := (.leaf (sunMask% ["2z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0017 : QuadLayer := (.node layer8x5Part0015 layer8x5Part0016)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0018 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0019 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0020 : QuadLayer := (.node layer8x5Part0018 layer8x5Part0019)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0021 : QuadLayer := (.node layer8x5Part0017 layer8x5Part0020)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0022 : QuadLayer := (.leaf (sunMask% ["2z229/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0023 : QuadLayer := (.leaf (sunMask% ["2z229/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0024 : QuadLayer := (.node layer8x5Part0022 layer8x5Part0023)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0025 : QuadLayer := (.leaf (sunMask% ["1z16394/2z229/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0026 : QuadLayer := (.leaf (sunMask% ["2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0027 : QuadLayer := (.node layer8x5Part0025 layer8x5Part0026)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0028 : QuadLayer := (.node layer8x5Part0024 layer8x5Part0027)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0029 : QuadLayer := (.node layer8x5Part0021 layer8x5Part0028)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0030 : QuadLayer := (.node layer8x5Part0014 layer8x5Part0029)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0031 : QuadLayer := (.leaf (sunMask% ["8z25299/2z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0032 : QuadLayer := (.leaf (sunMask%
    ["8z25299/2z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0033 : QuadLayer := (.node layer8x5Part0031 layer8x5Part0032)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0034 : QuadLayer := (.leaf (sunMask% ["2z14336/4z1478/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0035 : QuadLayer := (.leaf (sunMask%
    ["2z14336/4z1478/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0036 : QuadLayer := (.node layer8x5Part0034 layer8x5Part0035)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0037 : QuadLayer := (.node layer8x5Part0033 layer8x5Part0036)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0038 : QuadLayer := (.leaf (sunMask% ["8z26241/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0039 : QuadLayer := (.leaf (sunMask%
    ["8z13436/2z12804/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0040 : QuadLayer := (.node layer8x5Part0038 layer8x5Part0039)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0041 : QuadLayer := (.leaf (sunMask% ["2z3010/2z12804/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0042 : QuadLayer := (.leaf (sunMask%
    ["2z15815/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0043 : QuadLayer := (.node layer8x5Part0041 layer8x5Part0042)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0044 : QuadLayer := (.node layer8x5Part0040 layer8x5Part0043)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0045 : QuadLayer := (.node layer8x5Part0037 layer8x5Part0044)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0046 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0047 : QuadLayer := (.leaf (sunMask% ["1z8708/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0048 : QuadLayer := (.node layer8x5Part0046 layer8x5Part0047)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0049 : QuadLayer := (.leaf (sunMask% ["2z868/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0050 : QuadLayer := (.leaf (sunMask% ["2z8724/1z8708/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0051 : QuadLayer := (.node layer8x5Part0049 layer8x5Part0050)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0052 : QuadLayer := (.node layer8x5Part0048 layer8x5Part0051)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0053 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0054 : QuadLayer := (.leaf (sunMask% ["1z27287/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0055 : QuadLayer := (.node layer8x5Part0053 layer8x5Part0054)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0056 : QuadLayer := (.leaf (sunMask% ["4z28497/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0057 : QuadLayer := (.leaf (sunMask%
    ["4z11063/2z17433/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0058 : QuadLayer := (.node layer8x5Part0056 layer8x5Part0057)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0059 : QuadLayer := (.node layer8x5Part0055 layer8x5Part0058)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0060 : QuadLayer := (.node layer8x5Part0052 layer8x5Part0059)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0061 : QuadLayer := (.node layer8x5Part0045 layer8x5Part0060)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0062 : QuadLayer := (.node layer8x5Part0030 layer8x5Part0061)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0063 : QuadLayer := (.leaf (sunMask%
    ["4z8727/1z14151/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0064 : QuadLayer := (.leaf (sunMask% ["1z14151/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0065 : QuadLayer := (.node layer8x5Part0063 layer8x5Part0064)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0066 : QuadLayer := (.leaf (sunMask% ["4z22612/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0067 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0068 : QuadLayer := (.node layer8x5Part0066 layer8x5Part0067)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0069 : QuadLayer := (.node layer8x5Part0065 layer8x5Part0068)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0070 : QuadLayer := (.leaf (sunMask% ["4z12423/4z10455/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0071 : QuadLayer := (.leaf (sunMask%
    ["2z2065/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0072 : QuadLayer := (.node layer8x5Part0070 layer8x5Part0071)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0073 : QuadLayer := (.leaf (sunMask% ["4z10455/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0074 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0075 : QuadLayer := (.node layer8x5Part0073 layer8x5Part0074)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0076 : QuadLayer := (.node layer8x5Part0072 layer8x5Part0075)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0077 : QuadLayer := (.node layer8x5Part0069 layer8x5Part0076)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0078 : QuadLayer := (.leaf (sunMask% ["4z14351/4z10455/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0079 : QuadLayer := (.leaf (sunMask% ["1z8708/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0080 : QuadLayer := (.node layer8x5Part0078 layer8x5Part0079)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0081 : QuadLayer := (.leaf (sunMask% ["4z10455/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0082 : QuadLayer := (.leaf (sunMask% ["4z16098/1z8708/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0083 : QuadLayer := (.node layer8x5Part0081 layer8x5Part0082)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0084 : QuadLayer := (.node layer8x5Part0080 layer8x5Part0083)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0085 : QuadLayer := (.leaf (sunMask% ["1z11858/4z2292/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0086 : QuadLayer := (.leaf (sunMask% ["1z14151/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0087 : QuadLayer := (.node layer8x5Part0085 layer8x5Part0086)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0088 : QuadLayer := (.leaf (sunMask%
    ["4z28497/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0089 : QuadLayer := (.leaf (sunMask% ["4z26204/4z2292/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0090 : QuadLayer := (.node layer8x5Part0088 layer8x5Part0089)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0091 : QuadLayer := (.node layer8x5Part0087 layer8x5Part0090)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0092 : QuadLayer := (.node layer8x5Part0084 layer8x5Part0091)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0093 : QuadLayer := (.node layer8x5Part0077 layer8x5Part0092)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0094 : QuadLayer := (.leaf (sunMask% ["4z26295/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0095 : QuadLayer := (.leaf (sunMask% ["4z26295/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0096 : QuadLayer := (.node layer8x5Part0094 layer8x5Part0095)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0097 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0098 : QuadLayer := (.leaf (sunMask%
    ["4z16393/8z9901/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0099 : QuadLayer := (.node layer8x5Part0097 layer8x5Part0098)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0100 : QuadLayer := (.node layer8x5Part0096 layer8x5Part0099)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0101 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0102 : QuadLayer := (.leaf (sunMask% ["8z1649/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0103 : QuadLayer := (.node layer8x5Part0101 layer8x5Part0102)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0104 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0105 : QuadLayer := (.leaf (sunMask% ["2z29402/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0106 : QuadLayer := (.node layer8x5Part0104 layer8x5Part0105)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0107 : QuadLayer := (.node layer8x5Part0103 layer8x5Part0106)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0108 : QuadLayer := (.node layer8x5Part0100 layer8x5Part0107)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0109 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0110 : QuadLayer := (.leaf (sunMask% ["2z3260/2z13936/8z1649/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0111 : QuadLayer := (.node layer8x5Part0109 layer8x5Part0110)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0112 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0113 : QuadLayer := (.leaf (sunMask%
    ["2z4251/1z6302/2z18847/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0114 : QuadLayer := (.node layer8x5Part0112 layer8x5Part0113)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0115 : QuadLayer := (.node layer8x5Part0111 layer8x5Part0114)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0116 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0117 : QuadLayer := (.leaf (sunMask%
    ["4z3740/1z12254/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0118 : QuadLayer := (.node layer8x5Part0116 layer8x5Part0117)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0119 : QuadLayer := (.leaf (sunMask% ["1z12254/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0120 : QuadLayer := (.leaf (sunMask%
    ["1z12254/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0121 : QuadLayer := (.node layer8x5Part0119 layer8x5Part0120)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0122 : QuadLayer := (.node layer8x5Part0118 layer8x5Part0121)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0123 : QuadLayer := (.node layer8x5Part0115 layer8x5Part0122)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0124 : QuadLayer := (.node layer8x5Part0108 layer8x5Part0123)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0125 : QuadLayer := (.node layer8x5Part0093 layer8x5Part0124)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0126 : QuadLayer := (.node layer8x5Part0062 layer8x5Part0125)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0127 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0128 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0129 : QuadLayer := (.node layer8x5Part0127 layer8x5Part0128)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0130 : QuadLayer := (.leaf (sunMask% ["2z1483/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0131 : QuadLayer := (.leaf (sunMask% ["1z25150/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0132 : QuadLayer := (.node layer8x5Part0130 layer8x5Part0131)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0133 : QuadLayer := (.node layer8x5Part0129 layer8x5Part0132)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0134 : QuadLayer := (.leaf (sunMask% ["2z22678/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0135 : QuadLayer := (.leaf (sunMask% ["2z15586/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0136 : QuadLayer := (.node layer8x5Part0134 layer8x5Part0135)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0137 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0138 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0139 : QuadLayer := (.node layer8x5Part0137 layer8x5Part0138)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0140 : QuadLayer := (.node layer8x5Part0136 layer8x5Part0139)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0141 : QuadLayer := (.node layer8x5Part0133 layer8x5Part0140)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0142 : QuadLayer := (.leaf (sunMask% ["2z9419/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0143 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0144 : QuadLayer := (.node layer8x5Part0142 layer8x5Part0143)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0145 : QuadLayer := (.leaf (sunMask%
    ["8z7953/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0146 : QuadLayer := (.leaf (sunMask% ["2z4377/2z5041/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0147 : QuadLayer := (.node layer8x5Part0145 layer8x5Part0146)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0148 : QuadLayer := (.node layer8x5Part0144 layer8x5Part0147)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0149 : QuadLayer := (.leaf (sunMask%
    ["2z5074/1z4344/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0150 : QuadLayer := (.leaf (sunMask% ["2z13336/1z4344/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0151 : QuadLayer := (.node layer8x5Part0149 layer8x5Part0150)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0152 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0153 : QuadLayer := (.leaf (sunMask% ["2z9419/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0154 : QuadLayer := (.node layer8x5Part0152 layer8x5Part0153)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0155 : QuadLayer := (.node layer8x5Part0151 layer8x5Part0154)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0156 : QuadLayer := (.node layer8x5Part0148 layer8x5Part0155)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0157 : QuadLayer := (.node layer8x5Part0141 layer8x5Part0156)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0158 : QuadLayer := (.leaf (sunMask%
    ["8z20670/4z4141/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0159 : QuadLayer := (.leaf (sunMask% ["2z17681/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0160 : QuadLayer := (.node layer8x5Part0158 layer8x5Part0159)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0161 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0162 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0163 : QuadLayer := (.node layer8x5Part0161 layer8x5Part0162)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0164 : QuadLayer := (.node layer8x5Part0160 layer8x5Part0163)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0165 : QuadLayer := (.leaf (sunMask% ["1z1816/2z2527/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0166 : QuadLayer := (.leaf (sunMask% ["1z1816/2z2527/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0167 : QuadLayer := (.node layer8x5Part0165 layer8x5Part0166)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0168 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0169 : QuadLayer := (.leaf (sunMask% ["2z2513/2z2527/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0170 : QuadLayer := (.node layer8x5Part0168 layer8x5Part0169)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0171 : QuadLayer := (.node layer8x5Part0167 layer8x5Part0170)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0172 : QuadLayer := (.node layer8x5Part0164 layer8x5Part0171)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0173 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0174 : QuadLayer := (.leaf
    0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0175 : QuadLayer := (.node layer8x5Part0173 layer8x5Part0174)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0176 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0177 : QuadLayer := (.leaf (sunMask% ["1z6592/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0178 : QuadLayer := (.node layer8x5Part0176 layer8x5Part0177)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0179 : QuadLayer := (.node layer8x5Part0175 layer8x5Part0178)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0180 : QuadLayer := (.leaf (sunMask%
    ["4z4141/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0181 : QuadLayer := (.leaf (sunMask% ["8z7551/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0182 : QuadLayer := (.node layer8x5Part0180 layer8x5Part0181)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0183 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0184 : QuadLayer := (.leaf (sunMask%
    ["1z6592/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0185 : QuadLayer := (.node layer8x5Part0183 layer8x5Part0184)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0186 : QuadLayer := (.node layer8x5Part0182 layer8x5Part0185)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0187 : QuadLayer := (.node layer8x5Part0179 layer8x5Part0186)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0188 : QuadLayer := (.node layer8x5Part0172 layer8x5Part0187)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0189 : QuadLayer := (.node layer8x5Part0157 layer8x5Part0188)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0190 : QuadLayer := (.leaf (sunMask% ["1z6125/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0191 : QuadLayer := (.leaf (sunMask% ["4z6810/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0192 : QuadLayer := (.node layer8x5Part0190 layer8x5Part0191)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0193 : QuadLayer := (.leaf (sunMask% ["1z22259/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0194 : QuadLayer := (.leaf (sunMask%
    ["2z12130/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0195 : QuadLayer := (.node layer8x5Part0193 layer8x5Part0194)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0196 : QuadLayer := (.node layer8x5Part0192 layer8x5Part0195)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0197 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0198 : QuadLayer := (.leaf (sunMask% ["4z10869/1z8664/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0199 : QuadLayer := (.node layer8x5Part0197 layer8x5Part0198)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0200 : QuadLayer := (.leaf (sunMask% ["4z19534/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0201 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0202 : QuadLayer := (.node layer8x5Part0200 layer8x5Part0201)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0203 : QuadLayer := (.node layer8x5Part0199 layer8x5Part0202)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0204 : QuadLayer := (.node layer8x5Part0196 layer8x5Part0203)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0205 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0206 : QuadLayer := (.leaf (sunMask% ["8z20221/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0207 : QuadLayer := (.node layer8x5Part0205 layer8x5Part0206)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0208 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0209 : QuadLayer := (.leaf (sunMask% ["1z3078/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0210 : QuadLayer := (.node layer8x5Part0208 layer8x5Part0209)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0211 : QuadLayer := (.node layer8x5Part0207 layer8x5Part0210)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0212 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0213 : QuadLayer := (.leaf (sunMask% ["4z7240/8z12293/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0214 : QuadLayer := (.node layer8x5Part0212 layer8x5Part0213)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0215 : QuadLayer := (.leaf (sunMask% ["4z19534/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0216 : QuadLayer := (.leaf (sunMask% ["4z28103/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0217 : QuadLayer := (.node layer8x5Part0215 layer8x5Part0216)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0218 : QuadLayer := (.node layer8x5Part0214 layer8x5Part0217)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0219 : QuadLayer := (.node layer8x5Part0211 layer8x5Part0218)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0220 : QuadLayer := (.node layer8x5Part0204 layer8x5Part0219)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0221 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0222 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0223 : QuadLayer := (.node layer8x5Part0221 layer8x5Part0222)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0224 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0225 : QuadLayer := (.leaf (sunMask% ["4z28103/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0226 : QuadLayer := (.node layer8x5Part0224 layer8x5Part0225)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0227 : QuadLayer := (.node layer8x5Part0223 layer8x5Part0226)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0228 : QuadLayer := (.leaf (sunMask%
    ["1z9373/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0229 : QuadLayer := (.leaf (sunMask% ["8z12293/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0230 : QuadLayer := (.node layer8x5Part0228 layer8x5Part0229)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0231 : QuadLayer := (.leaf (sunMask% ["1z3456/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0232 : QuadLayer := (.leaf (sunMask% ["1z3078/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0233 : QuadLayer := (.node layer8x5Part0231 layer8x5Part0232)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0234 : QuadLayer := (.node layer8x5Part0230 layer8x5Part0233)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0235 : QuadLayer := (.node layer8x5Part0227 layer8x5Part0234)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0236 : QuadLayer := (.leaf (sunMask% ["1z8382/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0237 : QuadLayer := (.leaf (sunMask% ["1z15958/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0238 : QuadLayer := (.node layer8x5Part0236 layer8x5Part0237)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0239 : QuadLayer := (.leaf (sunMask% ["4z6754/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0240 : QuadLayer := (.leaf (sunMask%
    ["1z21039/4z6754/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0241 : QuadLayer := (.node layer8x5Part0239 layer8x5Part0240)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0242 : QuadLayer := (.node layer8x5Part0238 layer8x5Part0241)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0243 : QuadLayer := (.leaf (sunMask% ["1z8382/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0244 : QuadLayer := (.leaf (sunMask%
    ["4z17949/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0245 : QuadLayer := (.node layer8x5Part0243 layer8x5Part0244)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0246 : QuadLayer := (.leaf (sunMask% ["2z10315/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0247 : QuadLayer := (.leaf (sunMask%
    ["1z9844/4z17949/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0248 : QuadLayer := (.node layer8x5Part0246 layer8x5Part0247)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0249 : QuadLayer := (.node layer8x5Part0245 layer8x5Part0248)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0250 : QuadLayer := (.node layer8x5Part0242 layer8x5Part0249)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0251 : QuadLayer := (.node layer8x5Part0235 layer8x5Part0250)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0252 : QuadLayer := (.node layer8x5Part0220 layer8x5Part0251)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0253 : QuadLayer := (.node layer8x5Part0189 layer8x5Part0252)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0254 : QuadLayer := (.node layer8x5Part0126 layer8x5Part0253)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0255 : QuadLayer := (.leaf (sunMask% ["1z5339/4z1417/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0256 : QuadLayer := (.leaf (sunMask% ["1z1113/4z17949/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0257 : QuadLayer := (.node layer8x5Part0255 layer8x5Part0256)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0258 : QuadLayer := (.leaf (sunMask% ["2z1853/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0259 : QuadLayer := (.leaf (sunMask% ["4z16095/2z1853/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0260 : QuadLayer := (.node layer8x5Part0258 layer8x5Part0259)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0261 : QuadLayer := (.node layer8x5Part0257 layer8x5Part0260)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0262 : QuadLayer := (.leaf (sunMask% ["2z1421/8z16531/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0263 : QuadLayer := (.leaf (sunMask% ["8z29690/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0264 : QuadLayer := (.node layer8x5Part0262 layer8x5Part0263)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0265 : QuadLayer := (.leaf (sunMask%
    ["1z18497/4z6754/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0266 : QuadLayer := (.leaf (sunMask% ["8z22935/4z6754/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0267 : QuadLayer := (.node layer8x5Part0265 layer8x5Part0266)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0268 : QuadLayer := (.node layer8x5Part0264 layer8x5Part0267)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0269 : QuadLayer := (.node layer8x5Part0261 layer8x5Part0268)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0270 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0271 : QuadLayer := (.leaf (sunMask% ["1z19063/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0272 : QuadLayer := (.node layer8x5Part0270 layer8x5Part0271)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0273 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0274 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0275 : QuadLayer := (.node layer8x5Part0273 layer8x5Part0274)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0276 : QuadLayer := (.node layer8x5Part0272 layer8x5Part0275)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0277 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0278 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0279 : QuadLayer := (.node layer8x5Part0277 layer8x5Part0278)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0280 : QuadLayer := (.leaf (sunMask% ["1z25252/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0281 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0282 : QuadLayer := (.node layer8x5Part0280 layer8x5Part0281)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0283 : QuadLayer := (.node layer8x5Part0279 layer8x5Part0282)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0284 : QuadLayer := (.node layer8x5Part0276 layer8x5Part0283)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0285 : QuadLayer := (.node layer8x5Part0269 layer8x5Part0284)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0286 : QuadLayer := (.leaf (sunMask% ["8z19763/4z7158/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0287 : QuadLayer := (.leaf (sunMask% ["8z27892/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0288 : QuadLayer := (.node layer8x5Part0286 layer8x5Part0287)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0289 : QuadLayer := (.leaf (sunMask% ["2z26190/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0290 : QuadLayer := (.leaf (sunMask% ["4z7158/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0291 : QuadLayer := (.node layer8x5Part0289 layer8x5Part0290)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0292 : QuadLayer := (.node layer8x5Part0288 layer8x5Part0291)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0293 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0294 : QuadLayer := (.leaf (sunMask% ["1z23281/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0295 : QuadLayer := (.node layer8x5Part0293 layer8x5Part0294)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0296 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0297 : QuadLayer := (.leaf (sunMask% ["1z23281/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0298 : QuadLayer := (.node layer8x5Part0296 layer8x5Part0297)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0299 : QuadLayer := (.node layer8x5Part0295 layer8x5Part0298)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0300 : QuadLayer := (.node layer8x5Part0292 layer8x5Part0299)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0301 : QuadLayer := (.leaf (sunMask% ["2z7992/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0302 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0303 : QuadLayer := (.node layer8x5Part0301 layer8x5Part0302)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0304 : QuadLayer := (.leaf (sunMask% ["2z26190/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0305 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0306 : QuadLayer := (.node layer8x5Part0304 layer8x5Part0305)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0307 : QuadLayer := (.node layer8x5Part0303 layer8x5Part0306)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0308 : QuadLayer := (.leaf (sunMask% ["2z7992/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0309 : QuadLayer := (.leaf (sunMask% ["2z12995/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0310 : QuadLayer := (.node layer8x5Part0308 layer8x5Part0309)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0311 : QuadLayer := (.leaf (sunMask% ["2z10529/8z2465/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0312 : QuadLayer := (.leaf (sunMask% ["2z17379/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0313 : QuadLayer := (.node layer8x5Part0311 layer8x5Part0312)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0314 : QuadLayer := (.node layer8x5Part0310 layer8x5Part0313)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0315 : QuadLayer := (.node layer8x5Part0307 layer8x5Part0314)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0316 : QuadLayer := (.node layer8x5Part0300 layer8x5Part0315)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0317 : QuadLayer := (.node layer8x5Part0285 layer8x5Part0316)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0318 : QuadLayer := (.leaf (sunMask% ["4z3223/1z3934/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0319 : QuadLayer := (.leaf (sunMask%
    ["4z13692/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0320 : QuadLayer := (.node layer8x5Part0318 layer8x5Part0319)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0321 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0322 : QuadLayer := (.leaf (sunMask% ["2z10220/4z7158/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0323 : QuadLayer := (.node layer8x5Part0321 layer8x5Part0322)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0324 : QuadLayer := (.node layer8x5Part0320 layer8x5Part0323)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0325 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0326 : QuadLayer := (.leaf (sunMask% ["8z14896/2z12995/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0327 : QuadLayer := (.node layer8x5Part0325 layer8x5Part0326)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0328 : QuadLayer := (.leaf (sunMask%
    ["2z3138/2z12995/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0329 : QuadLayer := (.leaf (sunMask% ["4z20876/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0330 : QuadLayer := (.node layer8x5Part0328 layer8x5Part0329)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0331 : QuadLayer := (.node layer8x5Part0327 layer8x5Part0330)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0332 : QuadLayer := (.node layer8x5Part0324 layer8x5Part0331)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0333 : QuadLayer := (.leaf (sunMask% ["1z29525/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0334 : QuadLayer := (.leaf (sunMask% ["4z6477/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0335 : QuadLayer := (.node layer8x5Part0333 layer8x5Part0334)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0336 : QuadLayer := (.leaf (sunMask%
    ["4z6184/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0337 : QuadLayer := (.leaf (sunMask% ["2z9545/4z6184/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0338 : QuadLayer := (.node layer8x5Part0336 layer8x5Part0337)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0339 : QuadLayer := (.node layer8x5Part0335 layer8x5Part0338)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0340 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0341 : QuadLayer := (.leaf (sunMask% ["4z2750/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0342 : QuadLayer := (.node layer8x5Part0340 layer8x5Part0341)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0343 : QuadLayer := (.leaf (sunMask% ["8z5909/4z3433/4z2750/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0344 : QuadLayer := (.leaf (sunMask%
    ["4z6184/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0345 : QuadLayer := (.node layer8x5Part0343 layer8x5Part0344)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0346 : QuadLayer := (.node layer8x5Part0342 layer8x5Part0345)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0347 : QuadLayer := (.node layer8x5Part0339 layer8x5Part0346)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0348 : QuadLayer := (.node layer8x5Part0332 layer8x5Part0347)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0349 : QuadLayer := (.leaf (sunMask% ["8z15727/2z10906/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0350 : QuadLayer := (.leaf (sunMask% ["8z15727/2z5185/2z5720/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0351 : QuadLayer := (.node layer8x5Part0349 layer8x5Part0350)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0352 : QuadLayer := (.leaf (sunMask% ["8z15727/2z10906/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0353 : QuadLayer := (.leaf (sunMask% ["8z26634/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0354 : QuadLayer := (.node layer8x5Part0352 layer8x5Part0353)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0355 : QuadLayer := (.node layer8x5Part0351 layer8x5Part0354)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0356 : QuadLayer := (.leaf (sunMask% ["8z14714/2z11919/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0357 : QuadLayer := (.leaf (sunMask% ["8z2401/1z17754/4z6477/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0358 : QuadLayer := (.node layer8x5Part0356 layer8x5Part0357)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0359 : QuadLayer := (.leaf (sunMask% ["8z26634/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0360 : QuadLayer := (.leaf (sunMask% ["8z26634/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0361 : QuadLayer := (.node layer8x5Part0359 layer8x5Part0360)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0362 : QuadLayer := (.node layer8x5Part0358 layer8x5Part0361)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0363 : QuadLayer := (.node layer8x5Part0355 layer8x5Part0362)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0364 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0365 : QuadLayer := (.leaf (sunMask% ["1z11193/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0366 : QuadLayer := (.node layer8x5Part0364 layer8x5Part0365)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0367 : QuadLayer := (.leaf (sunMask% ["1z26529/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0368 : QuadLayer := (.leaf (sunMask% ["2z13170/1z2559/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0369 : QuadLayer := (.node layer8x5Part0367 layer8x5Part0368)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0370 : QuadLayer := (.node layer8x5Part0366 layer8x5Part0369)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0371 : QuadLayer := (.leaf (sunMask% ["4z14995/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0372 : QuadLayer := (.leaf (sunMask% ["1z21481/4z2750/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0373 : QuadLayer := (.node layer8x5Part0371 layer8x5Part0372)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0374 : QuadLayer := (.leaf (sunMask% ["1z18316/4z2750/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0375 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0376 : QuadLayer := (.node layer8x5Part0374 layer8x5Part0375)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0377 : QuadLayer := (.node layer8x5Part0373 layer8x5Part0376)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0378 : QuadLayer := (.node layer8x5Part0370 layer8x5Part0377)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0379 : QuadLayer := (.node layer8x5Part0363 layer8x5Part0378)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0380 : QuadLayer := (.node layer8x5Part0348 layer8x5Part0379)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0381 : QuadLayer := (.node layer8x5Part0317 layer8x5Part0380)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0382 : QuadLayer := (.leaf (sunMask% ["8z11178/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0383 : QuadLayer := (.leaf (sunMask% ["2z4815/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0384 : QuadLayer := (.node layer8x5Part0382 layer8x5Part0383)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0385 : QuadLayer := (.leaf (sunMask%
    ["8z4663/4z6514/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0386 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0387 : QuadLayer := (.node layer8x5Part0385 layer8x5Part0386)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0388 : QuadLayer := (.node layer8x5Part0384 layer8x5Part0387)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0389 : QuadLayer := (.leaf (sunMask% ["8z8440/4z6625/4z9398/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0390 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0391 : QuadLayer := (.node layer8x5Part0389 layer8x5Part0390)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0392 : QuadLayer := (.leaf (sunMask% ["4z514/4z2883/4z6514/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0393 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0394 : QuadLayer := (.node layer8x5Part0392 layer8x5Part0393)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0395 : QuadLayer := (.node layer8x5Part0391 layer8x5Part0394)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0396 : QuadLayer := (.node layer8x5Part0388 layer8x5Part0395)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0397 : QuadLayer := (.leaf (sunMask% ["2z28259/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0398 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0399 : QuadLayer := (.node layer8x5Part0397 layer8x5Part0398)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0400 : QuadLayer := (.leaf (sunMask% ["2z28259/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0401 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0402 : QuadLayer := (.node layer8x5Part0400 layer8x5Part0401)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0403 : QuadLayer := (.node layer8x5Part0399 layer8x5Part0402)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0404 : QuadLayer := (.leaf (sunMask% ["8z13286/8z11178/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0405 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0406 : QuadLayer := (.node layer8x5Part0404 layer8x5Part0405)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0407 : QuadLayer := (.leaf (sunMask% ["8z11178/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0408 : QuadLayer := (.leaf (sunMask% ["4z9810/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0409 : QuadLayer := (.node layer8x5Part0407 layer8x5Part0408)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0410 : QuadLayer := (.node layer8x5Part0406 layer8x5Part0409)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0411 : QuadLayer := (.node layer8x5Part0403 layer8x5Part0410)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0412 : QuadLayer := (.node layer8x5Part0396 layer8x5Part0411)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0413 : QuadLayer := (.leaf (sunMask% ["8z28866/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0414 : QuadLayer := (.leaf (sunMask% ["2z4815/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0415 : QuadLayer := (.node layer8x5Part0413 layer8x5Part0414)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0416 : QuadLayer := (.leaf (sunMask% ["4z9913/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0417 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0418 : QuadLayer := (.node layer8x5Part0416 layer8x5Part0417)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0419 : QuadLayer := (.node layer8x5Part0415 layer8x5Part0418)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0420 : QuadLayer := (.leaf (sunMask% ["4z16024/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0421 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0422 : QuadLayer := (.node layer8x5Part0420 layer8x5Part0421)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0423 : QuadLayer := (.leaf (sunMask% ["2z4649/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0424 : QuadLayer := (.leaf (sunMask% ["4z9810/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0425 : QuadLayer := (.node layer8x5Part0423 layer8x5Part0424)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0426 : QuadLayer := (.node layer8x5Part0422 layer8x5Part0425)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0427 : QuadLayer := (.node layer8x5Part0419 layer8x5Part0426)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0428 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0429 : QuadLayer := (.leaf (sunMask% ["8z1374/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0430 : QuadLayer := (.node layer8x5Part0428 layer8x5Part0429)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0431 : QuadLayer := (.leaf (sunMask%
    ["2z16399/1z11697/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0432 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0433 : QuadLayer := (.node layer8x5Part0431 layer8x5Part0432)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0434 : QuadLayer := (.node layer8x5Part0430 layer8x5Part0433)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0435 : QuadLayer := (.leaf (sunMask% ["4z8065/8z13507/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0436 : QuadLayer := (.leaf (sunMask% ["8z13507/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0437 : QuadLayer := (.node layer8x5Part0435 layer8x5Part0436)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0438 : QuadLayer := (.leaf (sunMask% ["4z8065/8z13507/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0439 : QuadLayer := (.leaf (sunMask% ["8z13507/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0440 : QuadLayer := (.node layer8x5Part0438 layer8x5Part0439)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0441 : QuadLayer := (.node layer8x5Part0437 layer8x5Part0440)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0442 : QuadLayer := (.node layer8x5Part0434 layer8x5Part0441)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0443 : QuadLayer := (.node layer8x5Part0427 layer8x5Part0442)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0444 : QuadLayer := (.node layer8x5Part0412 layer8x5Part0443)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0445 : QuadLayer := (.leaf (sunMask%
    ["8z19348/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0446 : QuadLayer := (.leaf (sunMask% ["1z27490/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0447 : QuadLayer := (.node layer8x5Part0445 layer8x5Part0446)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0448 : QuadLayer := (.leaf (sunMask% ["4z15938/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0449 : QuadLayer := (.leaf (sunMask% ["4z9290/2z6647/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0450 : QuadLayer := (.node layer8x5Part0448 layer8x5Part0449)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0451 : QuadLayer := (.node layer8x5Part0447 layer8x5Part0450)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0452 : QuadLayer := (.leaf (sunMask% ["8z19348/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0453 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0454 : QuadLayer := (.node layer8x5Part0452 layer8x5Part0453)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0455 : QuadLayer := (.leaf (sunMask% ["2z23144/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0456 : QuadLayer := (.leaf (sunMask% ["1z6495/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0457 : QuadLayer := (.node layer8x5Part0455 layer8x5Part0456)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0458 : QuadLayer := (.node layer8x5Part0454 layer8x5Part0457)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0459 : QuadLayer := (.node layer8x5Part0451 layer8x5Part0458)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0460 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0461 : QuadLayer := (.leaf (sunMask% ["1z27490/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0462 : QuadLayer := (.node layer8x5Part0460 layer8x5Part0461)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0463 : QuadLayer := (.leaf (sunMask% ["1z11697/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0464 : QuadLayer := (.leaf (sunMask% ["4z14518/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0465 : QuadLayer := (.node layer8x5Part0463 layer8x5Part0464)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0466 : QuadLayer := (.node layer8x5Part0462 layer8x5Part0465)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0467 : QuadLayer := (.leaf (sunMask% ["4z13014/4z8558/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0468 : QuadLayer := (.leaf (sunMask% ["8z1374/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0469 : QuadLayer := (.node layer8x5Part0467 layer8x5Part0468)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0470 : QuadLayer := (.leaf (sunMask% ["4z5634/4z7379/4z8558/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0471 : QuadLayer := (.leaf (sunMask%
    ["4z7379/4z8558/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0472 : QuadLayer := (.node layer8x5Part0470 layer8x5Part0471)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0473 : QuadLayer := (.node layer8x5Part0469 layer8x5Part0472)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0474 : QuadLayer := (.node layer8x5Part0466 layer8x5Part0473)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0475 : QuadLayer := (.node layer8x5Part0459 layer8x5Part0474)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0476 : QuadLayer := (.leaf (sunMask% ["8z10333/2z18872/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0477 : QuadLayer := (.leaf (sunMask% ["2z14852/4z4019/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0478 : QuadLayer := (.node layer8x5Part0476 layer8x5Part0477)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0479 : QuadLayer := (.leaf (sunMask% ["4z4019/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0480 : QuadLayer := (.leaf (sunMask% ["4z13462/4z1975/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0481 : QuadLayer := (.node layer8x5Part0479 layer8x5Part0480)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0482 : QuadLayer := (.node layer8x5Part0478 layer8x5Part0481)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0483 : QuadLayer := (.leaf (sunMask% ["2z10388/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0484 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0485 : QuadLayer := (.node layer8x5Part0483 layer8x5Part0484)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0486 : QuadLayer := (.leaf (sunMask% ["1z27542/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0487 : QuadLayer := (.leaf (sunMask% ["1z17797/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0488 : QuadLayer := (.node layer8x5Part0486 layer8x5Part0487)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0489 : QuadLayer := (.node layer8x5Part0485 layer8x5Part0488)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0490 : QuadLayer := (.node layer8x5Part0482 layer8x5Part0489)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0491 : QuadLayer := (.leaf (sunMask% ["2z18872/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0492 : QuadLayer := (.leaf (sunMask% ["2z13389/2z5482/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0493 : QuadLayer := (.node layer8x5Part0491 layer8x5Part0492)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0494 : QuadLayer := (.leaf (sunMask% ["2z16325/2z5482/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0495 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0496 : QuadLayer := (.node layer8x5Part0494 layer8x5Part0495)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0497 : QuadLayer := (.node layer8x5Part0493 layer8x5Part0496)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0498 : QuadLayer := (.leaf (sunMask%
    ["8z10083/2z16893/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0499 : QuadLayer := (.leaf (sunMask% ["8z21126/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0500 : QuadLayer := (.node layer8x5Part0498 layer8x5Part0499)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0501 : QuadLayer := (.leaf (sunMask%
    ["4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0502 : QuadLayer := (.leaf (sunMask% ["4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0503 : QuadLayer := (.node layer8x5Part0501 layer8x5Part0502)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0504 : QuadLayer := (.node layer8x5Part0500 layer8x5Part0503)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0505 : QuadLayer := (.node layer8x5Part0497 layer8x5Part0504)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0506 : QuadLayer := (.node layer8x5Part0490 layer8x5Part0505)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0507 : QuadLayer := (.node layer8x5Part0475 layer8x5Part0506)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0508 : QuadLayer := (.node layer8x5Part0444 layer8x5Part0507)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0509 : QuadLayer := (.node layer8x5Part0381 layer8x5Part0508)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0510 : QuadLayer := (.node layer8x5Part0254 layer8x5Part0509)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0511 : QuadLayer := (.leaf (sunMask% ["2z19122/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0512 : QuadLayer := (.leaf (sunMask% ["2z5482/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0513 : QuadLayer := (.node layer8x5Part0511 layer8x5Part0512)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0514 : QuadLayer := (.leaf (sunMask% ["2z5482/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0515 : QuadLayer := (.leaf (sunMask% ["1z18856/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0516 : QuadLayer := (.node layer8x5Part0514 layer8x5Part0515)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0517 : QuadLayer := (.node layer8x5Part0513 layer8x5Part0516)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0518 : QuadLayer := (.leaf (sunMask% ["4z9855/1z8803/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0519 : QuadLayer := (.leaf (sunMask% ["2z11519/8z3078/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0520 : QuadLayer := (.node layer8x5Part0518 layer8x5Part0519)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0521 : QuadLayer := (.leaf (sunMask% ["2z9580/4z9998/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0522 : QuadLayer := (.leaf (sunMask% ["1z5569/4z9998/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0523 : QuadLayer := (.node layer8x5Part0521 layer8x5Part0522)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0524 : QuadLayer := (.node layer8x5Part0520 layer8x5Part0523)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0525 : QuadLayer := (.node layer8x5Part0517 layer8x5Part0524)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0526 : QuadLayer := (.leaf (sunMask% ["4z17271/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0527 : QuadLayer := (.leaf (sunMask% ["4z17271/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0528 : QuadLayer := (.node layer8x5Part0526 layer8x5Part0527)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0529 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0530 : QuadLayer := (.leaf (sunMask% ["1z5475/4z17271/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0531 : QuadLayer := (.node layer8x5Part0529 layer8x5Part0530)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0532 : QuadLayer := (.node layer8x5Part0528 layer8x5Part0531)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0533 : QuadLayer := (.leaf (sunMask%
    ["2z13888/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0534 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0535 : QuadLayer := (.node layer8x5Part0533 layer8x5Part0534)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0536 : QuadLayer := (.leaf (sunMask% ["2z13888/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0537 : QuadLayer := (.leaf (sunMask%
    ["2z12122/2z1765/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0538 : QuadLayer := (.node layer8x5Part0536 layer8x5Part0537)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0539 : QuadLayer := (.node layer8x5Part0535 layer8x5Part0538)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0540 : QuadLayer := (.node layer8x5Part0532 layer8x5Part0539)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0541 : QuadLayer := (.node layer8x5Part0525 layer8x5Part0540)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0542 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0543 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0544 : QuadLayer := (.node layer8x5Part0542 layer8x5Part0543)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0545 : QuadLayer := (.leaf (sunMask% ["8z1567/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0546 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0547 : QuadLayer := (.node layer8x5Part0545 layer8x5Part0546)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0548 : QuadLayer := (.node layer8x5Part0544 layer8x5Part0547)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0549 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0550 : QuadLayer := (.leaf (sunMask%
    ["1z26897/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0551 : QuadLayer := (.node layer8x5Part0549 layer8x5Part0550)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0552 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0553 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0554 : QuadLayer := (.node layer8x5Part0552 layer8x5Part0553)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0555 : QuadLayer := (.node layer8x5Part0551 layer8x5Part0554)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0556 : QuadLayer := (.node layer8x5Part0548 layer8x5Part0555)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0557 : QuadLayer := (.leaf (sunMask%
    ["2z18625/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0558 : QuadLayer := (.leaf (sunMask% ["1z17447/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0559 : QuadLayer := (.node layer8x5Part0557 layer8x5Part0558)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0560 : QuadLayer := (.leaf (sunMask% ["1z17447/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0561 : QuadLayer := (.leaf (sunMask% ["8z18709/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0562 : QuadLayer := (.node layer8x5Part0560 layer8x5Part0561)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0563 : QuadLayer := (.node layer8x5Part0559 layer8x5Part0562)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0564 : QuadLayer := (.leaf (sunMask% ["8z22986/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0565 : QuadLayer := (.leaf (sunMask%
    ["1z17447/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0566 : QuadLayer := (.node layer8x5Part0564 layer8x5Part0565)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0567 : QuadLayer := (.leaf (sunMask% ["1z17447/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0568 : QuadLayer := (.leaf (sunMask% ["8z18709/"]))
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0569 : QuadLayer := (.node layer8x5Part0567 layer8x5Part0568)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0570 : QuadLayer := (.node layer8x5Part0566 layer8x5Part0569)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0571 : QuadLayer := (.node layer8x5Part0563 layer8x5Part0570)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0572 : QuadLayer := (.node layer8x5Part0556 layer8x5Part0571)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0573 : QuadLayer := (.node layer8x5Part0541 layer8x5Part0572)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0575 : QuadLayer := (.node layer8x5Part0573 layer8x5Part0574)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0577 : QuadLayer := (.node layer8x5Part0575 layer8x5Part0576)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0579 : QuadLayer := (.node layer8x5Part0577 layer8x5Part0578)
/-- Generated certificate helper. -/
noncomputable def layer8x5Part0580 : QuadLayer := (.node layer8x5Part0510 layer8x5Part0579)

/-- Generated certificate root. -/
noncomputable def L5 : QuadLayer := layer8x5Part0580

end Sun273568.Quad.Prune8
