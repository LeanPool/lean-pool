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

/-- Four-prime pruning layer `L3` for the quad layers8layer3 case. -/
noncomputable def layer8_3_part_0000 : QuadLayer := (.leaf (sunMask% ["2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0001 : QuadLayer := (.leaf (sunMask%
    ["1z978/20002z2170/2z20081/2z892/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0002 : QuadLayer := (.node layer8_3_part_0000 layer8_3_part_0001)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0003 : QuadLayer := (.leaf (sunMask%
    ["2z11144/2z892/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0004 : QuadLayer := (.leaf (sunMask% ["2z892/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0005 : QuadLayer := (.node layer8_3_part_0003 layer8_3_part_0004)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0006 : QuadLayer := (.node layer8_3_part_0002 layer8_3_part_0005)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0007 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0008 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0009 : QuadLayer := (.node layer8_3_part_0007 layer8_3_part_0008)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0010 : QuadLayer := (.leaf (sunMask% ["4z6085/4z1478/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0011 : QuadLayer := (.leaf (sunMask%
    ["8z2904/2z5219/2z11550/4z1478/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0012 : QuadLayer := (.node layer8_3_part_0010 layer8_3_part_0011)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0013 : QuadLayer := (.node layer8_3_part_0009 layer8_3_part_0012)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0014 : QuadLayer := (.node layer8_3_part_0006 layer8_3_part_0013)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0015 : QuadLayer := (.leaf (sunMask%
    ["2z5292/8z9170/4z8893/2z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0016 : QuadLayer := (.leaf (sunMask% ["4z10991/2z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0017 : QuadLayer := (.node layer8_3_part_0015 layer8_3_part_0016)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0018 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0019 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0020 : QuadLayer := (.node layer8_3_part_0018 layer8_3_part_0019)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0021 : QuadLayer := (.node layer8_3_part_0017 layer8_3_part_0020)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0022 : QuadLayer := (.leaf (sunMask% ["2z229/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0023 : QuadLayer := (.leaf (sunMask%
    ["4z8613/2z229/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0024 : QuadLayer := (.node layer8_3_part_0022 layer8_3_part_0023)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0025 : QuadLayer := (.leaf (sunMask%
    ["1z1087/4z1956/10001z16390/2z229/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0026 : QuadLayer := (.leaf (sunMask% ["2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0027 : QuadLayer := (.node layer8_3_part_0025 layer8_3_part_0026)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0028 : QuadLayer := (.node layer8_3_part_0024 layer8_3_part_0027)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0029 : QuadLayer := (.node layer8_3_part_0021 layer8_3_part_0028)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0030 : QuadLayer := (.node layer8_3_part_0014 layer8_3_part_0029)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0031 : QuadLayer := (.leaf (sunMask% ["8z25299/2z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0032 : QuadLayer := (.leaf (sunMask%
    ["8z14307/4z10991/2z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0033 : QuadLayer := (.node layer8_3_part_0031 layer8_3_part_0032)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0034 : QuadLayer := (.leaf (sunMask% ["2z8250/4z6085/4z1478/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0035 : QuadLayer := (.leaf (sunMask% ["2z14336/4z1478/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0036 : QuadLayer := (.node layer8_3_part_0034 layer8_3_part_0035)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0037 : QuadLayer := (.node layer8_3_part_0033 layer8_3_part_0036)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0038 : QuadLayer := (.leaf (sunMask% ["8z26241/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0039 : QuadLayer := (.leaf (sunMask% ["8z13436/2z12804/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0040 : QuadLayer := (.node layer8_3_part_0038 layer8_3_part_0039)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0041 : QuadLayer := (.leaf (sunMask% ["2z3010/2z12804/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0042 : QuadLayer := (.leaf (sunMask% ["2z15815/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0043 : QuadLayer := (.node layer8_3_part_0041 layer8_3_part_0042)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0044 : QuadLayer := (.node layer8_3_part_0040 layer8_3_part_0043)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0045 : QuadLayer := (.node layer8_3_part_0037 layer8_3_part_0044)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0046 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0047 : QuadLayer := (.leaf (sunMask% ["1z8708/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0048 : QuadLayer := (.node layer8_3_part_0046 layer8_3_part_0047)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0049 : QuadLayer := (.leaf (sunMask% ["2z868/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0050 : QuadLayer := (.leaf (sunMask%
    ["1z5546/8z1945/2z8724/1z8708/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0051 : QuadLayer := (.node layer8_3_part_0049 layer8_3_part_0050)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0052 : QuadLayer := (.node layer8_3_part_0048 layer8_3_part_0051)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0053 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0054 : QuadLayer := (.leaf (sunMask% ["1z27287/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0055 : QuadLayer := (.node layer8_3_part_0053 layer8_3_part_0054)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0056 : QuadLayer := (.leaf (sunMask%
    ["4z28497/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0057 : QuadLayer := (.leaf (sunMask%
    ["4z11063/2z653/8z16746/2z32/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0058 : QuadLayer := (.node layer8_3_part_0056 layer8_3_part_0057)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0059 : QuadLayer := (.node layer8_3_part_0055 layer8_3_part_0058)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0060 : QuadLayer := (.node layer8_3_part_0052 layer8_3_part_0059)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0061 : QuadLayer := (.node layer8_3_part_0045 layer8_3_part_0060)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0062 : QuadLayer := (.node layer8_3_part_0030 layer8_3_part_0061)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0063 : QuadLayer := (.leaf (sunMask%
    ["8z637/4z8727/1z11186/1z2964/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0064 : QuadLayer := (.leaf (sunMask%
    ["1z14151/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0065 : QuadLayer := (.node layer8_3_part_0063 layer8_3_part_0064)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0066 : QuadLayer := (.leaf (sunMask% ["4z22612/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0067 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0068 : QuadLayer := (.node layer8_3_part_0066 layer8_3_part_0067)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0069 : QuadLayer := (.node layer8_3_part_0065 layer8_3_part_0068)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0070 : QuadLayer := (.leaf (sunMask%
    ["4z219/2z1957/8z10245/4z10455/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0071 : QuadLayer := (.leaf (sunMask% ["2z2065/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0072 : QuadLayer := (.node layer8_3_part_0070 layer8_3_part_0071)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0073 : QuadLayer := (.leaf (sunMask% ["4z10455/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0074 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0075 : QuadLayer := (.node layer8_3_part_0073 layer8_3_part_0074)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0076 : QuadLayer := (.node layer8_3_part_0072 layer8_3_part_0075)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0077 : QuadLayer := (.node layer8_3_part_0069 layer8_3_part_0076)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0078 : QuadLayer := (.leaf (sunMask%
    ["4z14351/4z10455/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0079 : QuadLayer := (.leaf (sunMask% ["1z8708/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0080 : QuadLayer := (.node layer8_3_part_0078 layer8_3_part_0079)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0081 : QuadLayer := (.leaf (sunMask% ["4z10455/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0082 : QuadLayer := (.leaf (sunMask% ["4z16098/1z8708/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0083 : QuadLayer := (.node layer8_3_part_0081 layer8_3_part_0082)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0084 : QuadLayer := (.node layer8_3_part_0080 layer8_3_part_0083)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0085 : QuadLayer := (.leaf (sunMask% ["1z11858/4z2292/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0086 : QuadLayer := (.leaf (sunMask% ["1z14151/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0087 : QuadLayer := (.node layer8_3_part_0085 layer8_3_part_0086)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0088 : QuadLayer := (.leaf (sunMask% ["4z28497/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0089 : QuadLayer := (.leaf (sunMask%
    ["4z26204/4z2292/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0090 : QuadLayer := (.node layer8_3_part_0088 layer8_3_part_0089)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0091 : QuadLayer := (.node layer8_3_part_0087 layer8_3_part_0090)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0092 : QuadLayer := (.node layer8_3_part_0084 layer8_3_part_0091)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0093 : QuadLayer := (.node layer8_3_part_0077 layer8_3_part_0092)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0094 : QuadLayer := (.leaf (sunMask% ["4z26295/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0095 : QuadLayer := (.leaf (sunMask% ["4z25989/4z305/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0096 : QuadLayer := (.node layer8_3_part_0094 layer8_3_part_0095)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0097 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0098 : QuadLayer := (.leaf (sunMask%
    ["4z11145/1z5204/1z42/8z9901/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0099 : QuadLayer := (.node layer8_3_part_0097 layer8_3_part_0098)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0100 : QuadLayer := (.node layer8_3_part_0096 layer8_3_part_0099)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0101 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0102 : QuadLayer := (.leaf (sunMask% ["8z1649/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0103 : QuadLayer := (.node layer8_3_part_0101 layer8_3_part_0102)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0104 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0105 : QuadLayer := (.leaf (sunMask% ["2z29402/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0106 : QuadLayer := (.node layer8_3_part_0104 layer8_3_part_0105)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0107 : QuadLayer := (.node layer8_3_part_0103 layer8_3_part_0106)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0108 : QuadLayer := (.node layer8_3_part_0100 layer8_3_part_0107)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0109 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0110 : QuadLayer := (.leaf (sunMask%
    ["4z1848/8z8916/2000000002z3251/2z13936/8z1649/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0111 : QuadLayer := (.node layer8_3_part_0109 layer8_3_part_0110)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0112 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0113 : QuadLayer := (.leaf (sunMask%
    ["2z4251/1z5867/2z434/21z16963/2z1882/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0114 : QuadLayer := (.node layer8_3_part_0112 layer8_3_part_0113)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0115 : QuadLayer := (.node layer8_3_part_0111 layer8_3_part_0114)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0116 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0117 : QuadLayer := (.leaf (sunMask%
    ["8z594/8z71/4z3740/1z12254/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0118 : QuadLayer := (.node layer8_3_part_0116 layer8_3_part_0117)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0119 : QuadLayer := (.leaf (sunMask% ["1z12254/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0120 : QuadLayer := (.leaf (sunMask% ["1z8134/1z12254/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0121 : QuadLayer := (.node layer8_3_part_0119 layer8_3_part_0120)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0122 : QuadLayer := (.node layer8_3_part_0118 layer8_3_part_0121)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0123 : QuadLayer := (.node layer8_3_part_0115 layer8_3_part_0122)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0124 : QuadLayer := (.node layer8_3_part_0108 layer8_3_part_0123)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0125 : QuadLayer := (.node layer8_3_part_0093 layer8_3_part_0124)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0126 : QuadLayer := (.node layer8_3_part_0062 layer8_3_part_0125)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0127 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0128 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0129 : QuadLayer := (.node layer8_3_part_0127 layer8_3_part_0128)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0130 : QuadLayer := (.leaf (sunMask% ["2z1483/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0131 : QuadLayer := (.leaf (sunMask% ["1z25150/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0132 : QuadLayer := (.node layer8_3_part_0130 layer8_3_part_0131)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0133 : QuadLayer := (.node layer8_3_part_0129 layer8_3_part_0132)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0134 : QuadLayer := (.leaf (sunMask% ["2z22678/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0135 : QuadLayer := (.leaf (sunMask% ["2z15586/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0136 : QuadLayer := (.node layer8_3_part_0134 layer8_3_part_0135)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0137 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0138 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0139 : QuadLayer := (.node layer8_3_part_0137 layer8_3_part_0138)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0140 : QuadLayer := (.node layer8_3_part_0136 layer8_3_part_0139)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0141 : QuadLayer := (.node layer8_3_part_0133 layer8_3_part_0140)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0142 : QuadLayer := (.leaf (sunMask% ["2z9419/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0143 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0144 : QuadLayer := (.node layer8_3_part_0142 layer8_3_part_0143)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0145 : QuadLayer := (.leaf (sunMask% ["8z7953/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0146 : QuadLayer := (.leaf (sunMask% ["2z4377/2z5041/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0147 : QuadLayer := (.node layer8_3_part_0145 layer8_3_part_0146)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0148 : QuadLayer := (.node layer8_3_part_0144 layer8_3_part_0147)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0149 : QuadLayer := (.leaf (sunMask% ["2z5074/1z4344/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0150 : QuadLayer := (.leaf (sunMask% ["2z13151/8z184/1z4344/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0151 : QuadLayer := (.node layer8_3_part_0149 layer8_3_part_0150)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0152 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0153 : QuadLayer := (.leaf (sunMask% ["2z9419/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0154 : QuadLayer := (.node layer8_3_part_0152 layer8_3_part_0153)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0155 : QuadLayer := (.node layer8_3_part_0151 layer8_3_part_0154)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0156 : QuadLayer := (.node layer8_3_part_0148 layer8_3_part_0155)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0157 : QuadLayer := (.node layer8_3_part_0141 layer8_3_part_0156)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0158 : QuadLayer := (.leaf (sunMask%
    ["2z996/8z20670/4z4141/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0159 : QuadLayer := (.leaf (sunMask% ["2z17681/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0160 : QuadLayer := (.node layer8_3_part_0158 layer8_3_part_0159)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0161 : QuadLayer := (.leaf (sunMask%
    ["4z5497/1z9089/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0162 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0163 : QuadLayer := (.node layer8_3_part_0161 layer8_3_part_0162)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0164 : QuadLayer := (.node layer8_3_part_0160 layer8_3_part_0163)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0165 : QuadLayer := (.leaf (sunMask% ["1z1816/2z2527/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0166 : QuadLayer := (.leaf (sunMask% ["2z21464/1z1816/2z2527/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0167 : QuadLayer := (.node layer8_3_part_0165 layer8_3_part_0166)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0168 : QuadLayer := (.leaf (sunMask% ["1z21634/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0169 : QuadLayer := (.leaf (sunMask% ["2z2513/2z2527/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0170 : QuadLayer := (.node layer8_3_part_0168 layer8_3_part_0169)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0171 : QuadLayer := (.node layer8_3_part_0167 layer8_3_part_0170)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0172 : QuadLayer := (.node layer8_3_part_0164 layer8_3_part_0171)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0173 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0174 : QuadLayer := (.leaf
    0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0175 : QuadLayer := (.node layer8_3_part_0173 layer8_3_part_0174)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0176 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0177 : QuadLayer := (.leaf (sunMask% ["1z6592/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0178 : QuadLayer := (.node layer8_3_part_0176 layer8_3_part_0177)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0179 : QuadLayer := (.node layer8_3_part_0175 layer8_3_part_0178)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0180 : QuadLayer := (.leaf (sunMask%
    ["4z4141/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0181 : QuadLayer := (.leaf (sunMask% ["8z7551/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0182 : QuadLayer := (.node layer8_3_part_0180 layer8_3_part_0181)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0183 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0184 : QuadLayer := (.leaf (sunMask%
    ["1z6592/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0185 : QuadLayer := (.node layer8_3_part_0183 layer8_3_part_0184)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0186 : QuadLayer := (.node layer8_3_part_0182 layer8_3_part_0185)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0187 : QuadLayer := (.node layer8_3_part_0179 layer8_3_part_0186)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0188 : QuadLayer := (.node layer8_3_part_0172 layer8_3_part_0187)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0189 : QuadLayer := (.node layer8_3_part_0157 layer8_3_part_0188)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0190 : QuadLayer := (.leaf (sunMask% ["1z6125/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0191 : QuadLayer := (.leaf (sunMask% ["4z6810/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0192 : QuadLayer := (.node layer8_3_part_0190 layer8_3_part_0191)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0193 : QuadLayer := (.leaf (sunMask% ["1z326/8z10765/4z11166/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0194 : QuadLayer := (.leaf (sunMask%
    ["4z9102/2z753/2z5808/2z12130/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0195 : QuadLayer := (.node layer8_3_part_0193 layer8_3_part_0194)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0196 : QuadLayer := (.node layer8_3_part_0192 layer8_3_part_0195)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0197 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0198 : QuadLayer := (.leaf (sunMask%
    ["1z6297/4z10869/1z8664/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0199 : QuadLayer := (.node layer8_3_part_0197 layer8_3_part_0198)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0200 : QuadLayer := (.leaf (sunMask% ["1z6297/4z19534/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0201 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0202 : QuadLayer := (.node layer8_3_part_0200 layer8_3_part_0201)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0203 : QuadLayer := (.node layer8_3_part_0199 layer8_3_part_0202)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0204 : QuadLayer := (.node layer8_3_part_0196 layer8_3_part_0203)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0205 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0206 : QuadLayer := (.leaf (sunMask% ["8z20221/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0207 : QuadLayer := (.node layer8_3_part_0205 layer8_3_part_0206)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0208 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0209 : QuadLayer := (.leaf (sunMask% ["1z3078/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0210 : QuadLayer := (.node layer8_3_part_0208 layer8_3_part_0209)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0211 : QuadLayer := (.node layer8_3_part_0207 layer8_3_part_0210)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0212 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0213 : QuadLayer := (.leaf (sunMask%
    ["4z3850/8z3389/8z12293/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0214 : QuadLayer := (.node layer8_3_part_0212 layer8_3_part_0213)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0215 : QuadLayer := (.leaf (sunMask% ["4z19534/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0216 : QuadLayer := (.leaf (sunMask%
    ["4z28103/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0217 : QuadLayer := (.node layer8_3_part_0215 layer8_3_part_0216)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0218 : QuadLayer := (.node layer8_3_part_0214 layer8_3_part_0217)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0219 : QuadLayer := (.node layer8_3_part_0211 layer8_3_part_0218)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0220 : QuadLayer := (.node layer8_3_part_0204 layer8_3_part_0219)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0221 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0222 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0223 : QuadLayer := (.node layer8_3_part_0221 layer8_3_part_0222)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0224 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0225 : QuadLayer := (.leaf (sunMask% ["4z28103/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0226 : QuadLayer := (.node layer8_3_part_0224 layer8_3_part_0225)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0227 : QuadLayer := (.node layer8_3_part_0223 layer8_3_part_0226)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0228 : QuadLayer := (.leaf (sunMask% ["4z18422/1z9373/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0229 : QuadLayer := (.leaf (sunMask% ["8z12293/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0230 : QuadLayer := (.node layer8_3_part_0228 layer8_3_part_0229)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0231 : QuadLayer := (.leaf (sunMask% ["1z17753/8z4621/1z3456/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0232 : QuadLayer := (.leaf (sunMask% ["1z3078/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0233 : QuadLayer := (.node layer8_3_part_0231 layer8_3_part_0232)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0234 : QuadLayer := (.node layer8_3_part_0230 layer8_3_part_0233)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0235 : QuadLayer := (.node layer8_3_part_0227 layer8_3_part_0234)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0236 : QuadLayer := (.leaf (sunMask% ["1z8382/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0237 : QuadLayer := (.leaf (sunMask% ["1z15958/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0238 : QuadLayer := (.node layer8_3_part_0236 layer8_3_part_0237)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0239 : QuadLayer := (.leaf (sunMask% ["4z6754/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0240 : QuadLayer := (.leaf (sunMask%
    ["1z21039/4z6754/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0241 : QuadLayer := (.node layer8_3_part_0239 layer8_3_part_0240)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0242 : QuadLayer := (.node layer8_3_part_0238 layer8_3_part_0241)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0243 : QuadLayer := (.leaf (sunMask% ["1z8382/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0244 : QuadLayer := (.leaf (sunMask%
    ["4z17949/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0245 : QuadLayer := (.node layer8_3_part_0243 layer8_3_part_0244)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0246 : QuadLayer := (.leaf (sunMask% ["2z10315/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0247 : QuadLayer := (.leaf (sunMask%
    ["1z9844/4z17949/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0248 : QuadLayer := (.node layer8_3_part_0246 layer8_3_part_0247)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0249 : QuadLayer := (.node layer8_3_part_0245 layer8_3_part_0248)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0250 : QuadLayer := (.node layer8_3_part_0242 layer8_3_part_0249)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0251 : QuadLayer := (.node layer8_3_part_0235 layer8_3_part_0250)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0252 : QuadLayer := (.node layer8_3_part_0220 layer8_3_part_0251)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0253 : QuadLayer := (.node layer8_3_part_0189 layer8_3_part_0252)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0254 : QuadLayer := (.node layer8_3_part_0126 layer8_3_part_0253)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0255 : QuadLayer := (.leaf (sunMask% ["1z5339/4z1329/2z87/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0256 : QuadLayer := (.leaf (sunMask% ["1z8073/1z1113/4z17949/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0257 : QuadLayer := (.node layer8_3_part_0255 layer8_3_part_0256)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0258 : QuadLayer := (.leaf (sunMask% ["2z1853/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0259 : QuadLayer := (.leaf (sunMask% ["4z5100/4z16095/2z1853/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0260 : QuadLayer := (.node layer8_3_part_0258 layer8_3_part_0259)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0261 : QuadLayer := (.node layer8_3_part_0257 layer8_3_part_0260)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0262 : QuadLayer := (.leaf (sunMask% ["2z7018/2z1421/8z16531/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0263 : QuadLayer := (.leaf (sunMask% ["8z29690/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0264 : QuadLayer := (.node layer8_3_part_0262 layer8_3_part_0263)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0265 : QuadLayer := (.leaf (sunMask% ["1z18497/4z3986/1z2767/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0266 : QuadLayer := (.leaf (sunMask% ["8z10996/1z11938/4z6754/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0267 : QuadLayer := (.node layer8_3_part_0265 layer8_3_part_0266)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0268 : QuadLayer := (.node layer8_3_part_0264 layer8_3_part_0267)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0269 : QuadLayer := (.node layer8_3_part_0261 layer8_3_part_0268)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0270 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0271 : QuadLayer := (.leaf (sunMask% ["1z19063/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0272 : QuadLayer := (.node layer8_3_part_0270 layer8_3_part_0271)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0273 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0274 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0275 : QuadLayer := (.node layer8_3_part_0273 layer8_3_part_0274)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0276 : QuadLayer := (.node layer8_3_part_0272 layer8_3_part_0275)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0277 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0278 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0279 : QuadLayer := (.node layer8_3_part_0277 layer8_3_part_0278)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0280 : QuadLayer := (.leaf (sunMask% ["1z25252/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0281 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0282 : QuadLayer := (.node layer8_3_part_0280 layer8_3_part_0281)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0283 : QuadLayer := (.node layer8_3_part_0279 layer8_3_part_0282)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0284 : QuadLayer := (.node layer8_3_part_0276 layer8_3_part_0283)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0285 : QuadLayer := (.node layer8_3_part_0269 layer8_3_part_0284)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0286 : QuadLayer := (.leaf (sunMask% ["8z19763/4z7158/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0287 : QuadLayer := (.leaf (sunMask%
    ["8z27892/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0288 : QuadLayer := (.node layer8_3_part_0286 layer8_3_part_0287)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0289 : QuadLayer := (.leaf (sunMask% ["2z26190/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0290 : QuadLayer := (.leaf (sunMask% ["4z7158/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0291 : QuadLayer := (.node layer8_3_part_0289 layer8_3_part_0290)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0292 : QuadLayer := (.node layer8_3_part_0288 layer8_3_part_0291)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0293 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0294 : QuadLayer := (.leaf (sunMask% ["1z23281/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0295 : QuadLayer := (.node layer8_3_part_0293 layer8_3_part_0294)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0296 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0297 : QuadLayer := (.leaf (sunMask% ["1z23281/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0298 : QuadLayer := (.node layer8_3_part_0296 layer8_3_part_0297)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0299 : QuadLayer := (.node layer8_3_part_0295 layer8_3_part_0298)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0300 : QuadLayer := (.node layer8_3_part_0292 layer8_3_part_0299)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0301 : QuadLayer := (.leaf (sunMask% ["2z7992/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0302 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0303 : QuadLayer := (.node layer8_3_part_0301 layer8_3_part_0302)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0304 : QuadLayer := (.leaf (sunMask% ["2z26190/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0305 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0306 : QuadLayer := (.node layer8_3_part_0304 layer8_3_part_0305)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0307 : QuadLayer := (.node layer8_3_part_0303 layer8_3_part_0306)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0308 : QuadLayer := (.leaf (sunMask%
    ["2z7992/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0309 : QuadLayer := (.leaf (sunMask% ["2z12995/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0310 : QuadLayer := (.node layer8_3_part_0308 layer8_3_part_0309)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0311 : QuadLayer := (.leaf (sunMask% ["2z10529/8z2465/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0312 : QuadLayer := (.leaf (sunMask% ["2z17379/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0313 : QuadLayer := (.node layer8_3_part_0311 layer8_3_part_0312)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0314 : QuadLayer := (.node layer8_3_part_0310 layer8_3_part_0313)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0315 : QuadLayer := (.node layer8_3_part_0307 layer8_3_part_0314)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0316 : QuadLayer := (.node layer8_3_part_0300 layer8_3_part_0315)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0317 : QuadLayer := (.node layer8_3_part_0285 layer8_3_part_0316)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0318 : QuadLayer := (.leaf (sunMask%
    ["2z13836/4z3223/1z3934/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0319 : QuadLayer := (.leaf (sunMask% ["4z13692/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0320 : QuadLayer := (.node layer8_3_part_0318 layer8_3_part_0319)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0321 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0322 : QuadLayer := (.leaf (sunMask% ["2z10220/4z7158/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0323 : QuadLayer := (.node layer8_3_part_0321 layer8_3_part_0322)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0324 : QuadLayer := (.node layer8_3_part_0320 layer8_3_part_0323)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0325 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0326 : QuadLayer := (.leaf (sunMask%
    ["8z14896/2z12995/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0327 : QuadLayer := (.node layer8_3_part_0325 layer8_3_part_0326)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0328 : QuadLayer := (.leaf (sunMask% ["4z1063/2z3138/2z12995/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0329 : QuadLayer := (.leaf (sunMask%
    ["4z20876/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0330 : QuadLayer := (.node layer8_3_part_0328 layer8_3_part_0329)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0331 : QuadLayer := (.node layer8_3_part_0327 layer8_3_part_0330)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0332 : QuadLayer := (.node layer8_3_part_0324 layer8_3_part_0331)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0333 : QuadLayer := (.leaf (sunMask% ["1z29122/2z402/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0334 : QuadLayer := (.leaf (sunMask%
    ["4z6477/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0335 : QuadLayer := (.node layer8_3_part_0333 layer8_3_part_0334)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0336 : QuadLayer := (.leaf (sunMask% ["8z13604/4z6184/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0337 : QuadLayer := (.leaf (sunMask%
    ["2z5098/2z4446/4z2403/1z3780/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0338 : QuadLayer := (.node layer8_3_part_0336 layer8_3_part_0337)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0339 : QuadLayer := (.node layer8_3_part_0335 layer8_3_part_0338)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0340 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0341 : QuadLayer := (.leaf (sunMask%
    ["4z2750/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0342 : QuadLayer := (.node layer8_3_part_0340 layer8_3_part_0341)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0343 : QuadLayer := (.leaf (sunMask% ["8z5909/4z3433/4z2750/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0344 : QuadLayer := (.leaf (sunMask%
    ["4z6184/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0345 : QuadLayer := (.node layer8_3_part_0343 layer8_3_part_0344)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0346 : QuadLayer := (.node layer8_3_part_0342 layer8_3_part_0345)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0347 : QuadLayer := (.node layer8_3_part_0339 layer8_3_part_0346)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0348 : QuadLayer := (.node layer8_3_part_0332 layer8_3_part_0347)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0349 : QuadLayer := (.leaf (sunMask% ["8z13304/1z2422/2z10906/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0350 : QuadLayer := (.leaf (sunMask%
    ["8z15727/2z2574/4z2610/2z335/4z5384/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0351 : QuadLayer := (.node layer8_3_part_0349 layer8_3_part_0350)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0352 : QuadLayer := (.leaf (sunMask%
    ["8z13304/1z2422/2z10906/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0353 : QuadLayer := (.leaf (sunMask% ["8z26634/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0354 : QuadLayer := (.node layer8_3_part_0352 layer8_3_part_0353)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0355 : QuadLayer := (.node layer8_3_part_0351 layer8_3_part_0354)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0356 : QuadLayer := (.leaf (sunMask% ["8z14714/2z11919/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0357 : QuadLayer := (.leaf (sunMask%
    ["8z2401/1z17754/4z6074/2z402/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0358 : QuadLayer := (.node layer8_3_part_0356 layer8_3_part_0357)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0359 : QuadLayer := (.leaf (sunMask% ["8z26634/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0360 : QuadLayer := (.leaf (sunMask% ["8z20091/8z6542/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0361 : QuadLayer := (.node layer8_3_part_0359 layer8_3_part_0360)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0362 : QuadLayer := (.node layer8_3_part_0358 layer8_3_part_0361)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0363 : QuadLayer := (.node layer8_3_part_0355 layer8_3_part_0362)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0364 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0365 : QuadLayer := (.leaf (sunMask% ["1z11193/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0366 : QuadLayer := (.node layer8_3_part_0364 layer8_3_part_0365)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0367 : QuadLayer := (.leaf (sunMask% ["1z26529/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0368 : QuadLayer := (.leaf (sunMask% ["2z13170/1z2559/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0369 : QuadLayer := (.node layer8_3_part_0367 layer8_3_part_0368)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0370 : QuadLayer := (.node layer8_3_part_0366 layer8_3_part_0369)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0371 : QuadLayer := (.leaf (sunMask% ["4z14995/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0372 : QuadLayer := (.leaf (sunMask% ["1z21481/4z2750/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0373 : QuadLayer := (.node layer8_3_part_0371 layer8_3_part_0372)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0374 : QuadLayer := (.leaf (sunMask% ["1z7737/1z10578/4z2750/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0375 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0376 : QuadLayer := (.node layer8_3_part_0374 layer8_3_part_0375)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0377 : QuadLayer := (.node layer8_3_part_0373 layer8_3_part_0376)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0378 : QuadLayer := (.node layer8_3_part_0370 layer8_3_part_0377)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0379 : QuadLayer := (.node layer8_3_part_0363 layer8_3_part_0378)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0380 : QuadLayer := (.node layer8_3_part_0348 layer8_3_part_0379)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0381 : QuadLayer := (.node layer8_3_part_0317 layer8_3_part_0380)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0382 : QuadLayer := (.leaf (sunMask% ["8z11178/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0383 : QuadLayer := (.leaf (sunMask% ["2z4815/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0384 : QuadLayer := (.node layer8_3_part_0382 layer8_3_part_0383)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0385 : QuadLayer := (.leaf (sunMask% ["8z4546/2z116/4z6514/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0386 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0387 : QuadLayer := (.node layer8_3_part_0385 layer8_3_part_0386)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0388 : QuadLayer := (.node layer8_3_part_0384 layer8_3_part_0387)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0389 : QuadLayer := (.leaf (sunMask%
    ["8z8440/4z6625/4z5871/1z3526/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0390 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0391 : QuadLayer := (.node layer8_3_part_0389 layer8_3_part_0390)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0392 : QuadLayer := (.leaf (sunMask%
    ["2z14383/4z514/4z2883/4z6514/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0393 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0394 : QuadLayer := (.node layer8_3_part_0392 layer8_3_part_0393)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0395 : QuadLayer := (.node layer8_3_part_0391 layer8_3_part_0394)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0396 : QuadLayer := (.node layer8_3_part_0388 layer8_3_part_0395)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0397 : QuadLayer := (.leaf (sunMask% ["2z28259/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0398 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0399 : QuadLayer := (.node layer8_3_part_0397 layer8_3_part_0398)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0400 : QuadLayer := (.leaf (sunMask% ["2z28259/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0401 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0402 : QuadLayer := (.node layer8_3_part_0400 layer8_3_part_0401)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0403 : QuadLayer := (.node layer8_3_part_0399 layer8_3_part_0402)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0404 : QuadLayer := (.leaf (sunMask% ["8z2182/8z11103/8z11178/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0405 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0406 : QuadLayer := (.node layer8_3_part_0404 layer8_3_part_0405)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0407 : QuadLayer := (.leaf (sunMask% ["8z11178/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0408 : QuadLayer := (.leaf (sunMask% ["4z9810/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0409 : QuadLayer := (.node layer8_3_part_0407 layer8_3_part_0408)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0410 : QuadLayer := (.node layer8_3_part_0406 layer8_3_part_0409)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0411 : QuadLayer := (.node layer8_3_part_0403 layer8_3_part_0410)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0412 : QuadLayer := (.node layer8_3_part_0396 layer8_3_part_0411)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0413 : QuadLayer := (.leaf (sunMask% ["8z15108/8z13757/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0414 : QuadLayer := (.leaf (sunMask% ["2z4815/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0415 : QuadLayer := (.node layer8_3_part_0413 layer8_3_part_0414)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0416 : QuadLayer := (.leaf (sunMask% ["4z9913/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0417 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0418 : QuadLayer := (.node layer8_3_part_0416 layer8_3_part_0417)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0419 : QuadLayer := (.node layer8_3_part_0415 layer8_3_part_0418)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0420 : QuadLayer := (.leaf (sunMask% ["4z16024/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0421 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0422 : QuadLayer := (.node layer8_3_part_0420 layer8_3_part_0421)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0423 : QuadLayer := (.leaf (sunMask% ["4z23061/2z4649/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0424 : QuadLayer := (.leaf (sunMask% ["4z9810/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0425 : QuadLayer := (.node layer8_3_part_0423 layer8_3_part_0424)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0426 : QuadLayer := (.node layer8_3_part_0422 layer8_3_part_0425)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0427 : QuadLayer := (.node layer8_3_part_0419 layer8_3_part_0426)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0428 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0429 : QuadLayer := (.leaf (sunMask% ["8z1374/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0430 : QuadLayer := (.node layer8_3_part_0428 layer8_3_part_0429)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0431 : QuadLayer := (.leaf (sunMask%
    ["2z16399/1z11697/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0432 : QuadLayer := (.leaf (sunMask% ["4z8916/1z1638/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0433 : QuadLayer := (.node layer8_3_part_0431 layer8_3_part_0432)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0434 : QuadLayer := (.node layer8_3_part_0430 layer8_3_part_0433)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0435 : QuadLayer := (.leaf (sunMask%
    ["4z8065/8z7298/1z6208/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0436 : QuadLayer := (.leaf (sunMask%
    ["8z4400/2z30/8z2866/1z6208/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0437 : QuadLayer := (.node layer8_3_part_0435 layer8_3_part_0436)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0438 : QuadLayer := (.leaf (sunMask% ["4z3968/4z8065/8z13507/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0439 : QuadLayer := (.leaf (sunMask%
    ["1z358/1z569/88z20/4z13486/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0440 : QuadLayer := (.node layer8_3_part_0438 layer8_3_part_0439)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0441 : QuadLayer := (.node layer8_3_part_0437 layer8_3_part_0440)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0442 : QuadLayer := (.node layer8_3_part_0434 layer8_3_part_0441)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0443 : QuadLayer := (.node layer8_3_part_0427 layer8_3_part_0442)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0444 : QuadLayer := (.node layer8_3_part_0412 layer8_3_part_0443)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0445 : QuadLayer := (.leaf (sunMask% ["8z19348/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0446 : QuadLayer := (.leaf (sunMask%
    ["1z27490/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0447 : QuadLayer := (.node layer8_3_part_0445 layer8_3_part_0446)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0448 : QuadLayer := (.leaf (sunMask% ["4z15938/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0449 : QuadLayer := (.leaf (sunMask%
    ["4z9290/2z6647/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0450 : QuadLayer := (.node layer8_3_part_0448 layer8_3_part_0449)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0451 : QuadLayer := (.node layer8_3_part_0447 layer8_3_part_0450)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0452 : QuadLayer := (.leaf (sunMask% ["8z19348/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0453 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0454 : QuadLayer := (.node layer8_3_part_0452 layer8_3_part_0453)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0455 : QuadLayer := (.leaf (sunMask% ["2z23144/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0456 : QuadLayer := (.leaf (sunMask% ["1z6495/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0457 : QuadLayer := (.node layer8_3_part_0455 layer8_3_part_0456)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0458 : QuadLayer := (.node layer8_3_part_0454 layer8_3_part_0457)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0459 : QuadLayer := (.node layer8_3_part_0451 layer8_3_part_0458)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0460 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0461 : QuadLayer := (.leaf (sunMask% ["1z21281/1z6208/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0462 : QuadLayer := (.node layer8_3_part_0460 layer8_3_part_0461)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0463 : QuadLayer := (.leaf (sunMask% ["1z11697/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0464 : QuadLayer := (.leaf (sunMask% ["8z13359/4z14518/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0465 : QuadLayer := (.node layer8_3_part_0463 layer8_3_part_0464)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0466 : QuadLayer := (.node layer8_3_part_0462 layer8_3_part_0465)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0467 : QuadLayer := (.leaf (sunMask% ["4z13014/4z8558/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0468 : QuadLayer := (.leaf (sunMask% ["8z1374/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0469 : QuadLayer := (.node layer8_3_part_0467 layer8_3_part_0468)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0470 : QuadLayer := (.leaf (sunMask% ["4z5634/4z7379/4z8558/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0471 : QuadLayer := (.leaf (sunMask% ["4z7379/4z8558/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0472 : QuadLayer := (.node layer8_3_part_0470 layer8_3_part_0471)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0473 : QuadLayer := (.node layer8_3_part_0469 layer8_3_part_0472)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0474 : QuadLayer := (.node layer8_3_part_0466 layer8_3_part_0473)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0475 : QuadLayer := (.node layer8_3_part_0459 layer8_3_part_0474)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0476 : QuadLayer := (.leaf (sunMask%
    ["8z10333/2z18872/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0477 : QuadLayer := (.leaf (sunMask% ["2z14852/4z4019/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0478 : QuadLayer := (.node layer8_3_part_0476 layer8_3_part_0477)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0479 : QuadLayer := (.leaf (sunMask%
    ["4z4019/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0480 : QuadLayer := (.leaf (sunMask% ["4z4361/4z9100/4z1975/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0481 : QuadLayer := (.node layer8_3_part_0479 layer8_3_part_0480)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0482 : QuadLayer := (.node layer8_3_part_0478 layer8_3_part_0481)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0483 : QuadLayer := (.leaf (sunMask%
    ["2z10388/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0484 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0485 : QuadLayer := (.node layer8_3_part_0483 layer8_3_part_0484)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0486 : QuadLayer := (.leaf (sunMask% ["1z11670/8z15871/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0487 : QuadLayer := (.leaf (sunMask%
    ["1z17797/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0488 : QuadLayer := (.node layer8_3_part_0486 layer8_3_part_0487)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0489 : QuadLayer := (.node layer8_3_part_0485 layer8_3_part_0488)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0490 : QuadLayer := (.node layer8_3_part_0482 layer8_3_part_0489)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0491 : QuadLayer := (.leaf (sunMask% ["2z18872/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0492 : QuadLayer := (.leaf (sunMask%
    ["2z13389/2z5482/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0493 : QuadLayer := (.node layer8_3_part_0491 layer8_3_part_0492)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0494 : QuadLayer := (.leaf (sunMask% ["2z10731/4z5593/2z5482/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0495 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0496 : QuadLayer := (.node layer8_3_part_0494 layer8_3_part_0495)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0497 : QuadLayer := (.node layer8_3_part_0493 layer8_3_part_0496)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0498 : QuadLayer := (.leaf (sunMask%
    ["8z10083/2z4995/1z6571/4z5325/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0499 : QuadLayer := (.leaf (sunMask%
    ["8z21126/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0500 : QuadLayer := (.node layer8_3_part_0498 layer8_3_part_0499)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0501 : QuadLayer := (.leaf (sunMask% ["4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0502 : QuadLayer := (.leaf (sunMask%
    ["4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0503 : QuadLayer := (.node layer8_3_part_0501 layer8_3_part_0502)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0504 : QuadLayer := (.node layer8_3_part_0500 layer8_3_part_0503)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0505 : QuadLayer := (.node layer8_3_part_0497 layer8_3_part_0504)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0506 : QuadLayer := (.node layer8_3_part_0490 layer8_3_part_0505)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0507 : QuadLayer := (.node layer8_3_part_0475 layer8_3_part_0506)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0508 : QuadLayer := (.node layer8_3_part_0444 layer8_3_part_0507)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0509 : QuadLayer := (.node layer8_3_part_0381 layer8_3_part_0508)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0510 : QuadLayer := (.node layer8_3_part_0254 layer8_3_part_0509)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0511 : QuadLayer := (.leaf (sunMask% ["2z19122/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0512 : QuadLayer := (.leaf (sunMask%
    ["1z8643/2z3331/2z954/1z1195/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0513 : QuadLayer := (.node layer8_3_part_0511 layer8_3_part_0512)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0514 : QuadLayer := (.leaf (sunMask% ["2z5482/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0515 : QuadLayer := (.leaf (sunMask% ["1z18856/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0516 : QuadLayer := (.node layer8_3_part_0514 layer8_3_part_0515)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0517 : QuadLayer := (.node layer8_3_part_0513 layer8_3_part_0516)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0518 : QuadLayer := (.leaf (sunMask%
    ["2z1857/4z9855/1z8803/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0519 : QuadLayer := (.leaf (sunMask%
    ["8z8021/2z11519/8z3078/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0520 : QuadLayer := (.node layer8_3_part_0518 layer8_3_part_0519)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0521 : QuadLayer := (.leaf (sunMask%
    ["6z5936/8z3643/4z4240/2z5757/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0522 : QuadLayer := (.leaf (sunMask%
    ["1z5569/4z9895/2z102/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0523 : QuadLayer := (.node layer8_3_part_0521 layer8_3_part_0522)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0524 : QuadLayer := (.node layer8_3_part_0520 layer8_3_part_0523)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0525 : QuadLayer := (.node layer8_3_part_0517 layer8_3_part_0524)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0526 : QuadLayer := (.leaf (sunMask% ["4z17271/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0527 : QuadLayer := (.leaf (sunMask% ["4z12631/4z17271/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0528 : QuadLayer := (.node layer8_3_part_0526 layer8_3_part_0527)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0529 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0530 : QuadLayer := (.leaf (sunMask%
    ["4z7155/1z5475/4z17271/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0531 : QuadLayer := (.node layer8_3_part_0529 layer8_3_part_0530)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0532 : QuadLayer := (.node layer8_3_part_0528 layer8_3_part_0531)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0533 : QuadLayer := (.leaf (sunMask% ["2z13888/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0534 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0535 : QuadLayer := (.node layer8_3_part_0533 layer8_3_part_0534)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0536 : QuadLayer := (.leaf (sunMask% ["2z13680/1z207/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0537 : QuadLayer := (.leaf (sunMask% ["2z12122/2z1557/1z207/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0538 : QuadLayer := (.node layer8_3_part_0536 layer8_3_part_0537)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0539 : QuadLayer := (.node layer8_3_part_0535 layer8_3_part_0538)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0540 : QuadLayer := (.node layer8_3_part_0532 layer8_3_part_0539)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0541 : QuadLayer := (.node layer8_3_part_0525 layer8_3_part_0540)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0542 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0543 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0544 : QuadLayer := (.node layer8_3_part_0542 layer8_3_part_0543)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0545 : QuadLayer := (.leaf (sunMask%
    ["8z107/1z3806/8z1567/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0546 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0547 : QuadLayer := (.node layer8_3_part_0545 layer8_3_part_0546)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0548 : QuadLayer := (.node layer8_3_part_0544 layer8_3_part_0547)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0549 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0550 : QuadLayer := (.leaf (sunMask%
    ["1z217/4z12070/2z14608/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0551 : QuadLayer := (.node layer8_3_part_0549 layer8_3_part_0550)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0552 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0553 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0554 : QuadLayer := (.node layer8_3_part_0552 layer8_3_part_0553)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0555 : QuadLayer := (.node layer8_3_part_0551 layer8_3_part_0554)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0556 : QuadLayer := (.node layer8_3_part_0548 layer8_3_part_0555)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0557 : QuadLayer := (.leaf (sunMask% ["2z18625/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0558 : QuadLayer := (.leaf (sunMask% ["4z12455/1z14848/2z2598/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0559 : QuadLayer := (.node layer8_3_part_0557 layer8_3_part_0558)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0560 : QuadLayer := (.leaf (sunMask% ["1z17447/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0561 : QuadLayer := (.leaf (sunMask% ["8z18709/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0562 : QuadLayer := (.node layer8_3_part_0560 layer8_3_part_0561)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0563 : QuadLayer := (.node layer8_3_part_0559 layer8_3_part_0562)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0564 : QuadLayer := (.leaf (sunMask%
    ["8z22986/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0565 : QuadLayer := (.leaf (sunMask% ["1z17447/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0566 : QuadLayer := (.node layer8_3_part_0564 layer8_3_part_0565)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0567 : QuadLayer := (.leaf (sunMask%
    ["4z12126/1z17239/1z207/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0568 : QuadLayer := (.leaf (sunMask% ["8z18709/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0569 : QuadLayer := (.node layer8_3_part_0567 layer8_3_part_0568)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0570 : QuadLayer := (.node layer8_3_part_0566 layer8_3_part_0569)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0571 : QuadLayer := (.node layer8_3_part_0563 layer8_3_part_0570)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0572 : QuadLayer := (.node layer8_3_part_0556 layer8_3_part_0571)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0573 : QuadLayer := (.node layer8_3_part_0541 layer8_3_part_0572)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0575 : QuadLayer := (.node layer8_3_part_0573 layer8_3_part_0574)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0577 : QuadLayer := (.node layer8_3_part_0575 layer8_3_part_0576)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0579 : QuadLayer := (.node layer8_3_part_0577 layer8_3_part_0578)
/-- Generated certificate helper. -/
noncomputable def layer8_3_part_0580 : QuadLayer := (.node layer8_3_part_0510 layer8_3_part_0579)

/-- Generated certificate root. -/
noncomputable def L3 : QuadLayer := layer8_3_part_0580

end Sun273568.Quad.Prune8
