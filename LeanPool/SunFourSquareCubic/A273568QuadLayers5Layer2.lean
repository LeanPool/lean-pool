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

/-- Four-prime pruning layer `L2` for the quad layers5layer2 case. -/
noncomputable def layer5x2Part0000 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0001 : QuadLayer := (.leaf (sunMask%
    ["2z315/2z1889/400000801z290/2z6711/8z238/8z175/2z1443/2z1468/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0002 : QuadLayer := (.node layer5x2Part0000 layer5x2Part0001)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0003 : QuadLayer := (.leaf (sunMask%
    ["1z797/8z6566/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0004 : QuadLayer := (.leaf (sunMask%
    ["8z15/1z463/2z16/4z532/8z9302/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0005 : QuadLayer := (.node layer5x2Part0003 layer5x2Part0004)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0006 : QuadLayer := (.node layer5x2Part0002 layer5x2Part0005)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0007 : QuadLayer := (.leaf (sunMask% ["4z10329/1z1255/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0008 : QuadLayer := (.leaf (sunMask% ["2z137/az3146/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0009 : QuadLayer := (.node layer5x2Part0007 layer5x2Part0008)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0010 : QuadLayer := (.leaf (sunMask% ["5z2818/2z5018/4z3747/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0011 : QuadLayer := (.leaf (sunMask%
    ["8z1173/2z359/1z1485/2z4708/2z518/1z3538/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0012 : QuadLayer := (.node layer5x2Part0010 layer5x2Part0011)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0013 : QuadLayer := (.node layer5x2Part0009 layer5x2Part0012)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0014 : QuadLayer := (.node layer5x2Part0006 layer5x2Part0013)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0015 : QuadLayer := (.leaf (sunMask%
    ["1000000002z147/4z1736/2z7325/4z332/2z2248/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0016 : QuadLayer := (.leaf (sunMask%
    ["1z1457/1z10/8z6580/4z3751/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0017 : QuadLayer := (.node layer5x2Part0015 layer5x2Part0016)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0018 : QuadLayer := (.leaf (sunMask% ["28z136/2z2885/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0019 : QuadLayer := (.leaf (sunMask% ["8z9839/1z492/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0020 : QuadLayer := (.node layer5x2Part0018 layer5x2Part0019)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0021 : QuadLayer := (.node layer5x2Part0017 layer5x2Part0020)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0022 : QuadLayer := (.leaf (sunMask%
    ["2z1172/40004z893/1z22/2z10664/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0023 : QuadLayer := (.leaf (sunMask% ["2z585/1z5013/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0024 : QuadLayer := (.node layer5x2Part0022 layer5x2Part0023)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0025 : QuadLayer := (.leaf (sunMask%
    ["4z14/20001z259/2z2364/2z584/2z3831/8z1341/2z406/8z1297/2z1477/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0026 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0027 : QuadLayer := (.node layer5x2Part0025 layer5x2Part0026)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0028 : QuadLayer := (.node layer5x2Part0024 layer5x2Part0027)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0029 : QuadLayer := (.node layer5x2Part0021 layer5x2Part0028)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0030 : QuadLayer := (.node layer5x2Part0014 layer5x2Part0029)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0031 : QuadLayer := (.leaf (sunMask%
    ["1z377/2z758/2z2458/1z140/2z1191/4z2206/8z3534/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0032 : QuadLayer := (.leaf (sunMask%
    ["1z3736/2z2863/4z164/4z536/2z2120/4z1246/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0033 : QuadLayer := (.node layer5x2Part0031 layer5x2Part0032)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0034 : QuadLayer := (.leaf (sunMask%
    ["2z809/4z580/8z2232/2z1214/4z874/1z1921/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0035 : QuadLayer := (.leaf (sunMask%
    ["2z620/2z1085/2z1057/2z558/4z951/1z1054/2z4011/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0036 : QuadLayer := (.node layer5x2Part0034 layer5x2Part0035)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0037 : QuadLayer := (.node layer5x2Part0033 layer5x2Part0036)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0038 : QuadLayer := (.leaf (sunMask%
    ["2z343/1z53/1z666/2z17/1z3468/2z1406/8z3106/6z25/1z1275/2z2248/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0039 : QuadLayer := (.leaf certificateQuadLayers5Mask565)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0040 : QuadLayer := (.node layer5x2Part0038 layer5x2Part0039)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0041 : QuadLayer := (.leaf certificateQuadLayers5Mask566)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0042 : QuadLayer := (.leaf (sunMask%
    ["20000001z1425/2z483/4z33/4z2762/2z443/2z1084/2z1440/cz62/4z2553/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0043 : QuadLayer := (.node layer5x2Part0041 layer5x2Part0042)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0044 : QuadLayer := (.node layer5x2Part0040 layer5x2Part0043)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0045 : QuadLayer := (.node layer5x2Part0037 layer5x2Part0044)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0046 : QuadLayer := (.leaf (sunMask% ["1z224/2z12390/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0047 : QuadLayer := (.leaf certificateQuadLayers5Mask567)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0048 : QuadLayer := (.node layer5x2Part0046 layer5x2Part0047)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0049 : QuadLayer := (.leaf (sunMask%
    ["2z664/1z2919/1z1443/8z357/1z146/8z3524/8z66/8024z39/9z1748/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0050 : QuadLayer := (.leaf (sunMask%
    ["1z294/8z1483/1z483/8z441/8z1784/1z1073/1z6467/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0051 : QuadLayer := (.node layer5x2Part0049 layer5x2Part0050)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0052 : QuadLayer := (.node layer5x2Part0048 layer5x2Part0051)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0053 : QuadLayer := (.leaf (sunMask% ["2z152/4z6890/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0054 : QuadLayer := (.leaf (sunMask%
    ["2z630/1z1566/2z204/4z138/1z562/4z5935/1z1022/202z12/202z31/8z770/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0055 : QuadLayer := (.node layer5x2Part0053 layer5x2Part0054)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0056 : QuadLayer := (.leaf certificateQuadLayers5Mask568)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0057 : QuadLayer := (.leaf (sunMask%
    ["2z302/8z828/4z438/1z2126/1z1409/1z1628/2z5086/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0058 : QuadLayer := (.node layer5x2Part0056 layer5x2Part0057)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0059 : QuadLayer := (.node layer5x2Part0055 layer5x2Part0058)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0060 : QuadLayer := (.node layer5x2Part0052 layer5x2Part0059)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0061 : QuadLayer := (.node layer5x2Part0045 layer5x2Part0060)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0062 : QuadLayer := (.node layer5x2Part0030 layer5x2Part0061)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0063 : QuadLayer := (.leaf (sunMask%
    ["4z1260/2z552/4z1047/8z651/2z842/8z1810/1z5476/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0064 : QuadLayer := (.leaf certificateQuadLayers5Mask569)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0065 : QuadLayer := (.node layer5x2Part0063 layer5x2Part0064)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0066 : QuadLayer := (.leaf (sunMask%
    ["4z123/8z221/2z328/4z2008/8z5034/4z3377/88z11/22z24/2z1069/1z113/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0067 : QuadLayer := (.leaf (sunMask%
    ["1z235/2z5939/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0068 : QuadLayer := (.node layer5x2Part0066 layer5x2Part0067)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0069 : QuadLayer := (.node layer5x2Part0065 layer5x2Part0068)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0070 : QuadLayer := (.leaf (sunMask%
    ["2z906/1z85/4z896/8z2168/1z2805/1z986/1z4785/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0071 : QuadLayer := (.leaf (sunMask%
    ["4z2114/2z2762/4z129/1z336/2z1304/4z4753/20480000000012z127/2z99/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0072 : QuadLayer := (.node layer5x2Part0070 layer5x2Part0071)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0073 : QuadLayer := (.leaf certificateQuadLayers5Mask570)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0074 : QuadLayer := (.leaf (sunMask% ["2z202/1z8889/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0075 : QuadLayer := (.node layer5x2Part0073 layer5x2Part0074)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0076 : QuadLayer := (.node layer5x2Part0072 layer5x2Part0075)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0077 : QuadLayer := (.node layer5x2Part0069 layer5x2Part0076)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0078 : QuadLayer := (.leaf certificateQuadLayers5Mask571)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0079 : QuadLayer := (.leaf certificateQuadLayers5Mask572)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0080 : QuadLayer := (.node layer5x2Part0078 layer5x2Part0079)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0081 : QuadLayer := (.leaf certificateQuadLayers5Mask573)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0082 : QuadLayer := (.leaf certificateQuadLayers5Mask574)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0083 : QuadLayer := (.node layer5x2Part0081 layer5x2Part0082)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0084 : QuadLayer := (.node layer5x2Part0080 layer5x2Part0083)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0085 : QuadLayer := (.leaf certificateQuadLayers5Mask575)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0086 : QuadLayer := (.leaf (sunMask%
    ["2z707/4z344/4z455/3z53/1z1282/4z109/8z1243/4z601/1z3788/4z2292/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0087 : QuadLayer := (.node layer5x2Part0085 layer5x2Part0086)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0088 : QuadLayer := (.leaf (sunMask%
    ["6z33/4z1452/4z482/4z1055/8z2721/1z1358/1z242/4z138/4z1231/1z3940/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0089 : QuadLayer := (.leaf certificateQuadLayers5Mask576)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0090 : QuadLayer := (.node layer5x2Part0088 layer5x2Part0089)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0091 : QuadLayer := (.node layer5x2Part0087 layer5x2Part0090)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0092 : QuadLayer := (.node layer5x2Part0084 layer5x2Part0091)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0093 : QuadLayer := (.node layer5x2Part0077 layer5x2Part0092)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0094 : QuadLayer := (.leaf certificateQuadLayers5Mask577)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0095 : QuadLayer := (.leaf (sunMask% ["2z2025/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0096 : QuadLayer := (.node layer5x2Part0094 layer5x2Part0095)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0097 : QuadLayer := (.leaf (sunMask%
    ["2z1620/2z5418/4z1098/8z902/4z3187/4z121/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0098 : QuadLayer := (.leaf (sunMask%
    ["4z7895/4004z35/4z1465/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0099 : QuadLayer := (.node layer5x2Part0097 layer5x2Part0098)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0100 : QuadLayer := (.node layer5x2Part0096 layer5x2Part0099)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0101 : QuadLayer := (.leaf (sunMask% ["1z1688/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0102 : QuadLayer := (.leaf (sunMask%
    ["8z554/1z8680/8z426/4z1139/8z19/8z840/1z68/1z578/8z180/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0103 : QuadLayer := (.node layer5x2Part0101 layer5x2Part0102)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0104 : QuadLayer := (.leaf (sunMask%
    ["8z778/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0105 : QuadLayer := (.leaf (sunMask%
    ["4z304/1z3510/8z1802/4z485/4z64/1z897/4z25/4z110/1z659/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0106 : QuadLayer := (.node layer5x2Part0104 layer5x2Part0105)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0107 : QuadLayer := (.node layer5x2Part0103 layer5x2Part0106)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0108 : QuadLayer := (.node layer5x2Part0100 layer5x2Part0107)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0109 : QuadLayer := (.leaf certificateQuadLayers5Mask578)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0110 : QuadLayer := (.leaf certificateQuadLayers5Mask579)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0111 : QuadLayer := (.node layer5x2Part0109 layer5x2Part0110)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0112 : QuadLayer := (.leaf (sunMask%
    ["2z6418/4z579/az162/41z96/22z137/2z1496/2z272/404z10/8z184/2z3182/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0113 : QuadLayer := (.leaf certificateQuadLayers5Mask580)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0114 : QuadLayer := (.node layer5x2Part0112 layer5x2Part0113)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0115 : QuadLayer := (.node layer5x2Part0111 layer5x2Part0114)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0116 : QuadLayer := (.leaf (sunMask%
    ["8z852/1z2276/4z3153/4z334/4z869/1z1346/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0117 : QuadLayer := (.leaf (sunMask% ["2z5588/21z24/1z1114/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0118 : QuadLayer := (.node layer5x2Part0116 layer5x2Part0117)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0119 : QuadLayer := (.leaf certificateQuadLayers5Mask581)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0120 : QuadLayer := (.leaf (sunMask% ["1z3654/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0121 : QuadLayer := (.node layer5x2Part0119 layer5x2Part0120)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0122 : QuadLayer := (.node layer5x2Part0118 layer5x2Part0121)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0123 : QuadLayer := (.node layer5x2Part0115 layer5x2Part0122)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0124 : QuadLayer := (.node layer5x2Part0108 layer5x2Part0123)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0125 : QuadLayer := (.node layer5x2Part0093 layer5x2Part0124)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0126 : QuadLayer := (.node layer5x2Part0062 layer5x2Part0125)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0127 : QuadLayer := (.leaf (sunMask% ["8z6046/8z2811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0128 : QuadLayer := (.leaf certificateQuadLayers5Mask582)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0129 : QuadLayer := (.node layer5x2Part0127 layer5x2Part0128)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0130 : QuadLayer := (.leaf certificateQuadLayers5Mask583)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0131 : QuadLayer := (.leaf (sunMask%
    ["1z357/1z8680/4z2299/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0132 : QuadLayer := (.node layer5x2Part0130 layer5x2Part0131)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0133 : QuadLayer := (.node layer5x2Part0129 layer5x2Part0132)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0134 : QuadLayer := (.leaf certificateQuadLayers5Mask584)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0135 : QuadLayer := (.leaf (sunMask% ["2z611/1z2095/1z3323/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0136 : QuadLayer := (.node layer5x2Part0134 layer5x2Part0135)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0137 : QuadLayer := (.leaf (sunMask% ["2z1353/4z3935/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0138 : QuadLayer := (.leaf certificateQuadLayers5Mask585)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0139 : QuadLayer := (.node layer5x2Part0137 layer5x2Part0138)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0140 : QuadLayer := (.node layer5x2Part0136 layer5x2Part0139)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0141 : QuadLayer := (.node layer5x2Part0133 layer5x2Part0140)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0142 : QuadLayer := (.leaf certificateQuadLayers5Mask586)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0143 : QuadLayer := (.leaf (sunMask%
    ["8z2483/8z1102/1z2253/8z1146/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0144 : QuadLayer := (.node layer5x2Part0142 layer5x2Part0143)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0145 : QuadLayer := (.leaf (sunMask%
    ["2z1898/842z11/108z190/8z1955/2z618/48z2155/4z236/1z3412/1z294/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0146 : QuadLayer := (.leaf (sunMask%
    ["2z1673/402z17/8z2158/4z1576/4z2271/4z95/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0147 : QuadLayer := (.node layer5x2Part0145 layer5x2Part0146)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0148 : QuadLayer := (.node layer5x2Part0144 layer5x2Part0147)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0149 : QuadLayer := (.leaf (sunMask%
    ["8z4059/2z510/4z209/1z4728/4z483/8z910/8z734/2z237/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0150 : QuadLayer := (.leaf (sunMask%
    ["8z4570/4z4361/4z1661/4z1282/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0151 : QuadLayer := (.node layer5x2Part0149 layer5x2Part0150)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0152 : QuadLayer := (.leaf certificateQuadLayers5Mask587)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0153 : QuadLayer := (.leaf (sunMask%
    ["2z4028/4z1350/cz3587/5z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0154 : QuadLayer := (.node layer5x2Part0152 layer5x2Part0153)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0155 : QuadLayer := (.node layer5x2Part0151 layer5x2Part0154)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0156 : QuadLayer := (.node layer5x2Part0148 layer5x2Part0155)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0157 : QuadLayer := (.node layer5x2Part0141 layer5x2Part0156)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0158 : QuadLayer := (.leaf (sunMask%
    ["8z5793/2z6269/2z237/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0159 : QuadLayer := (.leaf certificateQuadLayers5Mask588)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0160 : QuadLayer := (.node layer5x2Part0158 layer5x2Part0159)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0161 : QuadLayer := (.leaf (sunMask%
    ["2z509/8z841/1z620/4z478/8z16/4z2358/2z6507/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0162 : QuadLayer := (.leaf (sunMask% ["2z7494/4z3840/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0163 : QuadLayer := (.node layer5x2Part0161 layer5x2Part0162)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0164 : QuadLayer := (.node layer5x2Part0160 layer5x2Part0163)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0165 : QuadLayer := (.leaf (sunMask%
    ["4z191/8z3387/8z2405/4z1662/1z475/4z568/4z43/8z2057/2z1273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0166 : QuadLayer := (.leaf (sunMask%
    ["8z1783/4z2649/2z3498/4z620/4z1655/4z1667/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0167 : QuadLayer := (.node layer5x2Part0165 layer5x2Part0166)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0168 : QuadLayer := (.leaf certificateQuadLayers5Mask589)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0169 : QuadLayer := (.leaf certificateQuadLayers5Mask590)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0170 : QuadLayer := (.node layer5x2Part0168 layer5x2Part0169)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0171 : QuadLayer := (.node layer5x2Part0167 layer5x2Part0170)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0172 : QuadLayer := (.node layer5x2Part0164 layer5x2Part0171)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0173 : QuadLayer := (.leaf (sunMask%
    ["8z5128/2z6507/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0174 : QuadLayer := (.leaf certificateQuadLayers5Mask591)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0175 : QuadLayer := (.node layer5x2Part0173 layer5x2Part0174)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0176 : QuadLayer := (.leaf certificateQuadLayers5Mask592)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0177 : QuadLayer := (.leaf (sunMask% ["2z205/1z4088/4z1626/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0178 : QuadLayer := (.node layer5x2Part0176 layer5x2Part0177)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0179 : QuadLayer := (.node layer5x2Part0175 layer5x2Part0178)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0180 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0181 : QuadLayer := (.leaf (sunMask% ["1z6128/2z2777/4z3942/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0182 : QuadLayer := (.node layer5x2Part0180 layer5x2Part0181)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0183 : QuadLayer := (.leaf certificateQuadLayers5Mask593)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0184 : QuadLayer := (.leaf (sunMask% ["2z10823/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0185 : QuadLayer := (.node layer5x2Part0183 layer5x2Part0184)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0186 : QuadLayer := (.node layer5x2Part0182 layer5x2Part0185)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0187 : QuadLayer := (.node layer5x2Part0179 layer5x2Part0186)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0188 : QuadLayer := (.node layer5x2Part0172 layer5x2Part0187)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0189 : QuadLayer := (.node layer5x2Part0157 layer5x2Part0188)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0190 : QuadLayer := (.leaf certificateQuadLayers5Mask594)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0191 : QuadLayer := (.leaf certificateQuadLayers5Mask595)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0192 : QuadLayer := (.node layer5x2Part0190 layer5x2Part0191)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0193 : QuadLayer := (.leaf certificateQuadLayers5Mask596)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0194 : QuadLayer := (.leaf certificateQuadLayers5Mask597)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0195 : QuadLayer := (.node layer5x2Part0193 layer5x2Part0194)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0196 : QuadLayer := (.node layer5x2Part0192 layer5x2Part0195)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0197 : QuadLayer := (.leaf (sunMask% ["1z594/4z4163/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0198 : QuadLayer := (.leaf (sunMask%
    ["8z1448/8z620/4z3673/2z935/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0199 : QuadLayer := (.node layer5x2Part0197 layer5x2Part0198)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0200 : QuadLayer := (.leaf (sunMask% ["44z6191/4z2186/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0201 : QuadLayer := (.leaf (sunMask% ["4z11568/2z308/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0202 : QuadLayer := (.node layer5x2Part0200 layer5x2Part0201)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0203 : QuadLayer := (.node layer5x2Part0199 layer5x2Part0202)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0204 : QuadLayer := (.node layer5x2Part0196 layer5x2Part0203)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0205 : QuadLayer := (.leaf (sunMask%
    ["2z1076/8z876/4z137/4z3274/1z194/8z25/1z419/1z1912/8z1619/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0206 : QuadLayer := (.leaf (sunMask%
    ["4z4954/1z2242/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0207 : QuadLayer := (.node layer5x2Part0205 layer5x2Part0206)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0208 : QuadLayer := (.leaf (sunMask%
    ["4z3228/1z224/4z31/2z84/4z1120/2z795/4z1102/2z2923/8z3466/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0209 : QuadLayer := (.leaf certificateQuadLayers5Mask598)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0210 : QuadLayer := (.node layer5x2Part0208 layer5x2Part0209)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0211 : QuadLayer := (.node layer5x2Part0207 layer5x2Part0210)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0212 : QuadLayer := (.leaf certificateQuadLayers5Mask599)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0213 : QuadLayer := (.leaf (sunMask% ["2z7780/8z1453/8z522/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0214 : QuadLayer := (.node layer5x2Part0212 layer5x2Part0213)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0215 : QuadLayer := (.leaf (sunMask%
    ["2z2401/2z3462/4z2186/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0216 : QuadLayer := (.leaf (sunMask% ["1z10976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0217 : QuadLayer := (.node layer5x2Part0215 layer5x2Part0216)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0218 : QuadLayer := (.node layer5x2Part0214 layer5x2Part0217)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0219 : QuadLayer := (.node layer5x2Part0211 layer5x2Part0218)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0220 : QuadLayer := (.node layer5x2Part0204 layer5x2Part0219)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0221 : QuadLayer := (.leaf (sunMask% ["2z6015/2z5449/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0222 : QuadLayer := (.leaf (sunMask% ["4z691/8z1985/8z5221/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0223 : QuadLayer := (.node layer5x2Part0221 layer5x2Part0222)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0224 : QuadLayer := (.leaf (sunMask%
    ["8z1355/1z3051/5z2497/8z1359/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0225 : QuadLayer := (.leaf (sunMask%
    ["201z1073/8z26/8z869/8z1547/1z1832/8z2661/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0226 : QuadLayer := (.node layer5x2Part0224 layer5x2Part0225)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0227 : QuadLayer := (.node layer5x2Part0223 layer5x2Part0226)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0228 : QuadLayer := (.leaf certificateQuadLayers5Mask600)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0229 : QuadLayer := (.leaf certificateQuadLayers5Mask601)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0230 : QuadLayer := (.node layer5x2Part0228 layer5x2Part0229)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0231 : QuadLayer := (.leaf certificateQuadLayers5Mask602)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0232 : QuadLayer := (.leaf certificateQuadLayers5Mask603)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0233 : QuadLayer := (.node layer5x2Part0231 layer5x2Part0232)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0234 : QuadLayer := (.node layer5x2Part0230 layer5x2Part0233)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0235 : QuadLayer := (.node layer5x2Part0227 layer5x2Part0234)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0236 : QuadLayer := (.leaf (sunMask%
    ["8z3215/4000000008z879/2z714/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0237 : QuadLayer := (.leaf (sunMask%
    ["1z43/2z53/200021z12/8z10494/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0238 : QuadLayer := (.node layer5x2Part0236 layer5x2Part0237)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0239 : QuadLayer := (.leaf certificateQuadLayers5Mask604)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0240 : QuadLayer := (.leaf (sunMask%
    ["4z2015/2z1431/1000008z268/420000000008z288/2z620/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0241 : QuadLayer := (.node layer5x2Part0239 layer5x2Part0240)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0242 : QuadLayer := (.node layer5x2Part0238 layer5x2Part0241)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0243 : QuadLayer := (.leaf (sunMask%
    ["1z7780/az1130/2z714/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0244 : QuadLayer := (.leaf certificateQuadLayers5Mask605)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0245 : QuadLayer := (.node layer5x2Part0243 layer5x2Part0244)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0246 : QuadLayer := (.leaf (sunMask%
    ["20008z208/4z11/400008z25/2z7062/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0247 : QuadLayer := (.leaf (sunMask%
    ["2z7286/4z1962/880000001z31/9z150/1z127/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0248 : QuadLayer := (.node layer5x2Part0246 layer5x2Part0247)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0249 : QuadLayer := (.node layer5x2Part0245 layer5x2Part0248)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0250 : QuadLayer := (.node layer5x2Part0242 layer5x2Part0249)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0251 : QuadLayer := (.node layer5x2Part0235 layer5x2Part0250)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0252 : QuadLayer := (.node layer5x2Part0220 layer5x2Part0251)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0253 : QuadLayer := (.node layer5x2Part0189 layer5x2Part0252)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0254 : QuadLayer := (.node layer5x2Part0126 layer5x2Part0253)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0255 : QuadLayer := (.leaf (sunMask%
    ["10200004z2032/1z1480/2z1140/1z5465/1z2377/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0256 : QuadLayer := (.leaf (sunMask%
    ["2z4001/8z17/4z2619/4z1172/1z2302/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0257 : QuadLayer := (.node layer5x2Part0255 layer5x2Part0256)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0258 : QuadLayer := (.leaf certificateQuadLayers5Mask606)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0259 : QuadLayer := (.leaf certificateQuadLayers5Mask607)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0260 : QuadLayer := (.node layer5x2Part0258 layer5x2Part0259)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0261 : QuadLayer := (.node layer5x2Part0257 layer5x2Part0260)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0262 : QuadLayer := (.leaf (sunMask%
    ["2z275/2z4151/6z43/4z852/2z3870/1z2198/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0263 : QuadLayer := (.leaf certificateQuadLayers5Mask608)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0264 : QuadLayer := (.node layer5x2Part0262 layer5x2Part0263)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0265 : QuadLayer := (.leaf (sunMask%
    ["4z22/1z3723/4z2203/1z548/1z2437/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0266 : QuadLayer := (.leaf certificateQuadLayers5Mask609)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0267 : QuadLayer := (.node layer5x2Part0265 layer5x2Part0266)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0268 : QuadLayer := (.node layer5x2Part0264 layer5x2Part0267)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0269 : QuadLayer := (.node layer5x2Part0261 layer5x2Part0268)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0270 : QuadLayer := (.leaf (sunMask%
    ["1z3698/1z2412/4z3717/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0271 : QuadLayer := (.leaf (sunMask% ["1z23/2z5140/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0272 : QuadLayer := (.node layer5x2Part0270 layer5x2Part0271)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0273 : QuadLayer := (.leaf (sunMask%
    ["2z6227/2z2725/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0274 : QuadLayer := (.leaf (sunMask%
    ["1z2399/2z223/1z216/8z5768/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0275 : QuadLayer := (.node layer5x2Part0273 layer5x2Part0274)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0276 : QuadLayer := (.node layer5x2Part0272 layer5x2Part0275)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0277 : QuadLayer := (.leaf (sunMask% ["8z4123/1z1766/4z3053/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0278 : QuadLayer := (.leaf (sunMask% ["1z2513/4z3562/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0279 : QuadLayer := (.node layer5x2Part0277 layer5x2Part0278)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0280 : QuadLayer := (.leaf (sunMask% ["cz9979/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0281 : QuadLayer := (.leaf (sunMask% ["2z198/8z67/1z3261/2z5514/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0282 : QuadLayer := (.node layer5x2Part0280 layer5x2Part0281)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0283 : QuadLayer := (.node layer5x2Part0279 layer5x2Part0282)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0284 : QuadLayer := (.node layer5x2Part0276 layer5x2Part0283)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0285 : QuadLayer := (.node layer5x2Part0269 layer5x2Part0284)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0286 : QuadLayer := (.leaf certificateQuadLayers5Mask610)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0287 : QuadLayer := (.leaf (sunMask%
    ["cz689/8z7448/2z4494/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0288 : QuadLayer := (.node layer5x2Part0286 layer5x2Part0287)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0289 : QuadLayer := (.leaf certificateQuadLayers5Mask611)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0290 : QuadLayer := (.leaf certificateQuadLayers5Mask612)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0291 : QuadLayer := (.node layer5x2Part0289 layer5x2Part0290)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0292 : QuadLayer := (.node layer5x2Part0288 layer5x2Part0291)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0293 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0294 : QuadLayer := (.leaf certificateQuadLayers5Mask613)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0295 : QuadLayer := (.node layer5x2Part0293 layer5x2Part0294)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0296 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0297 : QuadLayer := (.leaf certificateQuadLayers5Mask614)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0298 : QuadLayer := (.node layer5x2Part0296 layer5x2Part0297)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0299 : QuadLayer := (.node layer5x2Part0295 layer5x2Part0298)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0300 : QuadLayer := (.node layer5x2Part0292 layer5x2Part0299)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0301 : QuadLayer := (.leaf certificateQuadLayers5Mask615)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0302 : QuadLayer := (.leaf (sunMask% ["4z10048/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0303 : QuadLayer := (.node layer5x2Part0301 layer5x2Part0302)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0304 : QuadLayer := (.leaf certificateQuadLayers5Mask616)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0305 : QuadLayer := (.leaf (sunMask% ["8z7076/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0306 : QuadLayer := (.node layer5x2Part0304 layer5x2Part0305)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0307 : QuadLayer := (.node layer5x2Part0303 layer5x2Part0306)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0308 : QuadLayer := (.leaf certificateQuadLayers5Mask617)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0309 : QuadLayer := (.leaf certificateQuadLayers5Mask618)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0310 : QuadLayer := (.node layer5x2Part0308 layer5x2Part0309)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0311 : QuadLayer := (.leaf certificateQuadLayers5Mask619)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0312 : QuadLayer := (.leaf (sunMask%
    ["8000008z1787/8z4519/1z3069/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0313 : QuadLayer := (.node layer5x2Part0311 layer5x2Part0312)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0314 : QuadLayer := (.node layer5x2Part0310 layer5x2Part0313)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0315 : QuadLayer := (.node layer5x2Part0307 layer5x2Part0314)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0316 : QuadLayer := (.node layer5x2Part0300 layer5x2Part0315)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0317 : QuadLayer := (.node layer5x2Part0285 layer5x2Part0316)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0318 : QuadLayer := (.leaf certificateQuadLayers5Mask620)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0319 : QuadLayer := (.leaf (sunMask%
    ["101000008z1369/1z40/408z16/2z4072/4z327/4z4938/8z2326/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0320 : QuadLayer := (.node layer5x2Part0318 layer5x2Part0319)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0321 : QuadLayer := (.leaf (sunMask%
    ["4z1912/8z5231/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0322 : QuadLayer := (.leaf (sunMask%
    ["1z3594/4z248/2z226/2z137/2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0323 : QuadLayer := (.node layer5x2Part0321 layer5x2Part0322)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0324 : QuadLayer := (.node layer5x2Part0320 layer5x2Part0323)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0325 : QuadLayer := (.leaf (sunMask% ["8z1460/4z9040/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0326 : QuadLayer := (.leaf (sunMask%
    ["8z7983/8z1533/8z137/8z81/4z2707/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0327 : QuadLayer := (.node layer5x2Part0325 layer5x2Part0326)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0328 : QuadLayer := (.leaf certificateQuadLayers5Mask621)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0329 : QuadLayer := (.leaf (sunMask%
    ["4z203/4z3912/902z1875/1042z22/8z2916/8z3329/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0330 : QuadLayer := (.node layer5x2Part0328 layer5x2Part0329)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0331 : QuadLayer := (.node layer5x2Part0327 layer5x2Part0330)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0332 : QuadLayer := (.node layer5x2Part0324 layer5x2Part0331)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0333 : QuadLayer := (.leaf (sunMask%
    ["8z3518/100000000022004800000002z1418/1z865/4z5557/800008z438/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0334 : QuadLayer := (.leaf (sunMask%
    ["8z1288/1z1168/1z326/4z5371/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0335 : QuadLayer := (.node layer5x2Part0333 layer5x2Part0334)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0336 : QuadLayer := (.leaf certificateQuadLayers5Mask622)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0337 : QuadLayer := (.leaf (sunMask%
    ["4z26/4z644/5z50/1z4795/1z2712/1z4154/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0338 : QuadLayer := (.node layer5x2Part0336 layer5x2Part0337)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0339 : QuadLayer := (.node layer5x2Part0335 layer5x2Part0338)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0340 : QuadLayer := (.leaf (sunMask%
    ["8z762/8z539/8z420/2z798/4z364/2z826/8z3350/1z3752/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0341 : QuadLayer := (.leaf (sunMask%
    ["2z1999/8z3243/2z4716/4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0342 : QuadLayer := (.node layer5x2Part0340 layer5x2Part0341)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0343 : QuadLayer := (.leaf certificateQuadLayers5Mask623)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0344 : QuadLayer := (.leaf (sunMask%
    ["1z3410/1z4898/18z474/8z3678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0345 : QuadLayer := (.node layer5x2Part0343 layer5x2Part0344)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0346 : QuadLayer := (.node layer5x2Part0342 layer5x2Part0345)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0347 : QuadLayer := (.node layer5x2Part0339 layer5x2Part0346)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0348 : QuadLayer := (.node layer5x2Part0332 layer5x2Part0347)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0349 : QuadLayer := (.leaf (sunMask%
    ["1z4729/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0350 : QuadLayer := (.leaf (sunMask%
    ["4z480/1z620/102z68/4z2759/4z6101/4z31/2z383/4z110/2z746/2z294/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0351 : QuadLayer := (.node layer5x2Part0349 layer5x2Part0350)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0352 : QuadLayer := (.leaf (sunMask%
    ["4z4785/4z552/2z1015/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0353 : QuadLayer := (.leaf (sunMask% ["4z307/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0354 : QuadLayer := (.node layer5x2Part0352 layer5x2Part0353)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0355 : QuadLayer := (.node layer5x2Part0351 layer5x2Part0354)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0356 : QuadLayer := (.leaf (sunMask%
    ["2z9172/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0357 : QuadLayer := (.leaf certificateQuadLayers5Mask624)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0358 : QuadLayer := (.node layer5x2Part0356 layer5x2Part0357)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0359 : QuadLayer := (.leaf certificateQuadLayers5Mask625)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0360 : QuadLayer := (.leaf (sunMask% ["8z390/2004z633/2z8539/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0361 : QuadLayer := (.node layer5x2Part0359 layer5x2Part0360)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0362 : QuadLayer := (.node layer5x2Part0358 layer5x2Part0361)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0363 : QuadLayer := (.node layer5x2Part0355 layer5x2Part0362)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0364 : QuadLayer := (.leaf (sunMask%
    ["4z3405/1z476/8z1085/4z2176/2z2315/2z811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0365 : QuadLayer := (.leaf certificateQuadLayers5Mask626)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0366 : QuadLayer := (.node layer5x2Part0364 layer5x2Part0365)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0367 : QuadLayer := (.leaf certificateQuadLayers5Mask627)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0368 : QuadLayer := (.leaf (sunMask%
    ["4z3556/400000002z1671/108z367/1z6497/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0369 : QuadLayer := (.node layer5x2Part0367 layer5x2Part0368)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0370 : QuadLayer := (.node layer5x2Part0366 layer5x2Part0369)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0371 : QuadLayer := (.leaf (sunMask%
    ["8z2757/4z3533/200800012z635/88002z163/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0372 : QuadLayer := (.leaf (sunMask%
    ["2z206/1z191/2z69/2z496/2z6272/1z1802/1z2487/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0373 : QuadLayer := (.node layer5x2Part0371 layer5x2Part0372)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0374 : QuadLayer := (.leaf certificateQuadLayers5Mask628)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0375 : QuadLayer := (.leaf (sunMask%
    ["1000002z680/4z70/1z8630/8z3678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0376 : QuadLayer := (.node layer5x2Part0374 layer5x2Part0375)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0377 : QuadLayer := (.node layer5x2Part0373 layer5x2Part0376)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0378 : QuadLayer := (.node layer5x2Part0370 layer5x2Part0377)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0379 : QuadLayer := (.node layer5x2Part0363 layer5x2Part0378)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0380 : QuadLayer := (.node layer5x2Part0348 layer5x2Part0379)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0381 : QuadLayer := (.node layer5x2Part0317 layer5x2Part0380)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0382 : QuadLayer := (.leaf (sunMask%
    ["1z1677/4z499/4z548/4z9133/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0383 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0384 : QuadLayer := (.node layer5x2Part0382 layer5x2Part0383)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0385 : QuadLayer := (.leaf (sunMask%
    ["8z264/4z951/1z32/1z7440/2z707/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0386 : QuadLayer := (.leaf certificateQuadLayers5Mask629)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0387 : QuadLayer := (.node layer5x2Part0385 layer5x2Part0386)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0388 : QuadLayer := (.node layer5x2Part0384 layer5x2Part0387)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0389 : QuadLayer := (.leaf certificateQuadLayers5Mask630)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0390 : QuadLayer := (.leaf certificateQuadLayers5Mask631)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0391 : QuadLayer := (.node layer5x2Part0389 layer5x2Part0390)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0392 : QuadLayer := (.leaf certificateQuadLayers5Mask632)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0393 : QuadLayer := (.leaf certificateQuadLayers5Mask633)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0394 : QuadLayer := (.node layer5x2Part0392 layer5x2Part0393)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0395 : QuadLayer := (.node layer5x2Part0391 layer5x2Part0394)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0396 : QuadLayer := (.node layer5x2Part0388 layer5x2Part0395)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0397 : QuadLayer := (.leaf certificateQuadLayers5Mask634)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0398 : QuadLayer := (.leaf (sunMask% ["4z8511/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0399 : QuadLayer := (.node layer5x2Part0397 layer5x2Part0398)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0400 : QuadLayer := (.leaf certificateQuadLayers5Mask635)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0401 : QuadLayer := (.leaf (sunMask%
    ["4z4959/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0402 : QuadLayer := (.node layer5x2Part0400 layer5x2Part0401)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0403 : QuadLayer := (.node layer5x2Part0399 layer5x2Part0402)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0404 : QuadLayer := (.leaf (sunMask%
    ["2z22/1z3946/4z2383/1z5466/4z1282/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0405 : QuadLayer := (.leaf certificateQuadLayers5Mask636)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0406 : QuadLayer := (.node layer5x2Part0404 layer5x2Part0405)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0407 : QuadLayer := (.leaf (sunMask%
    ["4z1465/8z718/2z519/1z6428/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0408 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0409 : QuadLayer := (.node layer5x2Part0407 layer5x2Part0408)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0410 : QuadLayer := (.node layer5x2Part0406 layer5x2Part0409)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0411 : QuadLayer := (.node layer5x2Part0403 layer5x2Part0410)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0412 : QuadLayer := (.node layer5x2Part0396 layer5x2Part0411)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0413 : QuadLayer := (.leaf (sunMask%
    ["2z588/1z5795/8z1469/8z871/1z13/2z709/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0414 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0415 : QuadLayer := (.node layer5x2Part0413 layer5x2Part0414)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0416 : QuadLayer := (.leaf certificateQuadLayers5Mask637)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0417 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0418 : QuadLayer := (.node layer5x2Part0416 layer5x2Part0417)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0419 : QuadLayer := (.node layer5x2Part0415 layer5x2Part0418)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0420 : QuadLayer := (.leaf certificateQuadLayers5Mask638)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0421 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0422 : QuadLayer := (.node layer5x2Part0420 layer5x2Part0421)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0423 : QuadLayer := (.leaf (sunMask%
    ["4z1433/2z767/2z3233/1z15/2z706/1z544/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0424 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0425 : QuadLayer := (.node layer5x2Part0423 layer5x2Part0424)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0426 : QuadLayer := (.node layer5x2Part0422 layer5x2Part0425)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0427 : QuadLayer := (.node layer5x2Part0419 layer5x2Part0426)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0428 : QuadLayer := (.leaf (sunMask%
    ["4z5968/2z1648/4z1191/2z2309/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0429 : QuadLayer := (.leaf certificateQuadLayers5Mask639)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0430 : QuadLayer := (.node layer5x2Part0428 layer5x2Part0429)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0431 : QuadLayer := (.leaf (sunMask% ["8z108/4z5495/1z5528/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0432 : QuadLayer := (.leaf (sunMask%
    ["1z350/4z458/1400000008000000001z547/4z245/4z7522/4z3256/1z244/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0433 : QuadLayer := (.node layer5x2Part0431 layer5x2Part0432)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0434 : QuadLayer := (.node layer5x2Part0430 layer5x2Part0433)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0435 : QuadLayer := (.leaf certificateQuadLayers5Mask640)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0436 : QuadLayer := (.leaf certificateQuadLayers5Mask641)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0437 : QuadLayer := (.node layer5x2Part0435 layer5x2Part0436)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0438 : QuadLayer := (.leaf certificateQuadLayers5Mask642)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0439 : QuadLayer := (.leaf certificateQuadLayers5Mask643)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0440 : QuadLayer := (.node layer5x2Part0438 layer5x2Part0439)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0441 : QuadLayer := (.node layer5x2Part0437 layer5x2Part0440)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0442 : QuadLayer := (.node layer5x2Part0434 layer5x2Part0441)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0443 : QuadLayer := (.node layer5x2Part0427 layer5x2Part0442)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0444 : QuadLayer := (.node layer5x2Part0412 layer5x2Part0443)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0445 : QuadLayer := (.leaf certificateQuadLayers5Mask644)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0446 : QuadLayer := (.leaf (sunMask%
    ["1z2355/8z11/1z1821/8z2179/1z2308/4z14/1z3681/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0447 : QuadLayer := (.node layer5x2Part0445 layer5x2Part0446)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0448 : QuadLayer := (.leaf certificateQuadLayers5Mask645)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0449 : QuadLayer := (.leaf certificateQuadLayers5Mask646)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0450 : QuadLayer := (.node layer5x2Part0448 layer5x2Part0449)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0451 : QuadLayer := (.node layer5x2Part0447 layer5x2Part0450)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0452 : QuadLayer := (.leaf (sunMask%
    ["2z1909/2z673/1z565/8z1249/4z201/2z150/4z1228/2z1793/2z3493/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0453 : QuadLayer := (.leaf (sunMask%
    ["4z21/1z529/4z67/4z8511/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0454 : QuadLayer := (.node layer5x2Part0452 layer5x2Part0453)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0455 : QuadLayer := (.leaf certificateQuadLayers5Mask647)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0456 : QuadLayer := (.leaf (sunMask%
    ["1z391/1z244/4z275/4z2730/2z711/1z1039/4z624/1z24/2z2485/2z980/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0457 : QuadLayer := (.node layer5x2Part0455 layer5x2Part0456)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0458 : QuadLayer := (.node layer5x2Part0454 layer5x2Part0457)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0459 : QuadLayer := (.node layer5x2Part0451 layer5x2Part0458)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0460 : QuadLayer := (.leaf (sunMask% ["4z12970/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0461 : QuadLayer := (.leaf (sunMask% ["1z9735/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0462 : QuadLayer := (.node layer5x2Part0460 layer5x2Part0461)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0463 : QuadLayer := (.leaf certificateQuadLayers5Mask648)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0464 : QuadLayer := (.leaf (sunMask%
    ["8z28/4z1659/2z35/4z28/2z1495/1z3272/8z543/4z1567/8z542/1z3584/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0465 : QuadLayer := (.node layer5x2Part0463 layer5x2Part0464)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0466 : QuadLayer := (.node layer5x2Part0462 layer5x2Part0465)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0467 : QuadLayer := (.leaf certificateQuadLayers5Mask649)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0468 : QuadLayer := (.leaf certificateQuadLayers5Mask650)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0469 : QuadLayer := (.node layer5x2Part0467 layer5x2Part0468)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0470 : QuadLayer := (.leaf certificateQuadLayers5Mask651)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0471 : QuadLayer := (.leaf certificateQuadLayers5Mask652)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0472 : QuadLayer := (.node layer5x2Part0470 layer5x2Part0471)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0473 : QuadLayer := (.node layer5x2Part0469 layer5x2Part0472)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0474 : QuadLayer := (.node layer5x2Part0466 layer5x2Part0473)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0475 : QuadLayer := (.node layer5x2Part0459 layer5x2Part0474)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0476 : QuadLayer := (.leaf (sunMask% ["8z40/1z237/2z12256/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0477 : QuadLayer := (.leaf certificateQuadLayers5Mask653)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0478 : QuadLayer := (.node layer5x2Part0476 layer5x2Part0477)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0479 : QuadLayer := (.leaf certificateQuadLayers5Mask654)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0480 : QuadLayer := (.leaf (sunMask%
    ["9z38/4z137/4z6592/1z113/2z436/1z3518/1z928/4z286/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0481 : QuadLayer := (.node layer5x2Part0479 layer5x2Part0480)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0482 : QuadLayer := (.node layer5x2Part0478 layer5x2Part0481)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0483 : QuadLayer := (.leaf certificateQuadLayers5Mask655)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0484 : QuadLayer := (.leaf (sunMask%
    ["4z3511/1z5871/2z337/18z2706/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0485 : QuadLayer := (.node layer5x2Part0483 layer5x2Part0484)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0486 : QuadLayer := (.leaf (sunMask%
    ["8z683/8z392/8z726/2z3812/4004z511/1z2110/2z2478/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0487 : QuadLayer := (.leaf (sunMask%
    ["1z23/1z4760/2z274/1z317/8z441/1z1665/2z679/2z154/8z1513/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0488 : QuadLayer := (.node layer5x2Part0486 layer5x2Part0487)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0489 : QuadLayer := (.node layer5x2Part0485 layer5x2Part0488)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0490 : QuadLayer := (.node layer5x2Part0482 layer5x2Part0489)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0491 : QuadLayer := (.leaf (sunMask%
    ["2z33/4z1351/8z3247/1z2688/8z3716/2z1216/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0492 : QuadLayer := (.leaf (sunMask%
    ["2z186/2z107/2z860/2z828/1z2835/1z3607/4z4014/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0493 : QuadLayer := (.node layer5x2Part0491 layer5x2Part0492)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0494 : QuadLayer := (.leaf (sunMask%
    ["1z269/4z5115/808z11/1z3607/4z4014/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0495 : QuadLayer := (.leaf certificateQuadLayers5Mask656)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0496 : QuadLayer := (.node layer5x2Part0494 layer5x2Part0495)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0497 : QuadLayer := (.node layer5x2Part0493 layer5x2Part0496)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0498 : QuadLayer := (.leaf certificateQuadLayers5Mask657)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0499 : QuadLayer := (.leaf (sunMask% ["8z9702/4z1949/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0500 : QuadLayer := (.node layer5x2Part0498 layer5x2Part0499)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0501 : QuadLayer := (.leaf certificateQuadLayers5Mask658)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0502 : QuadLayer := (.leaf (sunMask% ["1z581/8z1723/1z1969/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0503 : QuadLayer := (.node layer5x2Part0501 layer5x2Part0502)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0504 : QuadLayer := (.node layer5x2Part0500 layer5x2Part0503)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0505 : QuadLayer := (.node layer5x2Part0497 layer5x2Part0504)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0506 : QuadLayer := (.node layer5x2Part0490 layer5x2Part0505)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0507 : QuadLayer := (.node layer5x2Part0475 layer5x2Part0506)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0508 : QuadLayer := (.node layer5x2Part0444 layer5x2Part0507)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0509 : QuadLayer := (.node layer5x2Part0381 layer5x2Part0508)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0510 : QuadLayer := (.node layer5x2Part0254 layer5x2Part0509)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0511 : QuadLayer := (.leaf (sunMask%
    ["2z2000/1z665/2z1114/1z3012/8z3010/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0512 : QuadLayer := (.leaf (sunMask%
    ["8z2027/4z247/28z1491/1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0513 : QuadLayer := (.node layer5x2Part0511 layer5x2Part0512)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0514 : QuadLayer := (.leaf (sunMask%
    ["8z3721/4z325/1z1414/1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0515 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0516 : QuadLayer := (.node layer5x2Part0514 layer5x2Part0515)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0517 : QuadLayer := (.node layer5x2Part0513 layer5x2Part0516)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0518 : QuadLayer := (.leaf (sunMask%
    ["1z689/2z1459/8z10/8z2047/2z207/1z141/3z1859/4z5654/8z433/8z512/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0519 : QuadLayer := (.leaf (sunMask%
    ["1z1758/8z194/18z1287/14z1385/4z302/8z620/8z251/1z59/4z2213/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0520 : QuadLayer := (.node layer5x2Part0518 layer5x2Part0519)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0521 : QuadLayer := (.leaf certificateQuadLayers5Mask659)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0522 : QuadLayer := (.leaf certificateQuadLayers5Mask660)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0523 : QuadLayer := (.node layer5x2Part0521 layer5x2Part0522)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0524 : QuadLayer := (.node layer5x2Part0520 layer5x2Part0523)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0525 : QuadLayer := (.node layer5x2Part0517 layer5x2Part0524)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0526 : QuadLayer := (.leaf (sunMask% ["2z6606/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0527 : QuadLayer := (.leaf certificateQuadLayers5Mask661)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0528 : QuadLayer := (.node layer5x2Part0526 layer5x2Part0527)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0529 : QuadLayer := (.leaf (sunMask%
    ["2z383/4z851/4z620/4z835/2z336/4z526/8z6026/8z3425/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0530 : QuadLayer := (.leaf (sunMask%
    ["cz40/2z924/8z3893/2z1724/1z2530/1z2588/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0531 : QuadLayer := (.node layer5x2Part0529 layer5x2Part0530)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0532 : QuadLayer := (.node layer5x2Part0528 layer5x2Part0531)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0533 : QuadLayer := (.leaf (sunMask% ["4z11876/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0534 : QuadLayer := (.leaf (sunMask%
    ["8z1030/2z275/2z714/8z76/2z1898/2z445/1z2114/4z2579/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0535 : QuadLayer := (.node layer5x2Part0533 layer5x2Part0534)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0536 : QuadLayer := (.leaf certificateQuadLayers5Mask662)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0537 : QuadLayer := (.leaf (sunMask%
    ["8z2402/8z1772/10001z23/2z872/1z3863/4z3439/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0538 : QuadLayer := (.node layer5x2Part0536 layer5x2Part0537)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0539 : QuadLayer := (.node layer5x2Part0535 layer5x2Part0538)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0540 : QuadLayer := (.node layer5x2Part0532 layer5x2Part0539)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0541 : QuadLayer := (.node layer5x2Part0525 layer5x2Part0540)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0542 : QuadLayer := (.leaf (sunMask% ["4z283/8z777/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0543 : QuadLayer := (.leaf (sunMask% ["2z8038/1z2333/2z750/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0544 : QuadLayer := (.node layer5x2Part0542 layer5x2Part0543)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0545 : QuadLayer := (.leaf certificateQuadLayers5Mask663)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0546 : QuadLayer := (.leaf (sunMask%
    ["2z5301/8z664/1z1886/4z3301/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0547 : QuadLayer := (.node layer5x2Part0545 layer5x2Part0546)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0548 : QuadLayer := (.node layer5x2Part0544 layer5x2Part0547)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0549 : QuadLayer := (.leaf (sunMask% ["2z1357/8z389/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0550 : QuadLayer := (.leaf certificateQuadLayers5Mask664)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0551 : QuadLayer := (.node layer5x2Part0549 layer5x2Part0550)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0552 : QuadLayer := (.leaf (sunMask% ["2z4141/8z2110/8z1610/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0553 : QuadLayer := (.leaf (sunMask%
    ["8z1574/4z731/4z5288/1z2519/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0554 : QuadLayer := (.node layer5x2Part0552 layer5x2Part0553)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0555 : QuadLayer := (.node layer5x2Part0551 layer5x2Part0554)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0556 : QuadLayer := (.node layer5x2Part0548 layer5x2Part0555)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0557 : QuadLayer := (.leaf (sunMask% ["1z11818/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0558 : QuadLayer := (.leaf (sunMask% ["1z3596/2z9208/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0559 : QuadLayer := (.node layer5x2Part0557 layer5x2Part0558)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0560 : QuadLayer := (.leaf (sunMask%
    ["1z2671/1z924/2z1002/4z8205/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0561 : QuadLayer := (.leaf (sunMask%
    ["1z5132/4z640/1z2628/8z1852/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0562 : QuadLayer := (.node layer5x2Part0560 layer5x2Part0561)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0563 : QuadLayer := (.node layer5x2Part0559 layer5x2Part0562)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0564 : QuadLayer := (.leaf (sunMask% ["4z6442/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0565 : QuadLayer := (.leaf (sunMask%
    ["1z1100/2z2495/2z4001/1z5206/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0566 : QuadLayer := (.node layer5x2Part0564 layer5x2Part0565)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0567 : QuadLayer := (.leaf (sunMask% ["1z3596/2z9208/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0568 : QuadLayer := (.leaf (sunMask%
    ["1z263/2z5467/8z2670/8z1852/"]))
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0569 : QuadLayer := (.node layer5x2Part0567 layer5x2Part0568)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0570 : QuadLayer := (.node layer5x2Part0566 layer5x2Part0569)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0571 : QuadLayer := (.node layer5x2Part0563 layer5x2Part0570)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0572 : QuadLayer := (.node layer5x2Part0556 layer5x2Part0571)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0573 : QuadLayer := (.node layer5x2Part0541 layer5x2Part0572)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0575 : QuadLayer := (.node layer5x2Part0573 layer5x2Part0574)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0577 : QuadLayer := (.node layer5x2Part0575 layer5x2Part0576)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0579 : QuadLayer := (.node layer5x2Part0577 layer5x2Part0578)
/-- Generated certificate helper. -/
noncomputable def layer5x2Part0580 : QuadLayer := (.node layer5x2Part0510 layer5x2Part0579)

/-- Generated certificate root. -/
noncomputable def L2 : QuadLayer := layer5x2Part0580

end Sun273568.Quad.Prune5
