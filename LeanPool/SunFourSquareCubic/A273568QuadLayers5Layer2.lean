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
noncomputable def layer5_2_part_0000 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0001 : QuadLayer := (.leaf (sunMask%
    ["2z315/2z1889/400000801z290/2z6711/8z238/8z175/2z1443/2z1468/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0002 : QuadLayer := (.node layer5_2_part_0000 layer5_2_part_0001)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0003 : QuadLayer := (.leaf (sunMask%
    ["1z797/8z6566/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0004 : QuadLayer := (.leaf (sunMask%
    ["8z15/1z463/2z16/4z532/8z9302/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0005 : QuadLayer := (.node layer5_2_part_0003 layer5_2_part_0004)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0006 : QuadLayer := (.node layer5_2_part_0002 layer5_2_part_0005)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0007 : QuadLayer := (.leaf (sunMask% ["4z10329/1z1255/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0008 : QuadLayer := (.leaf (sunMask% ["2z137/az3146/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0009 : QuadLayer := (.node layer5_2_part_0007 layer5_2_part_0008)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0010 : QuadLayer := (.leaf (sunMask% ["5z2818/2z5018/4z3747/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0011 : QuadLayer := (.leaf (sunMask%
    ["8z1173/2z359/1z1485/2z4708/2z518/1z3538/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0012 : QuadLayer := (.node layer5_2_part_0010 layer5_2_part_0011)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0013 : QuadLayer := (.node layer5_2_part_0009 layer5_2_part_0012)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0014 : QuadLayer := (.node layer5_2_part_0006 layer5_2_part_0013)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0015 : QuadLayer := (.leaf (sunMask%
    ["1000000002z147/4z1736/2z7325/4z332/2z2248/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0016 : QuadLayer := (.leaf (sunMask%
    ["1z1457/1z10/8z6580/4z3751/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0017 : QuadLayer := (.node layer5_2_part_0015 layer5_2_part_0016)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0018 : QuadLayer := (.leaf (sunMask% ["28z136/2z2885/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0019 : QuadLayer := (.leaf (sunMask% ["8z9839/1z492/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0020 : QuadLayer := (.node layer5_2_part_0018 layer5_2_part_0019)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0021 : QuadLayer := (.node layer5_2_part_0017 layer5_2_part_0020)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0022 : QuadLayer := (.leaf (sunMask%
    ["2z1172/40004z893/1z22/2z10664/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0023 : QuadLayer := (.leaf (sunMask% ["2z585/1z5013/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0024 : QuadLayer := (.node layer5_2_part_0022 layer5_2_part_0023)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0025 : QuadLayer := (.leaf (sunMask%
    ["4z14/20001z259/2z2364/2z584/2z3831/8z1341/2z406/8z1297/2z1477/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0026 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0027 : QuadLayer := (.node layer5_2_part_0025 layer5_2_part_0026)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0028 : QuadLayer := (.node layer5_2_part_0024 layer5_2_part_0027)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0029 : QuadLayer := (.node layer5_2_part_0021 layer5_2_part_0028)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0030 : QuadLayer := (.node layer5_2_part_0014 layer5_2_part_0029)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0031 : QuadLayer := (.leaf (sunMask%
    ["1z377/2z758/2z2458/1z140/2z1191/4z2206/8z3534/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0032 : QuadLayer := (.leaf (sunMask%
    ["1z3736/2z2863/4z164/4z536/2z2120/4z1246/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0033 : QuadLayer := (.node layer5_2_part_0031 layer5_2_part_0032)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0034 : QuadLayer := (.leaf (sunMask%
    ["2z809/4z580/8z2232/2z1214/4z874/1z1921/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0035 : QuadLayer := (.leaf (sunMask%
    ["2z620/2z1085/2z1057/2z558/4z951/1z1054/2z4011/1z1130/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0036 : QuadLayer := (.node layer5_2_part_0034 layer5_2_part_0035)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0037 : QuadLayer := (.node layer5_2_part_0033 layer5_2_part_0036)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0038 : QuadLayer := (.leaf (sunMask%
    ["2z343/1z53/1z666/2z17/1z3468/2z1406/8z3106/6z25/1z1275/2z2248/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0039 : QuadLayer := (.leaf certificateQuadLayers5Mask565)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0040 : QuadLayer := (.node layer5_2_part_0038 layer5_2_part_0039)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0041 : QuadLayer := (.leaf certificateQuadLayers5Mask566)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0042 : QuadLayer := (.leaf (sunMask%
    ["20000001z1425/2z483/4z33/4z2762/2z443/2z1084/2z1440/cz62/4z2553/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0043 : QuadLayer := (.node layer5_2_part_0041 layer5_2_part_0042)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0044 : QuadLayer := (.node layer5_2_part_0040 layer5_2_part_0043)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0045 : QuadLayer := (.node layer5_2_part_0037 layer5_2_part_0044)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0046 : QuadLayer := (.leaf (sunMask% ["1z224/2z12390/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0047 : QuadLayer := (.leaf certificateQuadLayers5Mask567)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0048 : QuadLayer := (.node layer5_2_part_0046 layer5_2_part_0047)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0049 : QuadLayer := (.leaf (sunMask%
    ["2z664/1z2919/1z1443/8z357/1z146/8z3524/8z66/8024z39/9z1748/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0050 : QuadLayer := (.leaf (sunMask%
    ["1z294/8z1483/1z483/8z441/8z1784/1z1073/1z6467/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0051 : QuadLayer := (.node layer5_2_part_0049 layer5_2_part_0050)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0052 : QuadLayer := (.node layer5_2_part_0048 layer5_2_part_0051)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0053 : QuadLayer := (.leaf (sunMask% ["2z152/4z6890/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0054 : QuadLayer := (.leaf (sunMask%
    ["2z630/1z1566/2z204/4z138/1z562/4z5935/1z1022/202z12/202z31/8z770/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0055 : QuadLayer := (.node layer5_2_part_0053 layer5_2_part_0054)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0056 : QuadLayer := (.leaf certificateQuadLayers5Mask568)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0057 : QuadLayer := (.leaf (sunMask%
    ["2z302/8z828/4z438/1z2126/1z1409/1z1628/2z5086/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0058 : QuadLayer := (.node layer5_2_part_0056 layer5_2_part_0057)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0059 : QuadLayer := (.node layer5_2_part_0055 layer5_2_part_0058)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0060 : QuadLayer := (.node layer5_2_part_0052 layer5_2_part_0059)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0061 : QuadLayer := (.node layer5_2_part_0045 layer5_2_part_0060)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0062 : QuadLayer := (.node layer5_2_part_0030 layer5_2_part_0061)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0063 : QuadLayer := (.leaf (sunMask%
    ["4z1260/2z552/4z1047/8z651/2z842/8z1810/1z5476/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0064 : QuadLayer := (.leaf certificateQuadLayers5Mask569)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0065 : QuadLayer := (.node layer5_2_part_0063 layer5_2_part_0064)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0066 : QuadLayer := (.leaf (sunMask%
    ["4z123/8z221/2z328/4z2008/8z5034/4z3377/88z11/22z24/2z1069/1z113/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0067 : QuadLayer := (.leaf (sunMask%
    ["1z235/2z5939/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0068 : QuadLayer := (.node layer5_2_part_0066 layer5_2_part_0067)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0069 : QuadLayer := (.node layer5_2_part_0065 layer5_2_part_0068)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0070 : QuadLayer := (.leaf (sunMask%
    ["2z906/1z85/4z896/8z2168/1z2805/1z986/1z4785/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0071 : QuadLayer := (.leaf (sunMask%
    ["4z2114/2z2762/4z129/1z336/2z1304/4z4753/20480000000012z127/2z99/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0072 : QuadLayer := (.node layer5_2_part_0070 layer5_2_part_0071)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0073 : QuadLayer := (.leaf certificateQuadLayers5Mask570)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0074 : QuadLayer := (.leaf (sunMask% ["2z202/1z8889/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0075 : QuadLayer := (.node layer5_2_part_0073 layer5_2_part_0074)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0076 : QuadLayer := (.node layer5_2_part_0072 layer5_2_part_0075)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0077 : QuadLayer := (.node layer5_2_part_0069 layer5_2_part_0076)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0078 : QuadLayer := (.leaf certificateQuadLayers5Mask571)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0079 : QuadLayer := (.leaf certificateQuadLayers5Mask572)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0080 : QuadLayer := (.node layer5_2_part_0078 layer5_2_part_0079)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0081 : QuadLayer := (.leaf certificateQuadLayers5Mask573)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0082 : QuadLayer := (.leaf certificateQuadLayers5Mask574)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0083 : QuadLayer := (.node layer5_2_part_0081 layer5_2_part_0082)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0084 : QuadLayer := (.node layer5_2_part_0080 layer5_2_part_0083)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0085 : QuadLayer := (.leaf certificateQuadLayers5Mask575)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0086 : QuadLayer := (.leaf (sunMask%
    ["2z707/4z344/4z455/3z53/1z1282/4z109/8z1243/4z601/1z3788/4z2292/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0087 : QuadLayer := (.node layer5_2_part_0085 layer5_2_part_0086)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0088 : QuadLayer := (.leaf (sunMask%
    ["6z33/4z1452/4z482/4z1055/8z2721/1z1358/1z242/4z138/4z1231/1z3940/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0089 : QuadLayer := (.leaf certificateQuadLayers5Mask576)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0090 : QuadLayer := (.node layer5_2_part_0088 layer5_2_part_0089)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0091 : QuadLayer := (.node layer5_2_part_0087 layer5_2_part_0090)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0092 : QuadLayer := (.node layer5_2_part_0084 layer5_2_part_0091)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0093 : QuadLayer := (.node layer5_2_part_0077 layer5_2_part_0092)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0094 : QuadLayer := (.leaf certificateQuadLayers5Mask577)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0095 : QuadLayer := (.leaf (sunMask% ["2z2025/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0096 : QuadLayer := (.node layer5_2_part_0094 layer5_2_part_0095)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0097 : QuadLayer := (.leaf (sunMask%
    ["2z1620/2z5418/4z1098/8z902/4z3187/4z121/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0098 : QuadLayer := (.leaf (sunMask%
    ["4z7895/4004z35/4z1465/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0099 : QuadLayer := (.node layer5_2_part_0097 layer5_2_part_0098)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0100 : QuadLayer := (.node layer5_2_part_0096 layer5_2_part_0099)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0101 : QuadLayer := (.leaf (sunMask% ["1z1688/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0102 : QuadLayer := (.leaf (sunMask%
    ["8z554/1z8680/8z426/4z1139/8z19/8z840/1z68/1z578/8z180/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0103 : QuadLayer := (.node layer5_2_part_0101 layer5_2_part_0102)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0104 : QuadLayer := (.leaf (sunMask%
    ["8z778/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0105 : QuadLayer := (.leaf (sunMask%
    ["4z304/1z3510/8z1802/4z485/4z64/1z897/4z25/4z110/1z659/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0106 : QuadLayer := (.node layer5_2_part_0104 layer5_2_part_0105)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0107 : QuadLayer := (.node layer5_2_part_0103 layer5_2_part_0106)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0108 : QuadLayer := (.node layer5_2_part_0100 layer5_2_part_0107)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0109 : QuadLayer := (.leaf certificateQuadLayers5Mask578)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0110 : QuadLayer := (.leaf certificateQuadLayers5Mask579)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0111 : QuadLayer := (.node layer5_2_part_0109 layer5_2_part_0110)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0112 : QuadLayer := (.leaf (sunMask%
    ["2z6418/4z579/az162/41z96/22z137/2z1496/2z272/404z10/8z184/2z3182/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0113 : QuadLayer := (.leaf certificateQuadLayers5Mask580)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0114 : QuadLayer := (.node layer5_2_part_0112 layer5_2_part_0113)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0115 : QuadLayer := (.node layer5_2_part_0111 layer5_2_part_0114)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0116 : QuadLayer := (.leaf (sunMask%
    ["8z852/1z2276/4z3153/4z334/4z869/1z1346/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0117 : QuadLayer := (.leaf (sunMask% ["2z5588/21z24/1z1114/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0118 : QuadLayer := (.node layer5_2_part_0116 layer5_2_part_0117)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0119 : QuadLayer := (.leaf certificateQuadLayers5Mask581)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0120 : QuadLayer := (.leaf (sunMask% ["1z3654/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0121 : QuadLayer := (.node layer5_2_part_0119 layer5_2_part_0120)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0122 : QuadLayer := (.node layer5_2_part_0118 layer5_2_part_0121)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0123 : QuadLayer := (.node layer5_2_part_0115 layer5_2_part_0122)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0124 : QuadLayer := (.node layer5_2_part_0108 layer5_2_part_0123)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0125 : QuadLayer := (.node layer5_2_part_0093 layer5_2_part_0124)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0126 : QuadLayer := (.node layer5_2_part_0062 layer5_2_part_0125)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0127 : QuadLayer := (.leaf (sunMask% ["8z6046/8z2811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0128 : QuadLayer := (.leaf certificateQuadLayers5Mask582)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0129 : QuadLayer := (.node layer5_2_part_0127 layer5_2_part_0128)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0130 : QuadLayer := (.leaf certificateQuadLayers5Mask583)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0131 : QuadLayer := (.leaf (sunMask%
    ["1z357/1z8680/4z2299/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0132 : QuadLayer := (.node layer5_2_part_0130 layer5_2_part_0131)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0133 : QuadLayer := (.node layer5_2_part_0129 layer5_2_part_0132)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0134 : QuadLayer := (.leaf certificateQuadLayers5Mask584)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0135 : QuadLayer := (.leaf (sunMask% ["2z611/1z2095/1z3323/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0136 : QuadLayer := (.node layer5_2_part_0134 layer5_2_part_0135)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0137 : QuadLayer := (.leaf (sunMask% ["2z1353/4z3935/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0138 : QuadLayer := (.leaf certificateQuadLayers5Mask585)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0139 : QuadLayer := (.node layer5_2_part_0137 layer5_2_part_0138)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0140 : QuadLayer := (.node layer5_2_part_0136 layer5_2_part_0139)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0141 : QuadLayer := (.node layer5_2_part_0133 layer5_2_part_0140)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0142 : QuadLayer := (.leaf certificateQuadLayers5Mask586)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0143 : QuadLayer := (.leaf (sunMask%
    ["8z2483/8z1102/1z2253/8z1146/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0144 : QuadLayer := (.node layer5_2_part_0142 layer5_2_part_0143)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0145 : QuadLayer := (.leaf (sunMask%
    ["2z1898/842z11/108z190/8z1955/2z618/48z2155/4z236/1z3412/1z294/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0146 : QuadLayer := (.leaf (sunMask%
    ["2z1673/402z17/8z2158/4z1576/4z2271/4z95/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0147 : QuadLayer := (.node layer5_2_part_0145 layer5_2_part_0146)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0148 : QuadLayer := (.node layer5_2_part_0144 layer5_2_part_0147)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0149 : QuadLayer := (.leaf (sunMask%
    ["8z4059/2z510/4z209/1z4728/4z483/8z910/8z734/2z237/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0150 : QuadLayer := (.leaf (sunMask%
    ["8z4570/4z4361/4z1661/4z1282/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0151 : QuadLayer := (.node layer5_2_part_0149 layer5_2_part_0150)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0152 : QuadLayer := (.leaf certificateQuadLayers5Mask587)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0153 : QuadLayer := (.leaf (sunMask%
    ["2z4028/4z1350/cz3587/5z2367/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0154 : QuadLayer := (.node layer5_2_part_0152 layer5_2_part_0153)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0155 : QuadLayer := (.node layer5_2_part_0151 layer5_2_part_0154)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0156 : QuadLayer := (.node layer5_2_part_0148 layer5_2_part_0155)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0157 : QuadLayer := (.node layer5_2_part_0141 layer5_2_part_0156)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0158 : QuadLayer := (.leaf (sunMask%
    ["8z5793/2z6269/2z237/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0159 : QuadLayer := (.leaf certificateQuadLayers5Mask588)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0160 : QuadLayer := (.node layer5_2_part_0158 layer5_2_part_0159)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0161 : QuadLayer := (.leaf (sunMask%
    ["2z509/8z841/1z620/4z478/8z16/4z2358/2z6507/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0162 : QuadLayer := (.leaf (sunMask% ["2z7494/4z3840/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0163 : QuadLayer := (.node layer5_2_part_0161 layer5_2_part_0162)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0164 : QuadLayer := (.node layer5_2_part_0160 layer5_2_part_0163)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0165 : QuadLayer := (.leaf (sunMask%
    ["4z191/8z3387/8z2405/4z1662/1z475/4z568/4z43/8z2057/2z1273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0166 : QuadLayer := (.leaf (sunMask%
    ["8z1783/4z2649/2z3498/4z620/4z1655/4z1667/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0167 : QuadLayer := (.node layer5_2_part_0165 layer5_2_part_0166)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0168 : QuadLayer := (.leaf certificateQuadLayers5Mask589)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0169 : QuadLayer := (.leaf certificateQuadLayers5Mask590)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0170 : QuadLayer := (.node layer5_2_part_0168 layer5_2_part_0169)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0171 : QuadLayer := (.node layer5_2_part_0167 layer5_2_part_0170)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0172 : QuadLayer := (.node layer5_2_part_0164 layer5_2_part_0171)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0173 : QuadLayer := (.leaf (sunMask%
    ["8z5128/2z6507/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0174 : QuadLayer := (.leaf certificateQuadLayers5Mask591)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0175 : QuadLayer := (.node layer5_2_part_0173 layer5_2_part_0174)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0176 : QuadLayer := (.leaf certificateQuadLayers5Mask592)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0177 : QuadLayer := (.leaf (sunMask% ["2z205/1z4088/4z1626/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0178 : QuadLayer := (.node layer5_2_part_0176 layer5_2_part_0177)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0179 : QuadLayer := (.node layer5_2_part_0175 layer5_2_part_0178)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0180 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0181 : QuadLayer := (.leaf (sunMask% ["1z6128/2z2777/4z3942/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0182 : QuadLayer := (.node layer5_2_part_0180 layer5_2_part_0181)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0183 : QuadLayer := (.leaf certificateQuadLayers5Mask593)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0184 : QuadLayer := (.leaf (sunMask% ["2z10823/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0185 : QuadLayer := (.node layer5_2_part_0183 layer5_2_part_0184)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0186 : QuadLayer := (.node layer5_2_part_0182 layer5_2_part_0185)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0187 : QuadLayer := (.node layer5_2_part_0179 layer5_2_part_0186)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0188 : QuadLayer := (.node layer5_2_part_0172 layer5_2_part_0187)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0189 : QuadLayer := (.node layer5_2_part_0157 layer5_2_part_0188)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0190 : QuadLayer := (.leaf certificateQuadLayers5Mask594)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0191 : QuadLayer := (.leaf certificateQuadLayers5Mask595)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0192 : QuadLayer := (.node layer5_2_part_0190 layer5_2_part_0191)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0193 : QuadLayer := (.leaf certificateQuadLayers5Mask596)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0194 : QuadLayer := (.leaf certificateQuadLayers5Mask597)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0195 : QuadLayer := (.node layer5_2_part_0193 layer5_2_part_0194)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0196 : QuadLayer := (.node layer5_2_part_0192 layer5_2_part_0195)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0197 : QuadLayer := (.leaf (sunMask% ["1z594/4z4163/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0198 : QuadLayer := (.leaf (sunMask%
    ["8z1448/8z620/4z3673/2z935/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0199 : QuadLayer := (.node layer5_2_part_0197 layer5_2_part_0198)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0200 : QuadLayer := (.leaf (sunMask% ["44z6191/4z2186/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0201 : QuadLayer := (.leaf (sunMask% ["4z11568/2z308/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0202 : QuadLayer := (.node layer5_2_part_0200 layer5_2_part_0201)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0203 : QuadLayer := (.node layer5_2_part_0199 layer5_2_part_0202)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0204 : QuadLayer := (.node layer5_2_part_0196 layer5_2_part_0203)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0205 : QuadLayer := (.leaf (sunMask%
    ["2z1076/8z876/4z137/4z3274/1z194/8z25/1z419/1z1912/8z1619/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0206 : QuadLayer := (.leaf (sunMask%
    ["4z4954/1z2242/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0207 : QuadLayer := (.node layer5_2_part_0205 layer5_2_part_0206)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0208 : QuadLayer := (.leaf (sunMask%
    ["4z3228/1z224/4z31/2z84/4z1120/2z795/4z1102/2z2923/8z3466/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0209 : QuadLayer := (.leaf certificateQuadLayers5Mask598)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0210 : QuadLayer := (.node layer5_2_part_0208 layer5_2_part_0209)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0211 : QuadLayer := (.node layer5_2_part_0207 layer5_2_part_0210)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0212 : QuadLayer := (.leaf certificateQuadLayers5Mask599)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0213 : QuadLayer := (.leaf (sunMask% ["2z7780/8z1453/8z522/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0214 : QuadLayer := (.node layer5_2_part_0212 layer5_2_part_0213)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0215 : QuadLayer := (.leaf (sunMask%
    ["2z2401/2z3462/4z2186/8z1976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0216 : QuadLayer := (.leaf (sunMask% ["1z10976/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0217 : QuadLayer := (.node layer5_2_part_0215 layer5_2_part_0216)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0218 : QuadLayer := (.node layer5_2_part_0214 layer5_2_part_0217)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0219 : QuadLayer := (.node layer5_2_part_0211 layer5_2_part_0218)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0220 : QuadLayer := (.node layer5_2_part_0204 layer5_2_part_0219)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0221 : QuadLayer := (.leaf (sunMask% ["2z6015/2z5449/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0222 : QuadLayer := (.leaf (sunMask% ["4z691/8z1985/8z5221/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0223 : QuadLayer := (.node layer5_2_part_0221 layer5_2_part_0222)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0224 : QuadLayer := (.leaf (sunMask%
    ["8z1355/1z3051/5z2497/8z1359/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0225 : QuadLayer := (.leaf (sunMask%
    ["201z1073/8z26/8z869/8z1547/1z1832/8z2661/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0226 : QuadLayer := (.node layer5_2_part_0224 layer5_2_part_0225)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0227 : QuadLayer := (.node layer5_2_part_0223 layer5_2_part_0226)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0228 : QuadLayer := (.leaf certificateQuadLayers5Mask600)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0229 : QuadLayer := (.leaf certificateQuadLayers5Mask601)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0230 : QuadLayer := (.node layer5_2_part_0228 layer5_2_part_0229)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0231 : QuadLayer := (.leaf certificateQuadLayers5Mask602)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0232 : QuadLayer := (.leaf certificateQuadLayers5Mask603)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0233 : QuadLayer := (.node layer5_2_part_0231 layer5_2_part_0232)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0234 : QuadLayer := (.node layer5_2_part_0230 layer5_2_part_0233)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0235 : QuadLayer := (.node layer5_2_part_0227 layer5_2_part_0234)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0236 : QuadLayer := (.leaf (sunMask%
    ["8z3215/4000000008z879/2z714/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0237 : QuadLayer := (.leaf (sunMask%
    ["1z43/2z53/200021z12/8z10494/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0238 : QuadLayer := (.node layer5_2_part_0236 layer5_2_part_0237)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0239 : QuadLayer := (.leaf certificateQuadLayers5Mask604)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0240 : QuadLayer := (.leaf (sunMask%
    ["4z2015/2z1431/1000008z268/420000000008z288/2z620/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0241 : QuadLayer := (.node layer5_2_part_0239 layer5_2_part_0240)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0242 : QuadLayer := (.node layer5_2_part_0238 layer5_2_part_0241)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0243 : QuadLayer := (.leaf (sunMask%
    ["1z7780/az1130/2z714/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0244 : QuadLayer := (.leaf certificateQuadLayers5Mask605)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0245 : QuadLayer := (.node layer5_2_part_0243 layer5_2_part_0244)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0246 : QuadLayer := (.leaf (sunMask%
    ["20008z208/4z11/400008z25/2z7062/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0247 : QuadLayer := (.leaf (sunMask%
    ["2z7286/4z1962/880000001z31/9z150/1z127/8z546/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0248 : QuadLayer := (.node layer5_2_part_0246 layer5_2_part_0247)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0249 : QuadLayer := (.node layer5_2_part_0245 layer5_2_part_0248)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0250 : QuadLayer := (.node layer5_2_part_0242 layer5_2_part_0249)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0251 : QuadLayer := (.node layer5_2_part_0235 layer5_2_part_0250)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0252 : QuadLayer := (.node layer5_2_part_0220 layer5_2_part_0251)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0253 : QuadLayer := (.node layer5_2_part_0189 layer5_2_part_0252)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0254 : QuadLayer := (.node layer5_2_part_0126 layer5_2_part_0253)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0255 : QuadLayer := (.leaf (sunMask%
    ["10200004z2032/1z1480/2z1140/1z5465/1z2377/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0256 : QuadLayer := (.leaf (sunMask%
    ["2z4001/8z17/4z2619/4z1172/1z2302/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0257 : QuadLayer := (.node layer5_2_part_0255 layer5_2_part_0256)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0258 : QuadLayer := (.leaf certificateQuadLayers5Mask606)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0259 : QuadLayer := (.leaf certificateQuadLayers5Mask607)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0260 : QuadLayer := (.node layer5_2_part_0258 layer5_2_part_0259)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0261 : QuadLayer := (.node layer5_2_part_0257 layer5_2_part_0260)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0262 : QuadLayer := (.leaf (sunMask%
    ["2z275/2z4151/6z43/4z852/2z3870/1z2198/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0263 : QuadLayer := (.leaf certificateQuadLayers5Mask608)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0264 : QuadLayer := (.node layer5_2_part_0262 layer5_2_part_0263)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0265 : QuadLayer := (.leaf (sunMask%
    ["4z22/1z3723/4z2203/1z548/1z2437/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0266 : QuadLayer := (.leaf certificateQuadLayers5Mask609)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0267 : QuadLayer := (.node layer5_2_part_0265 layer5_2_part_0266)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0268 : QuadLayer := (.node layer5_2_part_0264 layer5_2_part_0267)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0269 : QuadLayer := (.node layer5_2_part_0261 layer5_2_part_0268)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0270 : QuadLayer := (.leaf (sunMask%
    ["1z3698/1z2412/4z3717/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0271 : QuadLayer := (.leaf (sunMask% ["1z23/2z5140/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0272 : QuadLayer := (.node layer5_2_part_0270 layer5_2_part_0271)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0273 : QuadLayer := (.leaf (sunMask%
    ["2z6227/2z2725/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0274 : QuadLayer := (.leaf (sunMask%
    ["1z2399/2z223/1z216/8z5768/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0275 : QuadLayer := (.node layer5_2_part_0273 layer5_2_part_0274)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0276 : QuadLayer := (.node layer5_2_part_0272 layer5_2_part_0275)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0277 : QuadLayer := (.leaf (sunMask% ["8z4123/1z1766/4z3053/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0278 : QuadLayer := (.leaf (sunMask% ["1z2513/4z3562/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0279 : QuadLayer := (.node layer5_2_part_0277 layer5_2_part_0278)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0280 : QuadLayer := (.leaf (sunMask% ["cz9979/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0281 : QuadLayer := (.leaf (sunMask% ["2z198/8z67/1z3261/2z5514/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0282 : QuadLayer := (.node layer5_2_part_0280 layer5_2_part_0281)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0283 : QuadLayer := (.node layer5_2_part_0279 layer5_2_part_0282)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0284 : QuadLayer := (.node layer5_2_part_0276 layer5_2_part_0283)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0285 : QuadLayer := (.node layer5_2_part_0269 layer5_2_part_0284)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0286 : QuadLayer := (.leaf certificateQuadLayers5Mask610)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0287 : QuadLayer := (.leaf (sunMask%
    ["cz689/8z7448/2z4494/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0288 : QuadLayer := (.node layer5_2_part_0286 layer5_2_part_0287)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0289 : QuadLayer := (.leaf certificateQuadLayers5Mask611)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0290 : QuadLayer := (.leaf certificateQuadLayers5Mask612)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0291 : QuadLayer := (.node layer5_2_part_0289 layer5_2_part_0290)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0292 : QuadLayer := (.node layer5_2_part_0288 layer5_2_part_0291)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0293 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0294 : QuadLayer := (.leaf certificateQuadLayers5Mask613)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0295 : QuadLayer := (.node layer5_2_part_0293 layer5_2_part_0294)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0296 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0297 : QuadLayer := (.leaf certificateQuadLayers5Mask614)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0298 : QuadLayer := (.node layer5_2_part_0296 layer5_2_part_0297)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0299 : QuadLayer := (.node layer5_2_part_0295 layer5_2_part_0298)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0300 : QuadLayer := (.node layer5_2_part_0292 layer5_2_part_0299)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0301 : QuadLayer := (.leaf certificateQuadLayers5Mask615)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0302 : QuadLayer := (.leaf (sunMask% ["4z10048/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0303 : QuadLayer := (.node layer5_2_part_0301 layer5_2_part_0302)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0304 : QuadLayer := (.leaf certificateQuadLayers5Mask616)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0305 : QuadLayer := (.leaf (sunMask% ["8z7076/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0306 : QuadLayer := (.node layer5_2_part_0304 layer5_2_part_0305)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0307 : QuadLayer := (.node layer5_2_part_0303 layer5_2_part_0306)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0308 : QuadLayer := (.leaf certificateQuadLayers5Mask617)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0309 : QuadLayer := (.leaf certificateQuadLayers5Mask618)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0310 : QuadLayer := (.node layer5_2_part_0308 layer5_2_part_0309)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0311 : QuadLayer := (.leaf certificateQuadLayers5Mask619)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0312 : QuadLayer := (.leaf (sunMask%
    ["8000008z1787/8z4519/1z3069/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0313 : QuadLayer := (.node layer5_2_part_0311 layer5_2_part_0312)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0314 : QuadLayer := (.node layer5_2_part_0310 layer5_2_part_0313)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0315 : QuadLayer := (.node layer5_2_part_0307 layer5_2_part_0314)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0316 : QuadLayer := (.node layer5_2_part_0300 layer5_2_part_0315)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0317 : QuadLayer := (.node layer5_2_part_0285 layer5_2_part_0316)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0318 : QuadLayer := (.leaf certificateQuadLayers5Mask620)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0319 : QuadLayer := (.leaf (sunMask%
    ["101000008z1369/1z40/408z16/2z4072/4z327/4z4938/8z2326/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0320 : QuadLayer := (.node layer5_2_part_0318 layer5_2_part_0319)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0321 : QuadLayer := (.leaf (sunMask%
    ["4z1912/8z5231/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0322 : QuadLayer := (.leaf (sunMask%
    ["1z3594/4z248/2z226/2z137/2z3811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0323 : QuadLayer := (.node layer5_2_part_0321 layer5_2_part_0322)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0324 : QuadLayer := (.node layer5_2_part_0320 layer5_2_part_0323)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0325 : QuadLayer := (.leaf (sunMask% ["8z1460/4z9040/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0326 : QuadLayer := (.leaf (sunMask%
    ["8z7983/8z1533/8z137/8z81/4z2707/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0327 : QuadLayer := (.node layer5_2_part_0325 layer5_2_part_0326)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0328 : QuadLayer := (.leaf certificateQuadLayers5Mask621)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0329 : QuadLayer := (.leaf (sunMask%
    ["4z203/4z3912/902z1875/1042z22/8z2916/8z3329/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0330 : QuadLayer := (.node layer5_2_part_0328 layer5_2_part_0329)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0331 : QuadLayer := (.node layer5_2_part_0327 layer5_2_part_0330)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0332 : QuadLayer := (.node layer5_2_part_0324 layer5_2_part_0331)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0333 : QuadLayer := (.leaf (sunMask%
    ["8z3518/100000000022004800000002z1418/1z865/4z5557/800008z438/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0334 : QuadLayer := (.leaf (sunMask%
    ["8z1288/1z1168/1z326/4z5371/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0335 : QuadLayer := (.node layer5_2_part_0333 layer5_2_part_0334)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0336 : QuadLayer := (.leaf certificateQuadLayers5Mask622)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0337 : QuadLayer := (.leaf (sunMask%
    ["4z26/4z644/5z50/1z4795/1z2712/1z4154/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0338 : QuadLayer := (.node layer5_2_part_0336 layer5_2_part_0337)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0339 : QuadLayer := (.node layer5_2_part_0335 layer5_2_part_0338)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0340 : QuadLayer := (.leaf (sunMask%
    ["8z762/8z539/8z420/2z798/4z364/2z826/8z3350/1z3752/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0341 : QuadLayer := (.leaf (sunMask%
    ["2z1999/8z3243/2z4716/4z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0342 : QuadLayer := (.node layer5_2_part_0340 layer5_2_part_0341)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0343 : QuadLayer := (.leaf certificateQuadLayers5Mask623)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0344 : QuadLayer := (.leaf (sunMask%
    ["1z3410/1z4898/18z474/8z3678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0345 : QuadLayer := (.node layer5_2_part_0343 layer5_2_part_0344)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0346 : QuadLayer := (.node layer5_2_part_0342 layer5_2_part_0345)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0347 : QuadLayer := (.node layer5_2_part_0339 layer5_2_part_0346)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0348 : QuadLayer := (.node layer5_2_part_0332 layer5_2_part_0347)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0349 : QuadLayer := (.leaf (sunMask%
    ["1z4729/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0350 : QuadLayer := (.leaf (sunMask%
    ["4z480/1z620/102z68/4z2759/4z6101/4z31/2z383/4z110/2z746/2z294/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0351 : QuadLayer := (.node layer5_2_part_0349 layer5_2_part_0350)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0352 : QuadLayer := (.leaf (sunMask%
    ["4z4785/4z552/2z1015/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0353 : QuadLayer := (.leaf (sunMask% ["4z307/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0354 : QuadLayer := (.node layer5_2_part_0352 layer5_2_part_0353)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0355 : QuadLayer := (.node layer5_2_part_0351 layer5_2_part_0354)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0356 : QuadLayer := (.leaf (sunMask%
    ["2z9172/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0357 : QuadLayer := (.leaf certificateQuadLayers5Mask624)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0358 : QuadLayer := (.node layer5_2_part_0356 layer5_2_part_0357)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0359 : QuadLayer := (.leaf certificateQuadLayers5Mask625)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0360 : QuadLayer := (.leaf (sunMask% ["8z390/2004z633/2z8539/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0361 : QuadLayer := (.node layer5_2_part_0359 layer5_2_part_0360)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0362 : QuadLayer := (.node layer5_2_part_0358 layer5_2_part_0361)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0363 : QuadLayer := (.node layer5_2_part_0355 layer5_2_part_0362)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0364 : QuadLayer := (.leaf (sunMask%
    ["4z3405/1z476/8z1085/4z2176/2z2315/2z811/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0365 : QuadLayer := (.leaf certificateQuadLayers5Mask626)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0366 : QuadLayer := (.node layer5_2_part_0364 layer5_2_part_0365)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0367 : QuadLayer := (.leaf certificateQuadLayers5Mask627)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0368 : QuadLayer := (.leaf (sunMask%
    ["4z3556/400000002z1671/108z367/1z6497/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0369 : QuadLayer := (.node layer5_2_part_0367 layer5_2_part_0368)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0370 : QuadLayer := (.node layer5_2_part_0366 layer5_2_part_0369)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0371 : QuadLayer := (.leaf (sunMask%
    ["8z2757/4z3533/200800012z635/88002z163/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0372 : QuadLayer := (.leaf (sunMask%
    ["2z206/1z191/2z69/2z496/2z6272/1z1802/1z2487/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0373 : QuadLayer := (.node layer5_2_part_0371 layer5_2_part_0372)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0374 : QuadLayer := (.leaf certificateQuadLayers5Mask628)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0375 : QuadLayer := (.leaf (sunMask%
    ["1000002z680/4z70/1z8630/8z3678/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0376 : QuadLayer := (.node layer5_2_part_0374 layer5_2_part_0375)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0377 : QuadLayer := (.node layer5_2_part_0373 layer5_2_part_0376)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0378 : QuadLayer := (.node layer5_2_part_0370 layer5_2_part_0377)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0379 : QuadLayer := (.node layer5_2_part_0363 layer5_2_part_0378)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0380 : QuadLayer := (.node layer5_2_part_0348 layer5_2_part_0379)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0381 : QuadLayer := (.node layer5_2_part_0317 layer5_2_part_0380)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0382 : QuadLayer := (.leaf (sunMask%
    ["1z1677/4z499/4z548/4z9133/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0383 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0384 : QuadLayer := (.node layer5_2_part_0382 layer5_2_part_0383)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0385 : QuadLayer := (.leaf (sunMask%
    ["8z264/4z951/1z32/1z7440/2z707/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0386 : QuadLayer := (.leaf certificateQuadLayers5Mask629)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0387 : QuadLayer := (.node layer5_2_part_0385 layer5_2_part_0386)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0388 : QuadLayer := (.node layer5_2_part_0384 layer5_2_part_0387)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0389 : QuadLayer := (.leaf certificateQuadLayers5Mask630)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0390 : QuadLayer := (.leaf certificateQuadLayers5Mask631)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0391 : QuadLayer := (.node layer5_2_part_0389 layer5_2_part_0390)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0392 : QuadLayer := (.leaf certificateQuadLayers5Mask632)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0393 : QuadLayer := (.leaf certificateQuadLayers5Mask633)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0394 : QuadLayer := (.node layer5_2_part_0392 layer5_2_part_0393)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0395 : QuadLayer := (.node layer5_2_part_0391 layer5_2_part_0394)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0396 : QuadLayer := (.node layer5_2_part_0388 layer5_2_part_0395)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0397 : QuadLayer := (.leaf certificateQuadLayers5Mask634)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0398 : QuadLayer := (.leaf (sunMask% ["4z8511/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0399 : QuadLayer := (.node layer5_2_part_0397 layer5_2_part_0398)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0400 : QuadLayer := (.leaf certificateQuadLayers5Mask635)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0401 : QuadLayer := (.leaf (sunMask%
    ["4z4959/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0402 : QuadLayer := (.node layer5_2_part_0400 layer5_2_part_0401)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0403 : QuadLayer := (.node layer5_2_part_0399 layer5_2_part_0402)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0404 : QuadLayer := (.leaf (sunMask%
    ["2z22/1z3946/4z2383/1z5466/4z1282/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0405 : QuadLayer := (.leaf certificateQuadLayers5Mask636)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0406 : QuadLayer := (.node layer5_2_part_0404 layer5_2_part_0405)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0407 : QuadLayer := (.leaf (sunMask%
    ["4z1465/8z718/2z519/1z6428/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0408 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0409 : QuadLayer := (.node layer5_2_part_0407 layer5_2_part_0408)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0410 : QuadLayer := (.node layer5_2_part_0406 layer5_2_part_0409)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0411 : QuadLayer := (.node layer5_2_part_0403 layer5_2_part_0410)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0412 : QuadLayer := (.node layer5_2_part_0396 layer5_2_part_0411)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0413 : QuadLayer := (.leaf (sunMask%
    ["2z588/1z5795/8z1469/8z871/1z13/2z709/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0414 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0415 : QuadLayer := (.node layer5_2_part_0413 layer5_2_part_0414)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0416 : QuadLayer := (.leaf certificateQuadLayers5Mask637)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0417 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0418 : QuadLayer := (.node layer5_2_part_0416 layer5_2_part_0417)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0419 : QuadLayer := (.node layer5_2_part_0415 layer5_2_part_0418)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0420 : QuadLayer := (.leaf certificateQuadLayers5Mask638)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0421 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0422 : QuadLayer := (.node layer5_2_part_0420 layer5_2_part_0421)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0423 : QuadLayer := (.leaf (sunMask%
    ["4z1433/2z767/2z3233/1z15/2z706/1z544/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0424 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0425 : QuadLayer := (.node layer5_2_part_0423 layer5_2_part_0424)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0426 : QuadLayer := (.node layer5_2_part_0422 layer5_2_part_0425)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0427 : QuadLayer := (.node layer5_2_part_0419 layer5_2_part_0426)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0428 : QuadLayer := (.leaf (sunMask%
    ["4z5968/2z1648/4z1191/2z2309/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0429 : QuadLayer := (.leaf certificateQuadLayers5Mask639)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0430 : QuadLayer := (.node layer5_2_part_0428 layer5_2_part_0429)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0431 : QuadLayer := (.leaf (sunMask% ["8z108/4z5495/1z5528/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0432 : QuadLayer := (.leaf (sunMask%
    ["1z350/4z458/1400000008000000001z547/4z245/4z7522/4z3256/1z244/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0433 : QuadLayer := (.node layer5_2_part_0431 layer5_2_part_0432)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0434 : QuadLayer := (.node layer5_2_part_0430 layer5_2_part_0433)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0435 : QuadLayer := (.leaf certificateQuadLayers5Mask640)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0436 : QuadLayer := (.leaf certificateQuadLayers5Mask641)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0437 : QuadLayer := (.node layer5_2_part_0435 layer5_2_part_0436)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0438 : QuadLayer := (.leaf certificateQuadLayers5Mask642)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0439 : QuadLayer := (.leaf certificateQuadLayers5Mask643)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0440 : QuadLayer := (.node layer5_2_part_0438 layer5_2_part_0439)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0441 : QuadLayer := (.node layer5_2_part_0437 layer5_2_part_0440)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0442 : QuadLayer := (.node layer5_2_part_0434 layer5_2_part_0441)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0443 : QuadLayer := (.node layer5_2_part_0427 layer5_2_part_0442)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0444 : QuadLayer := (.node layer5_2_part_0412 layer5_2_part_0443)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0445 : QuadLayer := (.leaf certificateQuadLayers5Mask644)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0446 : QuadLayer := (.leaf (sunMask%
    ["1z2355/8z11/1z1821/8z2179/1z2308/4z14/1z3681/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0447 : QuadLayer := (.node layer5_2_part_0445 layer5_2_part_0446)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0448 : QuadLayer := (.leaf certificateQuadLayers5Mask645)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0449 : QuadLayer := (.leaf certificateQuadLayers5Mask646)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0450 : QuadLayer := (.node layer5_2_part_0448 layer5_2_part_0449)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0451 : QuadLayer := (.node layer5_2_part_0447 layer5_2_part_0450)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0452 : QuadLayer := (.leaf (sunMask%
    ["2z1909/2z673/1z565/8z1249/4z201/2z150/4z1228/2z1793/2z3493/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0453 : QuadLayer := (.leaf (sunMask%
    ["4z21/1z529/4z67/4z8511/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0454 : QuadLayer := (.node layer5_2_part_0452 layer5_2_part_0453)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0455 : QuadLayer := (.leaf certificateQuadLayers5Mask647)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0456 : QuadLayer := (.leaf (sunMask%
    ["1z391/1z244/4z275/4z2730/2z711/1z1039/4z624/1z24/2z2485/2z980/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0457 : QuadLayer := (.node layer5_2_part_0455 layer5_2_part_0456)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0458 : QuadLayer := (.node layer5_2_part_0454 layer5_2_part_0457)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0459 : QuadLayer := (.node layer5_2_part_0451 layer5_2_part_0458)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0460 : QuadLayer := (.leaf (sunMask% ["4z12970/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0461 : QuadLayer := (.leaf (sunMask% ["1z9735/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0462 : QuadLayer := (.node layer5_2_part_0460 layer5_2_part_0461)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0463 : QuadLayer := (.leaf certificateQuadLayers5Mask648)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0464 : QuadLayer := (.leaf (sunMask%
    ["8z28/4z1659/2z35/4z28/2z1495/1z3272/8z543/4z1567/8z542/1z3584/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0465 : QuadLayer := (.node layer5_2_part_0463 layer5_2_part_0464)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0466 : QuadLayer := (.node layer5_2_part_0462 layer5_2_part_0465)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0467 : QuadLayer := (.leaf certificateQuadLayers5Mask649)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0468 : QuadLayer := (.leaf certificateQuadLayers5Mask650)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0469 : QuadLayer := (.node layer5_2_part_0467 layer5_2_part_0468)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0470 : QuadLayer := (.leaf certificateQuadLayers5Mask651)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0471 : QuadLayer := (.leaf certificateQuadLayers5Mask652)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0472 : QuadLayer := (.node layer5_2_part_0470 layer5_2_part_0471)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0473 : QuadLayer := (.node layer5_2_part_0469 layer5_2_part_0472)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0474 : QuadLayer := (.node layer5_2_part_0466 layer5_2_part_0473)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0475 : QuadLayer := (.node layer5_2_part_0459 layer5_2_part_0474)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0476 : QuadLayer := (.leaf (sunMask% ["8z40/1z237/2z12256/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0477 : QuadLayer := (.leaf certificateQuadLayers5Mask653)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0478 : QuadLayer := (.node layer5_2_part_0476 layer5_2_part_0477)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0479 : QuadLayer := (.leaf certificateQuadLayers5Mask654)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0480 : QuadLayer := (.leaf (sunMask%
    ["9z38/4z137/4z6592/1z113/2z436/1z3518/1z928/4z286/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0481 : QuadLayer := (.node layer5_2_part_0479 layer5_2_part_0480)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0482 : QuadLayer := (.node layer5_2_part_0478 layer5_2_part_0481)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0483 : QuadLayer := (.leaf certificateQuadLayers5Mask655)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0484 : QuadLayer := (.leaf (sunMask%
    ["4z3511/1z5871/2z337/18z2706/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0485 : QuadLayer := (.node layer5_2_part_0483 layer5_2_part_0484)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0486 : QuadLayer := (.leaf (sunMask%
    ["8z683/8z392/8z726/2z3812/4004z511/1z2110/2z2478/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0487 : QuadLayer := (.leaf (sunMask%
    ["1z23/1z4760/2z274/1z317/8z441/1z1665/2z679/2z154/8z1513/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0488 : QuadLayer := (.node layer5_2_part_0486 layer5_2_part_0487)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0489 : QuadLayer := (.node layer5_2_part_0485 layer5_2_part_0488)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0490 : QuadLayer := (.node layer5_2_part_0482 layer5_2_part_0489)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0491 : QuadLayer := (.leaf (sunMask%
    ["2z33/4z1351/8z3247/1z2688/8z3716/2z1216/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0492 : QuadLayer := (.leaf (sunMask%
    ["2z186/2z107/2z860/2z828/1z2835/1z3607/4z4014/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0493 : QuadLayer := (.node layer5_2_part_0491 layer5_2_part_0492)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0494 : QuadLayer := (.leaf (sunMask%
    ["1z269/4z5115/808z11/1z3607/4z4014/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0495 : QuadLayer := (.leaf certificateQuadLayers5Mask656)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0496 : QuadLayer := (.node layer5_2_part_0494 layer5_2_part_0495)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0497 : QuadLayer := (.node layer5_2_part_0493 layer5_2_part_0496)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0498 : QuadLayer := (.leaf certificateQuadLayers5Mask657)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0499 : QuadLayer := (.leaf (sunMask% ["8z9702/4z1949/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0500 : QuadLayer := (.node layer5_2_part_0498 layer5_2_part_0499)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0501 : QuadLayer := (.leaf certificateQuadLayers5Mask658)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0502 : QuadLayer := (.leaf (sunMask% ["1z581/8z1723/1z1969/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0503 : QuadLayer := (.node layer5_2_part_0501 layer5_2_part_0502)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0504 : QuadLayer := (.node layer5_2_part_0500 layer5_2_part_0503)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0505 : QuadLayer := (.node layer5_2_part_0497 layer5_2_part_0504)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0506 : QuadLayer := (.node layer5_2_part_0490 layer5_2_part_0505)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0507 : QuadLayer := (.node layer5_2_part_0475 layer5_2_part_0506)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0508 : QuadLayer := (.node layer5_2_part_0444 layer5_2_part_0507)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0509 : QuadLayer := (.node layer5_2_part_0381 layer5_2_part_0508)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0510 : QuadLayer := (.node layer5_2_part_0254 layer5_2_part_0509)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0511 : QuadLayer := (.leaf (sunMask%
    ["2z2000/1z665/2z1114/1z3012/8z3010/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0512 : QuadLayer := (.leaf (sunMask%
    ["8z2027/4z247/28z1491/1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0513 : QuadLayer := (.node layer5_2_part_0511 layer5_2_part_0512)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0514 : QuadLayer := (.leaf (sunMask%
    ["8z3721/4z325/1z1414/1z2273/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0515 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0516 : QuadLayer := (.node layer5_2_part_0514 layer5_2_part_0515)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0517 : QuadLayer := (.node layer5_2_part_0513 layer5_2_part_0516)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0518 : QuadLayer := (.leaf (sunMask%
    ["1z689/2z1459/8z10/8z2047/2z207/1z141/3z1859/4z5654/8z433/8z512/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0519 : QuadLayer := (.leaf (sunMask%
    ["1z1758/8z194/18z1287/14z1385/4z302/8z620/8z251/1z59/4z2213/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0520 : QuadLayer := (.node layer5_2_part_0518 layer5_2_part_0519)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0521 : QuadLayer := (.leaf certificateQuadLayers5Mask659)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0522 : QuadLayer := (.leaf certificateQuadLayers5Mask660)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0523 : QuadLayer := (.node layer5_2_part_0521 layer5_2_part_0522)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0524 : QuadLayer := (.node layer5_2_part_0520 layer5_2_part_0523)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0525 : QuadLayer := (.node layer5_2_part_0517 layer5_2_part_0524)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0526 : QuadLayer := (.leaf (sunMask% ["2z6606/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0527 : QuadLayer := (.leaf certificateQuadLayers5Mask661)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0528 : QuadLayer := (.node layer5_2_part_0526 layer5_2_part_0527)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0529 : QuadLayer := (.leaf (sunMask%
    ["2z383/4z851/4z620/4z835/2z336/4z526/8z6026/8z3425/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0530 : QuadLayer := (.leaf (sunMask%
    ["cz40/2z924/8z3893/2z1724/1z2530/1z2588/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0531 : QuadLayer := (.node layer5_2_part_0529 layer5_2_part_0530)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0532 : QuadLayer := (.node layer5_2_part_0528 layer5_2_part_0531)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0533 : QuadLayer := (.leaf (sunMask% ["4z11876/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0534 : QuadLayer := (.leaf (sunMask%
    ["8z1030/2z275/2z714/8z76/2z1898/2z445/1z2114/4z2579/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0535 : QuadLayer := (.node layer5_2_part_0533 layer5_2_part_0534)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0536 : QuadLayer := (.leaf certificateQuadLayers5Mask662)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0537 : QuadLayer := (.leaf (sunMask%
    ["8z2402/8z1772/10001z23/2z872/1z3863/4z3439/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0538 : QuadLayer := (.node layer5_2_part_0536 layer5_2_part_0537)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0539 : QuadLayer := (.node layer5_2_part_0535 layer5_2_part_0538)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0540 : QuadLayer := (.node layer5_2_part_0532 layer5_2_part_0539)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0541 : QuadLayer := (.node layer5_2_part_0525 layer5_2_part_0540)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0542 : QuadLayer := (.leaf (sunMask% ["4z283/8z777/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0543 : QuadLayer := (.leaf (sunMask% ["2z8038/1z2333/2z750/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0544 : QuadLayer := (.node layer5_2_part_0542 layer5_2_part_0543)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0545 : QuadLayer := (.leaf certificateQuadLayers5Mask663)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0546 : QuadLayer := (.leaf (sunMask%
    ["2z5301/8z664/1z1886/4z3301/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0547 : QuadLayer := (.node layer5_2_part_0545 layer5_2_part_0546)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0548 : QuadLayer := (.node layer5_2_part_0544 layer5_2_part_0547)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0549 : QuadLayer := (.leaf (sunMask% ["2z1357/8z389/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0550 : QuadLayer := (.leaf certificateQuadLayers5Mask664)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0551 : QuadLayer := (.node layer5_2_part_0549 layer5_2_part_0550)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0552 : QuadLayer := (.leaf (sunMask% ["2z4141/8z2110/8z1610/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0553 : QuadLayer := (.leaf (sunMask%
    ["8z1574/4z731/4z5288/1z2519/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0554 : QuadLayer := (.node layer5_2_part_0552 layer5_2_part_0553)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0555 : QuadLayer := (.node layer5_2_part_0551 layer5_2_part_0554)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0556 : QuadLayer := (.node layer5_2_part_0548 layer5_2_part_0555)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0557 : QuadLayer := (.leaf (sunMask% ["1z11818/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0558 : QuadLayer := (.leaf (sunMask% ["1z3596/2z9208/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0559 : QuadLayer := (.node layer5_2_part_0557 layer5_2_part_0558)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0560 : QuadLayer := (.leaf (sunMask%
    ["1z2671/1z924/2z1002/4z8205/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0561 : QuadLayer := (.leaf (sunMask%
    ["1z5132/4z640/1z2628/8z1852/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0562 : QuadLayer := (.node layer5_2_part_0560 layer5_2_part_0561)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0563 : QuadLayer := (.node layer5_2_part_0559 layer5_2_part_0562)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0564 : QuadLayer := (.leaf (sunMask% ["4z6442/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0565 : QuadLayer := (.leaf (sunMask%
    ["1z1100/2z2495/2z4001/1z5206/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0566 : QuadLayer := (.node layer5_2_part_0564 layer5_2_part_0565)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0567 : QuadLayer := (.leaf (sunMask% ["1z3596/2z9208/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0568 : QuadLayer := (.leaf (sunMask%
    ["1z263/2z5467/8z2670/8z1852/"]))
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0569 : QuadLayer := (.node layer5_2_part_0567 layer5_2_part_0568)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0570 : QuadLayer := (.node layer5_2_part_0566 layer5_2_part_0569)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0571 : QuadLayer := (.node layer5_2_part_0563 layer5_2_part_0570)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0572 : QuadLayer := (.node layer5_2_part_0556 layer5_2_part_0571)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0573 : QuadLayer := (.node layer5_2_part_0541 layer5_2_part_0572)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0575 : QuadLayer := (.node layer5_2_part_0573 layer5_2_part_0574)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0577 : QuadLayer := (.node layer5_2_part_0575 layer5_2_part_0576)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0579 : QuadLayer := (.node layer5_2_part_0577 layer5_2_part_0578)
/-- Generated certificate helper. -/
noncomputable def layer5_2_part_0580 : QuadLayer := (.node layer5_2_part_0510 layer5_2_part_0579)

/-- Generated certificate root. -/
noncomputable def L2 : QuadLayer := layer5_2_part_0580

end Sun273568.Quad.Prune5
