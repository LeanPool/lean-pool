/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers6 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite


/-- Four-prime pruning layer `L3` for the quad layers6layer3 case. -/
noncomputable def layer6_3_part_0000 : QuadLayer := (.leaf (sunMask% ["8z17687/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0001 : QuadLayer := (.leaf (sunMask% ["1z4784/4z3418/1z592/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0002 : QuadLayer := (.node layer6_3_part_0000 layer6_3_part_0001)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0003 : QuadLayer := (.leaf (sunMask%
    ["1z625/1z40/1z176/4z1412/28z24/2002z10/1z1088/2z1900/8z561/1z1544/1z12/4z2630/2z1563/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0004 : QuadLayer := (.leaf (sunMask% ["4z18126/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0005 : QuadLayer := (.node layer6_3_part_0003 layer6_3_part_0004)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0006 : QuadLayer := (.node layer6_3_part_0002 layer6_3_part_0005)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0007 : QuadLayer := (.leaf (sunMask%
    ["1z432/2z975/4z760/2z13010/2z2531/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0008 : QuadLayer := (.leaf (sunMask% ["2z12222/2z2246/1z592/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0009 : QuadLayer := (.node layer6_3_part_0007 layer6_3_part_0008)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0010 : QuadLayer := (.leaf (sunMask% ["1z6885/4z6990/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0011 : QuadLayer := (.leaf (sunMask% ["4z806/8z3904/1z13876/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0012 : QuadLayer := (.node layer6_3_part_0010 layer6_3_part_0011)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0013 : QuadLayer := (.node layer6_3_part_0009 layer6_3_part_0012)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0014 : QuadLayer := (.node layer6_3_part_0006 layer6_3_part_0013)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0015 : QuadLayer := (.leaf (sunMask% ["4z79/2z2732/8z15854/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0016 : QuadLayer := (.leaf (sunMask%
    ["4z12876/2z5790/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0017 : QuadLayer := (.node layer6_3_part_0015 layer6_3_part_0016)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0018 : QuadLayer := (.leaf (sunMask% ["2z15654/2z1498/4z111/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0019 : QuadLayer := (.leaf (sunMask%
    ["2z1413/4z875/8z868/4z13988/4z1114/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0020 : QuadLayer := (.node layer6_3_part_0018 layer6_3_part_0019)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0021 : QuadLayer := (.node layer6_3_part_0017 layer6_3_part_0020)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0022 : QuadLayer := (.leaf (sunMask% ["1z16406/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0023 : QuadLayer := (.leaf (sunMask%
    ["8z2585/14z18/100004z11/8z289/8z22/4z1063/2z686/4z2377/201z1505/8z524/8z2920/4z564/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0024 : QuadLayer := (.node layer6_3_part_0022 layer6_3_part_0023)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0025 : QuadLayer := (.leaf (sunMask% ["8z4784/2z4140/2z1610/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0026 : QuadLayer := (.leaf (sunMask% ["2z15943/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0027 : QuadLayer := (.node layer6_3_part_0025 layer6_3_part_0026)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0028 : QuadLayer := (.node layer6_3_part_0024 layer6_3_part_0027)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0029 : QuadLayer := (.node layer6_3_part_0021 layer6_3_part_0028)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0030 : QuadLayer := (.node layer6_3_part_0014 layer6_3_part_0029)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0031 : QuadLayer := (.leaf (sunMask%
    ["4z2364/1z3577/4z75/1z5549/8z7098/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0032 : QuadLayer := (.leaf (sunMask%
    ["4z5778/1z239/1z5710/8z1610/2z5326/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0033 : QuadLayer := (.node layer6_3_part_0031 layer6_3_part_0032)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0034 : QuadLayer := (.leaf (sunMask%
    ["1z2588/2z3192/1z1156/8z2482/4z4454/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0035 : QuadLayer := (.leaf (sunMask%
    ["8z4382/1z1151/4z4629/1z3281/1z4812/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0036 : QuadLayer := (.node layer6_3_part_0034 layer6_3_part_0035)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0037 : QuadLayer := (.node layer6_3_part_0033 layer6_3_part_0036)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0038 : QuadLayer := (.leaf (sunMask%
    ["1z748/4z1134/8z1810/1z112/4z1715/2z5278/8z4130/8z410/4z998/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0039 : QuadLayer := (.leaf (sunMask%
    ["4z1717/2z99/1z1406/2z155/1z4188/81z2351/8z16/2z90/1z5981/8z16/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0040 : QuadLayer := (.node layer6_3_part_0038 layer6_3_part_0039)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0041 : QuadLayer := (.leaf (sunMask%
    ["4z103/2z2011/4z4720/2z457/102z4249/1z4180/1z63/4z108/8z760/4z2979/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0042 : QuadLayer := (.leaf (sunMask%
    ["4z2253/1z1423/4z6894/2z1556/1z108/1z3857/1z2824/1z393/4z1017/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0043 : QuadLayer := (.node layer6_3_part_0041 layer6_3_part_0042)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0044 : QuadLayer := (.node layer6_3_part_0040 layer6_3_part_0043)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0045 : QuadLayer := (.node layer6_3_part_0037 layer6_3_part_0044)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0046 : QuadLayer := (.leaf (sunMask% ["1z12511/2z1187/1z1265/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0047 : QuadLayer := (.leaf (sunMask%
    ["2z36/2z216/8z3868/4z3017/8z3398/8z3910/4z651/1z1347/8z2070/2z480/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0048 : QuadLayer := (.node layer6_3_part_0046 layer6_3_part_0047)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0049 : QuadLayer := (.leaf (sunMask% ["8z5898/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0050 : QuadLayer := (.leaf (sunMask%
    ["8z325/48z13/400000002z305/4z889/1z2151/2z918/8z4541/4z7319/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0051 : QuadLayer := (.node layer6_3_part_0049 layer6_3_part_0050)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0052 : QuadLayer := (.node layer6_3_part_0048 layer6_3_part_0051)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0053 : QuadLayer := (.leaf (sunMask% ["2z4891/1z1231/4z1573/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0054 : QuadLayer := (.leaf (sunMask% ["1z5911/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0055 : QuadLayer := (.node layer6_3_part_0053 layer6_3_part_0054)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0056 : QuadLayer := (.leaf (sunMask%
    ["4z688/2z5422/8z56/1z216/8z2893/4z1736/4z2065/2z1566/1z953/8z1148/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0057 : QuadLayer := (.leaf (sunMask%
    ["8z542/1z1263/4z583/12z38/az869/2z6921/1z690/8z7645/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0058 : QuadLayer := (.node layer6_3_part_0056 layer6_3_part_0057)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0059 : QuadLayer := (.node layer6_3_part_0055 layer6_3_part_0058)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0060 : QuadLayer := (.node layer6_3_part_0052 layer6_3_part_0059)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0061 : QuadLayer := (.node layer6_3_part_0045 layer6_3_part_0060)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0062 : QuadLayer := (.node layer6_3_part_0030 layer6_3_part_0061)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0063 : QuadLayer := (.leaf (sunMask%
    ["2z217/9z24/1000000008z1295/1z517/1z1032/1z2993/4z674/1z11787/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0064 : QuadLayer := (.leaf (sunMask%
    ["2z2111/1z3434/4z3187/8z190/2z27/4z2334/2z2283/4z1414/4z2120/8z459/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0065 : QuadLayer := (.node layer6_3_part_0063 layer6_3_part_0064)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0066 : QuadLayer := (.leaf (sunMask% ["4z5892/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0067 : QuadLayer := (.leaf (sunMask% ["8z11165/8z215/2z419/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0068 : QuadLayer := (.node layer6_3_part_0066 layer6_3_part_0067)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0069 : QuadLayer := (.node layer6_3_part_0065 layer6_3_part_0068)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0070 : QuadLayer := (.leaf (sunMask%
    ["9z42/14z282/8z217/1z476/2z4524/8z694/2z4593/2z7519/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0071 : QuadLayer := (.leaf (sunMask% ["2z5903/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0072 : QuadLayer := (.node layer6_3_part_0070 layer6_3_part_0071)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0073 : QuadLayer := (.leaf (sunMask%
    ["4z3727/8z175/8z42/2z1163/8z4818/2z1444/1z869/1z3119/1z903/1z1180/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0074 : QuadLayer := (.leaf (sunMask%
    ["1z15435/8z217/1z1711/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0075 : QuadLayer := (.node layer6_3_part_0073 layer6_3_part_0074)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0076 : QuadLayer := (.node layer6_3_part_0072 layer6_3_part_0075)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0077 : QuadLayer := (.node layer6_3_part_0069 layer6_3_part_0076)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0078 : QuadLayer := (.leaf (sunMask%
    ["2z223/8z377/1z19/2z176/4000004z102/2z1054/8z5472/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0079 : QuadLayer := (.leaf (sunMask%
    ["8z2818/8z2007/8z4528/4z1634/8z16/8z543/2z3128/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0080 : QuadLayer := (.node layer6_3_part_0078 layer6_3_part_0079)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0081 : QuadLayer := (.leaf (sunMask%
    ["4z7100/1z5495/2z722/8z497/4z45/2z1795/2z4456/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0082 : QuadLayer := (.leaf (sunMask%
    ["8z221/8z510/8z100/2z10/80000000002z49/8z8227/8z2469/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0083 : QuadLayer := (.node layer6_3_part_0081 layer6_3_part_0082)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0084 : QuadLayer := (.node layer6_3_part_0080 layer6_3_part_0083)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0085 : QuadLayer := (.leaf (sunMask%
    ["8z120/4z286/4z31/8z159/1z541/9z8764/2z4400/8z1748/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0086 : QuadLayer := (.leaf (sunMask%
    ["4z5153/1z783/4z8075/4z507/8z36/8z949/2z5101/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0087 : QuadLayer := (.node layer6_3_part_0085 layer6_3_part_0086)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0088 : QuadLayer := (.leaf (sunMask%
    ["8z3357/4z137/8z11948/4z751/4z41/8z543/1z3327/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0089 : QuadLayer := (.leaf (sunMask%
    ["1z118/2z272/200001z543/4z17/2z24/2z12934/8z2025/8z1748/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0090 : QuadLayer := (.node layer6_3_part_0088 layer6_3_part_0089)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0091 : QuadLayer := (.node layer6_3_part_0087 layer6_3_part_0090)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0092 : QuadLayer := (.node layer6_3_part_0084 layer6_3_part_0091)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0093 : QuadLayer := (.node layer6_3_part_0077 layer6_3_part_0092)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0094 : QuadLayer := (.leaf (sunMask% [
    "1z1239/8z737/8z1806/1z17/1z743/8z433/400004z12/4z117/1z4227/1z3489/2z1972/4z193/2z10/",
    "1z3144/8z1314/2z430/40002z58/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0095 : QuadLayer := (.leaf (sunMask%
      ["8z15/4z543/8z147/2z82/4z1388/1z1791/1z543/6z5894/4z1961/2z3961/2z3161/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0096 : QuadLayer := (.node layer6_3_part_0094 layer6_3_part_0095)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0097 : QuadLayer := (.leaf (sunMask%
    ["2z12442/1z105/8082z521/1z128/2z1958/az49/8z13/4z587/2z651/88z1700/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0098 : QuadLayer := (.leaf (sunMask%
    ["8z237/2z6123/2z1081/1z1300/4z792/4z965/8z5618/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0099 : QuadLayer := (.node layer6_3_part_0097 layer6_3_part_0098)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0100 : QuadLayer := (.node layer6_3_part_0096 layer6_3_part_0099)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0101 : QuadLayer := (.leaf (sunMask%
    ["2z243/2z3938/2z10331/2z125/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0102 : QuadLayer := (.leaf (sunMask%
      ["1z950/2z4909/4z2436/8z298/1z26/4z6180/8z439/1z1870/8z1918/2z1197/8z420/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0103 : QuadLayer := (.node layer6_3_part_0101 layer6_3_part_0102)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0104 : QuadLayer := (.leaf (sunMask%
    ["1z1018/4z757/2z12290/2z2105/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0105 : QuadLayer := (.leaf (sunMask%
      ["1z760/88z6063/2z608/4z1764/2z4747/4z633/1z1851/4z1051/2z1628/1z648/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0106 : QuadLayer := (.node layer6_3_part_0104 layer6_3_part_0105)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0107 : QuadLayer := (.node layer6_3_part_0103 layer6_3_part_0106)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0108 : QuadLayer := (.node layer6_3_part_0100 layer6_3_part_0107)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0109 : QuadLayer := (.leaf (sunMask%
      ["1z1873/8z5136/1z1769/4z3547/1z32/4z630/8z18/201z46/8z1185/4z612/2002z760/1z2370/2z91/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0110 : QuadLayer := (.leaf (sunMask% [
    "1z543/4z330/2z1576/501z36/12108000008z19/4z513/2z69/4004z45/3z22/4z579/5z38/1z7394/10",
    "008z157/cz57/8z501/28z38/81z4575/4z855/800020020000001z761/8z2415/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0111 : QuadLayer := (.node layer6_3_part_0109 layer6_3_part_0110)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0112 : QuadLayer := (.leaf (sunMask%
      ["2z80/1z1265/1z1103/4z9999/8002z664/8z1182/2408z25/8z587/8z35/1z219/8z541/8z2450/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0113 : QuadLayer := (.leaf (sunMask% [
    "1z185/282z25/104000000244z15/8z299/80000000002z287/az27/400000001z731/48z28/8z3799/1z",
    "534/4z2724/4z297/5z27/2z623/10004z27/cz29/8z1815/1z1086/40048000002z3254/1z2423/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0114 : QuadLayer := (.node layer6_3_part_0112 layer6_3_part_0113)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0115 : QuadLayer := (.node layer6_3_part_0111 layer6_3_part_0114)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0116 : QuadLayer := (.leaf (sunMask%
      ["8z12351/1z102/2z544/2z105/8084z1304/2z106/104z1630/6z14/4z33/8000000000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0117 : QuadLayer := (.leaf (sunMask%
    ["2z190/1z2865/4z740/8z3089/2z6464/4z1205/8z3106/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0118 : QuadLayer := (.node layer6_3_part_0116 layer6_3_part_0117)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0119 : QuadLayer := (.leaf (sunMask% [
    "4z93/2z107/8z26/2z137/1z2260/4z1485/40000004z25/4z84/4z346/2z5415/2z1088/4z10/2z254/4",
    "z493/4008z107/1z532/8z2364/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0120 : QuadLayer := (.leaf (sunMask%
      ["1z4506/4z19/2z279/1z48/4z214/4z1259/6z760/1z1429/1z2854/2z784/2z4874/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0121 : QuadLayer := (.node layer6_3_part_0119 layer6_3_part_0120)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0122 : QuadLayer := (.node layer6_3_part_0118 layer6_3_part_0121)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0123 : QuadLayer := (.node layer6_3_part_0115 layer6_3_part_0122)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0124 : QuadLayer := (.node layer6_3_part_0108 layer6_3_part_0123)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0125 : QuadLayer := (.node layer6_3_part_0093 layer6_3_part_0124)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0126 : QuadLayer := (.node layer6_3_part_0062 layer6_3_part_0125)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0127 : QuadLayer := (.leaf (sunMask% ["4z8193/1z1592/1z8258/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0128 : QuadLayer := (.leaf (sunMask% ["2z539/1z11925/4z5652/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0129 : QuadLayer := (.node layer6_3_part_0127 layer6_3_part_0128)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0130 : QuadLayer := (.leaf (sunMask%
      ["1z2274/408z1010/8z1941/2z839/8z1560/2z1835/8z4399/8z76/1z1042/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0131 : QuadLayer := (.leaf (sunMask% [
    "8z2391/1z270/8z164/24z1413/8z647/1z3351/2z4806/8z216/2z432/2z332/804z660/1z1837/4z842",
    "/4z1992/1z507/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0132 : QuadLayer := (.node layer6_3_part_0130 layer6_3_part_0131)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0133 : QuadLayer := (.node layer6_3_part_0129 layer6_3_part_0132)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0134 : QuadLayer := (.leaf (sunMask%
      ["108z572/4z1421/8z398/1z3412/8z3148/2z7298/2z1438/1z601/8z1380/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0135 : QuadLayer := (.leaf (sunMask% [
    "8z7009/4z1727/2z665/2z975/2004z241/2z189/1z2810/42z433/4z657/1z446/2z217/8z536/8z647/",
    "8z396/1z2492/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0136 : QuadLayer := (.node layer6_3_part_0134 layer6_3_part_0135)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0137 : QuadLayer := (.leaf (sunMask% ["1z3895/4z216/1z14341/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0138 : QuadLayer := (.leaf (sunMask%
      ["4z8499/1z6485/8z3142/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0139 : QuadLayer := (.node layer6_3_part_0137 layer6_3_part_0138)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0140 : QuadLayer := (.node layer6_3_part_0136 layer6_3_part_0139)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0141 : QuadLayer := (.node layer6_3_part_0133 layer6_3_part_0140)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0142 : QuadLayer := (.leaf (sunMask%
      ["2z339/2z1920/1z1105/2z2163/8z356/2z1310/8z135/8z5057/1z781/2z3764/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0143 : QuadLayer := (.leaf (sunMask%
      ["4z10115/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0144 : QuadLayer := (.node layer6_3_part_0142 layer6_3_part_0143)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0145 : QuadLayer := (.leaf (sunMask% ["8z19149/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0146 : QuadLayer := (.leaf (sunMask%
      ["2z434/2z40/400000002z2464/2z1835/2z1928/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0147 : QuadLayer := (.node layer6_3_part_0145 layer6_3_part_0146)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0148 : QuadLayer := (.node layer6_3_part_0144 layer6_3_part_0147)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0149 : QuadLayer := (.leaf (sunMask%
      ["8z13071/2z1122/8z847/2z3764/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0150 : QuadLayer := (.leaf (sunMask%
    ["8z14194/8z279/8z2310/2z2021/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0151 : QuadLayer := (.node layer6_3_part_0149 layer6_3_part_0150)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0152 : QuadLayer := (.leaf (sunMask%
    ["4z446/2z3514/1z4619/4z1833/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0153 : QuadLayer := (.leaf (sunMask%
      ["4z7426/2z804/2z3764/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0154 : QuadLayer := (.node layer6_3_part_0152 layer6_3_part_0153)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0155 : QuadLayer := (.node layer6_3_part_0151 layer6_3_part_0154)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0156 : QuadLayer := (.node layer6_3_part_0148 layer6_3_part_0155)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0157 : QuadLayer := (.node layer6_3_part_0141 layer6_3_part_0156)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0158 : QuadLayer := (.leaf (sunMask%
      ["4z4880/1z11026/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0159 : QuadLayer := (.leaf (sunMask% [
    "2z15/8z146/8z3130/1z1781/2z1252/1z1277/1z3267/6z21/4z241/8z2310/2z49/8z194/1z1109/1z6",
    "66/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0160 : QuadLayer := (.node layer6_3_part_0158 layer6_3_part_0159)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0161 : QuadLayer := (.leaf (sunMask% ["2z376/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0162 : QuadLayer := (.leaf (sunMask% ["2z7562/802z7906/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0163 : QuadLayer := (.node layer6_3_part_0161 layer6_3_part_0162)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0164 : QuadLayer := (.node layer6_3_part_0160 layer6_3_part_0163)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0165 : QuadLayer := (.leaf (sunMask% ["8z13487/8z5319/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0166 : QuadLayer := (.leaf (sunMask%
      ["8z13533/4z5273/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0167 : QuadLayer := (.node layer6_3_part_0165 layer6_3_part_0166)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0168 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0169 : QuadLayer := (.leaf (sunMask%
      ["8z2176/104z760/2z108/4z978/8z107/1z710/4z3800/8z55/4z28/2z553/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0170 : QuadLayer := (.node layer6_3_part_0168 layer6_3_part_0169)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0171 : QuadLayer := (.node layer6_3_part_0167 layer6_3_part_0170)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0172 : QuadLayer := (.node layer6_3_part_0164 layer6_3_part_0171)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0173 : QuadLayer := (.leaf (sunMask%
    ["1z3622/2z1424/8z1196/2z6361/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0174 : QuadLayer := (.leaf (sunMask% [
    "4z648/2z723/18z3873/8z173/1z255/2z1986/1z555/2z217/8z1054/4z2641/2z517/8z1245/44z1089",
    "/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0175 : QuadLayer := (.node layer6_3_part_0173 layer6_3_part_0174)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0176 : QuadLayer := (.leaf (sunMask%
    ["2z3218/4z683/2z2818/1z3989/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0177 : QuadLayer := (.leaf (sunMask% [
    "18z363/801z435/1004z67/2z5980/2z23/4z651/1z1522/2z407/8z135/4z578/2z850/2z483/4z2017/",
    "4z1698/2z1763/4z1090/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0178 : QuadLayer := (.node layer6_3_part_0176 layer6_3_part_0177)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0179 : QuadLayer := (.node layer6_3_part_0175 layer6_3_part_0178)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0180 : QuadLayer := (.leaf (sunMask% ["4z7607/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0181 : QuadLayer := (.leaf (sunMask%
      ["4z11138/8z321/2010404z13/104z39/101z15/2z32/8z1883/1z5836/4z108/8z651/2z83/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0182 : QuadLayer := (.node layer6_3_part_0180 layer6_3_part_0181)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0183 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0184 : QuadLayer := (.leaf (sunMask% ["4z979/8z2925/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0185 : QuadLayer := (.node layer6_3_part_0183 layer6_3_part_0184)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0186 : QuadLayer := (.node layer6_3_part_0182 layer6_3_part_0185)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0187 : QuadLayer := (.node layer6_3_part_0179 layer6_3_part_0186)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0188 : QuadLayer := (.node layer6_3_part_0172 layer6_3_part_0187)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0189 : QuadLayer := (.node layer6_3_part_0157 layer6_3_part_0188)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0190 : QuadLayer := (.leaf (sunMask%
    ["2z1688/8z447/8z4407/2z2095/2z19/8z649/2z1591/401z1504/4z4950/2z2614/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0191 : QuadLayer := (.leaf (sunMask%
    ["4z48/2z231/4z5982/1z39/8z23/1z2809/8z1624/1004z1031/1z1148/8z499/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0192 : QuadLayer := (.node layer6_3_part_0190 layer6_3_part_0191)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0193 : QuadLayer := (.leaf (sunMask% [
    "2z11/2z55/8z11/10000004z630/1z159/1z48/2z1206/4z11346/1z1909/4z269/8z33/808z4782/8z17",
    "6/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0194 : QuadLayer := (.leaf (sunMask% [
    "8z848/1z1307/1z941/8z1548/1z86/1z717/4z643/2z5700/4z783/2z2468/8z269/8z23/4z3676/8z73",
    "5/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0195 : QuadLayer := (.node layer6_3_part_0193 layer6_3_part_0194)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0196 : QuadLayer := (.node layer6_3_part_0192 layer6_3_part_0195)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0197 : QuadLayer := (.leaf (sunMask% ["2z11268/1z8227/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0198 : QuadLayer := (.leaf (sunMask%
      ["4004z1350/2z1844/1z1268/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0199 : QuadLayer := (.node layer6_3_part_0197 layer6_3_part_0198)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0200 : QuadLayer := (.leaf (sunMask% ["14z13198/2z3113/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0201 : QuadLayer := (.leaf (sunMask%
    ["2z351/4z2171/4z13086/8z4423/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0202 : QuadLayer := (.node layer6_3_part_0200 layer6_3_part_0201)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0203 : QuadLayer := (.node layer6_3_part_0199 layer6_3_part_0202)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0204 : QuadLayer := (.node layer6_3_part_0196 layer6_3_part_0203)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0205 : QuadLayer := (.leaf (sunMask%
      ["4z3438/8z1066/4z19/2z88/8z2113/4z84/1z3099/2z20/8z28/8z78/3z357/4z5622/1800000001z35/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0206 : QuadLayer := (.leaf (sunMask%
      ["8z1086/2z3152/8z2313/8z48/10106z24/83z28/1z11/8z2654/4z2913/1z371/8z43/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0207 : QuadLayer := (.node layer6_3_part_0205 layer6_3_part_0206)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0208 : QuadLayer := (.leaf (sunMask%
      ["1z7917/88z27/8z1057/42z65/8z41/cz5436/1z28/1z2861/8z2872/4z108/8z62/1z44/1z44/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0209 : QuadLayer := (.leaf (sunMask% [
    "2z26/1z326/8z89/8001z14/1z839/1z29/9z77/12000400000010002z14/2z89/2z18/4z89/40008z14/",
    "8z2065/4z108/8z869/8z92/1z14/1z108/2z108/4z2076/4z967/4z819/400004z16/1z26/84z81/1z16",
    "/40000000008z107/1z108/6z39/1z827/102z28/2z60/20004z14/4z108/8z107/1z5437/48z107/8z10",
    "7/1z51/1z56/2z89/20004z14/4z108/8z43/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0210 : QuadLayer := (.node layer6_3_part_0208 layer6_3_part_0209)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0211 : QuadLayer := (.node layer6_3_part_0207 layer6_3_part_0210)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0212 : QuadLayer := (.leaf (sunMask% [
    "4z2151/8z75/1z1381/804z29/4z31/20001z5061/8z456/1z719/2z2500/108z417/4z2990/2z2634/2z",
    "41/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0213 : QuadLayer := (.leaf (sunMask%
    ["1z622/8z139/1z3518/2z5863/8z354/1z2346/2z3113/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0214 : QuadLayer := (.node layer6_3_part_0212 layer6_3_part_0213)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0215 : QuadLayer := (.leaf (sunMask%
      ["1z72/21z688/1z2063/8z2578/4z2029/1z3529/8z1881/2z1812/1z110/4z756/10002z67/8z360/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0216 : QuadLayer := (.leaf (sunMask% ["2z12571/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0217 : QuadLayer := (.node layer6_3_part_0215 layer6_3_part_0216)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0218 : QuadLayer := (.node layer6_3_part_0214 layer6_3_part_0217)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0219 : QuadLayer := (.node layer6_3_part_0211 layer6_3_part_0218)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0220 : QuadLayer := (.node layer6_3_part_0204 layer6_3_part_0219)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0221 : QuadLayer := (.leaf (sunMask%
      ["8z10067/1z3763/4z786/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0222 : QuadLayer := (.leaf (sunMask% ["8z10145/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0223 : QuadLayer := (.node layer6_3_part_0221 layer6_3_part_0222)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0224 : QuadLayer := (.leaf (sunMask%
      ["8z2416/4z10555/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0225 : QuadLayer := (.leaf (sunMask%
    ["4z869/1z4822/2z1263/1z8886/8z2420/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0226 : QuadLayer := (.node layer6_3_part_0224 layer6_3_part_0225)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0227 : QuadLayer := (.node layer6_3_part_0223 layer6_3_part_0226)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0228 : QuadLayer := (.leaf (sunMask% [
    "4z947/8z2004/8z1010/2z348/4z307/2z57/2z2134/8z1362/8z5545/2z336/8z553/4z80/1000000800",
    "00000002z343/8z325/4z4208/1z35/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0229 : QuadLayer := (.leaf (sunMask% [
    "4z53/20100002z12/1z414/2z11/4z113/84z49/8z438/8z2296/4z470/2z404/8z133/1z3230/2z2849/",
    "1z5460/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0230 : QuadLayer := (.node layer6_3_part_0228 layer6_3_part_0229)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0231 : QuadLayer := (.leaf (sunMask% [
    "1z71/4z764/8z866/1008z39/1z2891/2z1339/4z265/8z603/4z1151/1z13/8z865/4z6579/8z1796/4z",
    "758/4z597/1z1687/4z82/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0232 : QuadLayer := (.leaf (sunMask% [
    "2z473/400000008002z815/4z7119/4z38/1z1530/1z599/2z44/8z12/4z1251/4z39/8z714/8000002z4",
    "0/2z3578/1z372/1z250/2z3128/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0233 : QuadLayer := (.node layer6_3_part_0231 layer6_3_part_0232)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0234 : QuadLayer := (.node layer6_3_part_0230 layer6_3_part_0233)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0235 : QuadLayer := (.node layer6_3_part_0227 layer6_3_part_0234)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0236 : QuadLayer := (.leaf (sunMask%
      ["8z2253/4z3652/8z1506/1z458/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0237 : QuadLayer := (.leaf (sunMask% ["4z19655/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0238 : QuadLayer := (.node layer6_3_part_0236 layer6_3_part_0237)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0239 : QuadLayer := (.leaf (sunMask%
      ["8z11581/2z295/8z6425/8z1446/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0240 : QuadLayer := (.leaf (sunMask%
      ["8z9667/8z2734/2z7332/8z10/1z11/4z812/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0241 : QuadLayer := (.node layer6_3_part_0239 layer6_3_part_0240)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0242 : QuadLayer := (.node layer6_3_part_0238 layer6_3_part_0241)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0243 : QuadLayer := (.leaf (sunMask%
      ["4z10852/8z2214/8z116/8z1965/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0244 : QuadLayer := (.leaf (sunMask%
    ["2z732/4z4189/8z7997/2z2962/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0245 : QuadLayer := (.node layer6_3_part_0243 layer6_3_part_0244)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0246 : QuadLayer := (.leaf (sunMask% ["4z11076/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0247 : QuadLayer := (.leaf (sunMask%
      ["8z3839/2z2917/1z12140/1400008z818/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0248 : QuadLayer := (.node layer6_3_part_0246 layer6_3_part_0247)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0249 : QuadLayer := (.node layer6_3_part_0245 layer6_3_part_0248)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0250 : QuadLayer := (.node layer6_3_part_0242 layer6_3_part_0249)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0251 : QuadLayer := (.node layer6_3_part_0235 layer6_3_part_0250)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0252 : QuadLayer := (.node layer6_3_part_0220 layer6_3_part_0251)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0253 : QuadLayer := (.node layer6_3_part_0189 layer6_3_part_0252)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0254 : QuadLayer := (.node layer6_3_part_0126 layer6_3_part_0253)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0255 : QuadLayer := (.leaf (sunMask%
    ["2z2936/2z1160/1z686/8z4263/4z2506/2z2339/2z2643/2z1853/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0256 : QuadLayer := (.leaf (sunMask% ["2z5101/2z5980/1z4800/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0257 : QuadLayer := (.node layer6_3_part_0255 layer6_3_part_0256)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0258 : QuadLayer := (.leaf (sunMask%
      ["4z1082/1z4160/2z3986/1z1522/4z4622/4z5093/4z111/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0259 : QuadLayer := (.leaf (sunMask% [
    "2z604/4z25/8z107/1z348/8z1408/4z1973/2z544/2z3882/8z4852/2z689/4z396/1z64/4z3584/2z13",
    "/2z1851/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0260 : QuadLayer := (.node layer6_3_part_0258 layer6_3_part_0259)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0261 : QuadLayer := (.node layer6_3_part_0257 layer6_3_part_0260)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0262 : QuadLayer := (.leaf (sunMask%
      ["1z859/1z3103/4z483/8z1740/1z886/4z944/2z5352/2z328/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0263 : QuadLayer := (.leaf (sunMask%
      ["8z3805/4z3576/2z2192/1z2847/8z3944/8z3879/8z115/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0264 : QuadLayer := (.node layer6_3_part_0262 layer6_3_part_0263)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0265 : QuadLayer := (.leaf (sunMask%
      ["2z11308/2z2393/8z5774/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0266 : QuadLayer := (.leaf (sunMask% [
    "4z4253/4z1314/8z320/4z53/1z54/8z656/2z2077/2z227/8z1106/1z931/2z1135/8z75/2z4339/2z15",
    "/4z333/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0267 : QuadLayer := (.node layer6_3_part_0265 layer6_3_part_0266)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0268 : QuadLayer := (.node layer6_3_part_0264 layer6_3_part_0267)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0269 : QuadLayer := (.node layer6_3_part_0261 layer6_3_part_0268)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0270 : QuadLayer := (.leaf (sunMask% ["4z218/4z5618/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0271 : QuadLayer := (.leaf (sunMask%
      ["2z7957/1z3623/2z434/2z1411/8z3258/8z2058/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0272 : QuadLayer := (.node layer6_3_part_0270 layer6_3_part_0271)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0273 : QuadLayer := (.leaf (sunMask%
      ["1z6233/1z3559/2z228/4z4926/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0274 : QuadLayer := (.leaf (sunMask% ["8z5484/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0275 : QuadLayer := (.node layer6_3_part_0273 layer6_3_part_0274)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0276 : QuadLayer := (.node layer6_3_part_0272 layer6_3_part_0275)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0277 : QuadLayer := (.leaf (sunMask% ["8z543/8z4297/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0278 : QuadLayer := (.leaf (sunMask%
    ["1z5388/4z3517/2z202/1z3951/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0279 : QuadLayer := (.node layer6_3_part_0277 layer6_3_part_0278)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0280 : QuadLayer := (.leaf (sunMask%
    ["1z9137/1z3297/1z652/4z1736/1z2607/2z2065/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0281 : QuadLayer := (.leaf (sunMask%
      ["1z4714/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0282 : QuadLayer := (.node layer6_3_part_0280 layer6_3_part_0281)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0283 : QuadLayer := (.node layer6_3_part_0279 layer6_3_part_0282)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0284 : QuadLayer := (.node layer6_3_part_0276 layer6_3_part_0283)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0285 : QuadLayer := (.node layer6_3_part_0269 layer6_3_part_0284)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0286 : QuadLayer := (.leaf (sunMask% [
    "8z333/1z321/4z1772/1z58/1z17/8z54/201z48/4z29/2z756/8z936/1z325/18z70/4z471/1z265/1z3",
    "879/1z1418/8z26/1z649/8z66/8z773/8z436/8z335/2z1482/1z554/8z4074/4z1441/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0287 : QuadLayer := (.leaf (sunMask%
    ["4z3430/8z5872/2z5000/4z1403/4z3133/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0288 : QuadLayer := (.node layer6_3_part_0286 layer6_3_part_0287)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0289 : QuadLayer := (.leaf (sunMask% [
    "2z76/8z1609/4z1306/2z385/2z4910/2z586/4z1937/4z849/4z423/8z3635/1z1828/4z1421/1z269/4",
    "z17/8z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0290 : QuadLayer := (.leaf (sunMask%
    ["2z107/2z5191/1z5672/8z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0291 : QuadLayer := (.node layer6_3_part_0289 layer6_3_part_0290)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0292 : QuadLayer := (.node layer6_3_part_0288 layer6_3_part_0291)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0293 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0294 : QuadLayer := (.leaf (sunMask%
    ["2z889/4z4478/4z9182/2z81/2z93/1z1175/2z869/2z2958/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0295 : QuadLayer := (.node layer6_3_part_0293 layer6_3_part_0294)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0296 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0297 : QuadLayer := (.leaf (sunMask%
    ["4z1990/4z483/8z6841/2z1135/4z91/2z279/4z3494/8z43/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0298 : QuadLayer := (.node layer6_3_part_0296 layer6_3_part_0297)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0299 : QuadLayer := (.node layer6_3_part_0295 layer6_3_part_0298)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0300 : QuadLayer := (.node layer6_3_part_0292 layer6_3_part_0299)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0301 : QuadLayer := (.leaf (sunMask% [
    "1z433/2z4515/2000000002z4578/4z2716/2z307/8z355/8z1931/8z3067/4z193/2z384/4z311/1z938",
    "/2z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0302 : QuadLayer := (.leaf (sunMask%
    ["2z1747/4z5950/2z2656/8z2404/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0303 : QuadLayer := (.node layer6_3_part_0301 layer6_3_part_0302)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0304 : QuadLayer := (.leaf (sunMask% [
    "8z1592/4z1074/1z125/4z539/1z786/8z1826/8000002z6847/2z1416/2z565/8z517/1z149/1z586/4z",
    "416/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0305 : QuadLayer := (.leaf (sunMask%
    ["4z4667/1z11817/8z1472/8z2404/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0306 : QuadLayer := (.node layer6_3_part_0304 layer6_3_part_0305)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0307 : QuadLayer := (.node layer6_3_part_0303 layer6_3_part_0306)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0308 : QuadLayer := (.leaf (sunMask% [
    "4z331/4z1027/4z1281/1z1429/8z832/1z423/2z561/1z50/1z3458/2z2480/4z4440/800000004z345/",
    "2z1747/4z134/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0309 : QuadLayer := (.leaf (sunMask%
    ["4z1957/8z11980/4z2384/8z2236/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0310 : QuadLayer := (.node layer6_3_part_0308 layer6_3_part_0309)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0311 : QuadLayer := (.leaf (sunMask% [
    "8z1867/2z45/1z174/2z104/1000002z49/4z12/1z1024/8z351/2z58/2z370/1z1493/2z214/2z49/1z4",
    "79/2z327/4z555/4z196/2z2093/24z48/1z305/1z187/4z1450/8z4215/4z1182/2z1988/8z1449/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0312 : QuadLayer := (.leaf (sunMask%
    ["8z6010/8z1597/2z3914/1z776/8z5598/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0313 : QuadLayer := (.node layer6_3_part_0311 layer6_3_part_0312)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0314 : QuadLayer := (.node layer6_3_part_0310 layer6_3_part_0313)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0315 : QuadLayer := (.node layer6_3_part_0307 layer6_3_part_0314)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0316 : QuadLayer := (.node layer6_3_part_0300 layer6_3_part_0315)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0317 : QuadLayer := (.node layer6_3_part_0285 layer6_3_part_0316)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0318 : QuadLayer := (.leaf (sunMask%
    ["8z2605/4z7996/1z14/1z1290/4z1355/1z5181/1z889/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0319 : QuadLayer := (.leaf (sunMask%
      ["4z5862/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0320 : QuadLayer := (.node layer6_3_part_0318 layer6_3_part_0319)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0321 : QuadLayer := (.leaf (sunMask% ["2z4655/1z49/8z13738/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0322 : QuadLayer := (.leaf (sunMask%
      ["4z5857/1z6071/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0323 : QuadLayer := (.node layer6_3_part_0321 layer6_3_part_0322)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0324 : QuadLayer := (.node layer6_3_part_0320 layer6_3_part_0323)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0325 : QuadLayer := (.leaf (sunMask% ["2z2635/8z22/4z7205/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0326 : QuadLayer := (.leaf (sunMask% ["1z14255/4z4621/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0327 : QuadLayer := (.node layer6_3_part_0325 layer6_3_part_0326)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0328 : QuadLayer := (.leaf (sunMask%
      ["41z3605/8z2036/4z2279/1z4569/4z3711/2z909/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0329 : QuadLayer := (.leaf (sunMask% ["1z5869/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0330 : QuadLayer := (.node layer6_3_part_0328 layer6_3_part_0329)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0331 : QuadLayer := (.node layer6_3_part_0327 layer6_3_part_0330)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0332 : QuadLayer := (.node layer6_3_part_0324 layer6_3_part_0331)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0333 : QuadLayer := (.leaf (sunMask% ["21z49/1z5440/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0334 : QuadLayer := (.leaf (sunMask%
      ["4z7381/8z243/8z12649/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0335 : QuadLayer := (.node layer6_3_part_0333 layer6_3_part_0334)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0336 : QuadLayer := (.leaf (sunMask%
    ["8z3149/8z324/1z2554/4z6619/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0337 : QuadLayer := (.leaf (sunMask%
    ["4z20/1z303/2z1023/8z2867/4z2958/1z60/1z2283/2z1315/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0338 : QuadLayer := (.node layer6_3_part_0336 layer6_3_part_0337)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0339 : QuadLayer := (.node layer6_3_part_0335 layer6_3_part_0338)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0340 : QuadLayer := (.leaf (sunMask%
    ["2z1739/1z978/2z9134/2z4008/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0341 : QuadLayer := (.leaf (sunMask% ["1z2077/2z16115/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0342 : QuadLayer := (.node layer6_3_part_0340 layer6_3_part_0341)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0343 : QuadLayer := (.leaf (sunMask% [
    "1z1824/4z12/4z15/2z25/1z299/1z201/8z15/4z25/2z1503/8z1121/2z1873/8z129/1z22/1z194/400",
    "3z16/8z25/4z834/8z1570/1z74/1z50/2z432/804z106/4z634/4z159/4002z16/8z277/4z88/4z179/2",
    "z4619/2z1819/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0344 : QuadLayer := (.leaf (sunMask% ["2z9958/4z2013/1z4605/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0345 : QuadLayer := (.node layer6_3_part_0343 layer6_3_part_0344)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0346 : QuadLayer := (.node layer6_3_part_0342 layer6_3_part_0345)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0347 : QuadLayer := (.node layer6_3_part_0339 layer6_3_part_0346)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0348 : QuadLayer := (.node layer6_3_part_0332 layer6_3_part_0347)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0349 : QuadLayer := (.leaf (sunMask%
      ["2z32/1z697/4z2931/4001z31/9z107/12z53/1z108/2z2481/1z815/1z531/1z9328/4z2185/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0350 : QuadLayer := (.leaf (sunMask% ["4z912/4z5638/4z13723/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0351 : QuadLayer := (.node layer6_3_part_0349 layer6_3_part_0350)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0352 : QuadLayer := (.leaf (sunMask% ["2z2678/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0353 : QuadLayer := (.leaf (sunMask% ["1z554/1z1471/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0354 : QuadLayer := (.node layer6_3_part_0352 layer6_3_part_0353)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0355 : QuadLayer := (.node layer6_3_part_0351 layer6_3_part_0354)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0356 : QuadLayer := (.leaf (sunMask%
      ["1z33/8z5527/1z543/2z4559/400804z19/2z1497/4z5959/8z2143/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0357 : QuadLayer := (.leaf (sunMask%
      ["8z107/1z6140/2z1292/8z132/1z204/1z3463/4z228/4z1017/2z2030/2z217/1z321/8z1610/4z3662/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0358 : QuadLayer := (.node layer6_3_part_0356 layer6_3_part_0357)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0359 : QuadLayer := (.leaf (sunMask%
      ["2z67/2z6129/2z432/202z325/1z5156/2z2672/1z45/1z260/41z10/200800008z1522/2z3745/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0360 : QuadLayer := (.leaf (sunMask% [
    "8z2672/8z1411/4z979/2z480/4z1567/4z3313/8z1267/2z1944/8z336/8z3739/41z219/4z387/4z924",
    "/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0361 : QuadLayer := (.node layer6_3_part_0359 layer6_3_part_0360)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0362 : QuadLayer := (.node layer6_3_part_0358 layer6_3_part_0361)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0363 : QuadLayer := (.node layer6_3_part_0355 layer6_3_part_0362)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0364 : QuadLayer := (.leaf (sunMask% ["2z6226/4z1235/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0365 : QuadLayer := (.leaf (sunMask%
      ["8z4268/8z5679/8z7090/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0366 : QuadLayer := (.node layer6_3_part_0364 layer6_3_part_0365)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0367 : QuadLayer := (.leaf (sunMask%
      ["1z1193/8z1074/8z2894/4z46/az1626/4z16/1z2271/8z4972/2002z914/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0368 : QuadLayer := (.leaf (sunMask%
      ["4z650/214z107/2z4047/1z108/2z1116/2z1359/4z102/800000800001z6845/4z3876/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0369 : QuadLayer := (.node layer6_3_part_0367 layer6_3_part_0368)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0370 : QuadLayer := (.node layer6_3_part_0366 layer6_3_part_0369)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0371 : QuadLayer := (.leaf (sunMask% ["18z16626/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0372 : QuadLayer := (.leaf (sunMask% ["1z327/2z1815/4z16049/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0373 : QuadLayer := (.node layer6_3_part_0371 layer6_3_part_0372)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0374 : QuadLayer := (.leaf (sunMask%
    ["801z6695/1z1567/8z5446/2z482/4z57/1z811/8000004z2001/1z1121/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0375 : QuadLayer := (.leaf (sunMask% ["2z44/1z282/8z325/1z923/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0376 : QuadLayer := (.node layer6_3_part_0374 layer6_3_part_0375)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0377 : QuadLayer := (.node layer6_3_part_0373 layer6_3_part_0376)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0378 : QuadLayer := (.node layer6_3_part_0370 layer6_3_part_0377)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0379 : QuadLayer := (.node layer6_3_part_0363 layer6_3_part_0378)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0380 : QuadLayer := (.node layer6_3_part_0348 layer6_3_part_0379)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0381 : QuadLayer := (.node layer6_3_part_0317 layer6_3_part_0380)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0382 : QuadLayer := (.leaf (sunMask%
      ["4z1994/2z223/2z277/2z325/1z3360/2z7128/1z715/2z1195/1z46/1z52/8z1111/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0383 : QuadLayer := (.leaf (sunMask% ["1z6576/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0384 : QuadLayer := (.node layer6_3_part_0382 layer6_3_part_0383)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0385 : QuadLayer := (.leaf (sunMask%
      ["1z603/8z482/2z446/2z7461/8z5814/1z1164/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0386 : QuadLayer := (.leaf (sunMask%
      ["4z277/4z427/1z2138/8z563/8z629/8z20/8z325/4z87/104z18/cz2066/1z10637/8z351/100000000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0387 : QuadLayer := (.node layer6_3_part_0385 layer6_3_part_0386)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0388 : QuadLayer := (.node layer6_3_part_0384 layer6_3_part_0387)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0389 : QuadLayer := (.leaf (sunMask% [
    "1002z22/14z410/2z105/2z217/8z848/2z349/8z216/2z105/2z23/1z159/4z33/8z215/4z3203/4z359",
    "3/8208z18/2z31/5z25/4z302/1z1841/8z221/8z4613/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0390 : QuadLayer := (.leaf (sunMask%
      ["1z652/4z2773/4z422/11z977/2z520/4z3350/1z3196/4z1061/1z429/1z6576/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0391 : QuadLayer := (.node layer6_3_part_0389 layer6_3_part_0390)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0392 : QuadLayer := (.leaf (sunMask% [
    "1z1226/2z295/4z216/1z3127/200cz22/2z82/4z216/1z183/2z2296/2z20/8z216/208z891/8z153/8z",
    "86/2208z35/1z21/1200000002z982/4z2078/1z3935/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0393 : QuadLayer := (.leaf (sunMask%
      ["4z487/2z1358/2z140/208z432/2z2686/8z287/1z722/8z3477/1z2679/4z4326/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0394 : QuadLayer := (.node layer6_3_part_0392 layer6_3_part_0393)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0395 : QuadLayer := (.node layer6_3_part_0391 layer6_3_part_0394)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0396 : QuadLayer := (.node layer6_3_part_0388 layer6_3_part_0395)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0397 : QuadLayer := (.leaf (sunMask%
    ["1z396/1z7209/8z1176/1z233/14z2108/4z299/2z2185/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0398 : QuadLayer := (.leaf (sunMask% ["4z12640/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0399 : QuadLayer := (.node layer6_3_part_0397 layer6_3_part_0398)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0400 : QuadLayer := (.leaf (sunMask%
      ["8z485/2z451/1z1072/1002z1416/8z2112/4z2143/8z341/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0401 : QuadLayer := (.leaf (sunMask% ["2z19606/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0402 : QuadLayer := (.node layer6_3_part_0400 layer6_3_part_0401)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0403 : QuadLayer := (.node layer6_3_part_0399 layer6_3_part_0402)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0404 : QuadLayer := (.leaf (sunMask%
    ["2z3568/2z217/4z401/2z3248/1z4980/8z2022/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0405 : QuadLayer := (.leaf (sunMask%
      ["1z4264/1z6007/1z310/8z427/2z865/4z106/8z85/88z15/200001z412/4z21/1z4450/1z747/8z2201/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0406 : QuadLayer := (.node layer6_3_part_0404 layer6_3_part_0405)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0407 : QuadLayer := (.leaf (sunMask%
      ["1z4755/8z929/2z6136/4z189/1z570/2z1928/1z2991/4z216/1z382/8z32/4z1989/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0408 : QuadLayer := (.leaf (sunMask% ["4z4326/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0409 : QuadLayer := (.node layer6_3_part_0407 layer6_3_part_0408)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0410 : QuadLayer := (.node layer6_3_part_0406 layer6_3_part_0409)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0411 : QuadLayer := (.node layer6_3_part_0403 layer6_3_part_0410)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0412 : QuadLayer := (.node layer6_3_part_0396 layer6_3_part_0411)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0413 : QuadLayer := (.leaf (sunMask%
      ["8z779/1z8375/2z434/24z57/1z1136/2z6089/2z78/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0414 : QuadLayer := (.leaf (sunMask% ["2z8916/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0415 : QuadLayer := (.node layer6_3_part_0413 layer6_3_part_0414)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0416 : QuadLayer := (.leaf (sunMask%
      ["2z326/8z937/4z518/1z381/2z1420/1z12/2z204/cz148/4z4744/8z3045/1z72/8z841/1z7332/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0417 : QuadLayer := (.leaf (sunMask% ["8z446/2z10124/2z6342/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0418 : QuadLayer := (.node layer6_3_part_0416 layer6_3_part_0417)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0419 : QuadLayer := (.node layer6_3_part_0415 layer6_3_part_0418)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0420 : QuadLayer := (.leaf (sunMask%
      ["8z205/1z10/2z138/8z1490/4z78/1z30/2z324/2z16/1z433/8z1179/1z444/2z1267/4z1498/1z9460/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0421 : QuadLayer := (.leaf (sunMask% ["8z11177/4z4500/1z4485/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0422 : QuadLayer := (.node layer6_3_part_0420 layer6_3_part_0421)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0423 : QuadLayer := (.leaf (sunMask%
      ["4z779/1002z24/2z406/1z4418/4z4280/2z1739/2z3004/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0424 : QuadLayer := (.leaf (sunMask% ["4z17282/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0425 : QuadLayer := (.node layer6_3_part_0423 layer6_3_part_0424)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0426 : QuadLayer := (.node layer6_3_part_0422 layer6_3_part_0425)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0427 : QuadLayer := (.node layer6_3_part_0419 layer6_3_part_0426)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0428 : QuadLayer := (.leaf (sunMask% ["8z601/21z4099/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0429 : QuadLayer := (.leaf (sunMask% [
    "2z42/1z20/4z522/2z24/4z1204/8z1844/2z43/4z64/4z76/2z64/8z225/1z3737/8z5028/4001z75/8z",
    "325/4z120/4z214/8z128/4z3911/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0430 : QuadLayer := (.node layer6_3_part_0428 layer6_3_part_0429)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0431 : QuadLayer := (.leaf (sunMask% ["8z97/1z7877/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0432 : QuadLayer := (.leaf (sunMask% ["1z10434/2z7125/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0433 : QuadLayer := (.node layer6_3_part_0431 layer6_3_part_0432)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0434 : QuadLayer := (.node layer6_3_part_0430 layer6_3_part_0433)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0435 : QuadLayer := (.leaf (sunMask%
      ["2z1218/8z408/4z15/8z1876/8z892/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0436 : QuadLayer := (.leaf (sunMask% [
    "4z650/1z33/2z75/1z1862/8z1069/1z4366/2z286/1z3125/2z473/4z3336/2z13/1z1677/2z420/1z23",
    "65/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0437 : QuadLayer := (.node layer6_3_part_0435 layer6_3_part_0436)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0438 : QuadLayer := (.leaf (sunMask%
    ["2z54/8z105/4z330/8z67/8z10043/1z6451/8z3194/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0439 : QuadLayer := (.leaf (sunMask% [
    "4z39/2z68/8z197/2z18/2z325/1z58/1z49/2z108/4z197/1z18/1z108/2z254/1z70/1z326/8z107/1z",
    "108/2z217/8z325/4z108/8z107/1z217/4z108/8z325/4z325/2z108/4z216/1z326/8z39/4z67/1z108",
    "/2z217/8z107/1z261/8z64/8z325/4z108/8z2065/4z108/8z107/1z217/4z108/8z325/4z325/2z108/",
    "4z3044/4z108/8z201/8z14/2z108/4z325/2z323/801000000001z81/4008z14/2000000002z99/4z216",
    "/1z108/2z325/1z326/8z107/1z217/4z108/8z325/4z325/2z108/4z1086/1z326/8z325/4000000004z",
    "80/8002z15/8z325/4z325/2z108/4z1422/8z98/1000000001z99/2z652/8000000008z13/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0440 : QuadLayer := (.node layer6_3_part_0438 layer6_3_part_0439)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0441 : QuadLayer := (.node layer6_3_part_0437 layer6_3_part_0440)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0442 : QuadLayer := (.node layer6_3_part_0434 layer6_3_part_0441)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0443 : QuadLayer := (.node layer6_3_part_0427 layer6_3_part_0442)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0444 : QuadLayer := (.node layer6_3_part_0412 layer6_3_part_0443)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0445 : QuadLayer := (.leaf (sunMask% [
    "4z1185/2z35/4z1331/8z813/8z2342/1z4497/8z216/2z215/1z1528/2z36/4z912/2z375/4z1682/1z7",
    "87/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0446 : QuadLayer := (.leaf (sunMask%
    ["2z6454/2z6396/2z545/1z3150/4z1287/4z1726/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0447 : QuadLayer := (.node layer6_3_part_0445 layer6_3_part_0446)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0448 : QuadLayer := (.leaf (sunMask%
    ["4z220/8z2530/4z6523/8z2631/4z2837/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0449 : QuadLayer := (.leaf (sunMask% [
    "4z325/21z22/4z114/1z295/11z651/80008z2298/8z1571/4z324/4z73/8z541/2z1018/8z309/8z3860",
    "/8z650/20002z63/4z158/8z168/1z82/2z203/2z257/1z1774/8z106/1z657/2z22/az18/c2z2646/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0450 : QuadLayer := (.node layer6_3_part_0448 layer6_3_part_0449)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0451 : QuadLayer := (.node layer6_3_part_0447 layer6_3_part_0450)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0452 : QuadLayer := (.leaf (sunMask%
      ["4z335/4z1899/4z464/6z978/4z2070/2z2294/2z420/1z514/4z7449/2z4100/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0453 : QuadLayer := (.leaf (sunMask%
      ["4z8078/8z2003/2z6992/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0454 : QuadLayer := (.node layer6_3_part_0452 layer6_3_part_0453)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0455 : QuadLayer := (.leaf (sunMask%
      ["2z82/2z776/8z3699/8z758/1z18/4z1130/8z318/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0456 : QuadLayer := (.leaf (sunMask%
      ["4z1858/8z481/4z5216/80040000002z778/4z199/4z1845/1z4379/1z5759/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0457 : QuadLayer := (.node layer6_3_part_0455 layer6_3_part_0456)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0458 : QuadLayer := (.node layer6_3_part_0454 layer6_3_part_0457)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0459 : QuadLayer := (.node layer6_3_part_0451 layer6_3_part_0458)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0460 : QuadLayer := (.leaf (sunMask% ["1z4187/4z58/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0461 : QuadLayer := (.leaf (sunMask% ["2z19563/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0462 : QuadLayer := (.node layer6_3_part_0460 layer6_3_part_0461)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0463 : QuadLayer := (.leaf (sunMask%
      ["1z818/4z35/4z2472/2008z15/22z651/8z516/2z217/82z757/8z1306/4z33/8z439/1z3684/2z561/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0464 : QuadLayer := (.leaf (sunMask%
    ["2z4953/8z475/2z100/1z324/2z75/1z33/1z4045/8z103/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0465 : QuadLayer := (.node layer6_3_part_0463 layer6_3_part_0464)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0466 : QuadLayer := (.node layer6_3_part_0462 layer6_3_part_0465)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0467 : QuadLayer := (.leaf (sunMask% [
    "4z276/1z327/1z559/8z651/2z164/8z1084/8z627/8z21/1z132/4z103/4z90/1z452/8z907/4z28/8z2",
    "1/1z316/1z463/8z1124/8z1380/8z630/2z4564/4z971/2z445/1z1070/8z516/4z30/29z24/8z2620/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0468 : QuadLayer := (.leaf (sunMask% [
    "1z633/2z1128/4z106/108002z539/1z217/4z108/804z16/2z415/8z106/210004z322/8z542/1z217/4",
    "z108/8z434/9z106/21z759/108002z213/20008z96/2000000040000000008z424/4z98/184000001080",
    "02z5868/2z108/4z395/104z36/4z106/108002z980/8z320/8z434/8z101/1000001z624/2z20/800000",
    "04z17/8z90/8z1947/4000000002z572/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0469 : QuadLayer := (.node layer6_3_part_0467 layer6_3_part_0468)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0470 : QuadLayer := (.leaf (sunMask% [
    "1z2326/8z107/8z887/1z21/8z628/204z18/102z165/1z28/81z1183/8z338/4z20/2z14/8z62/4z89/1",
    "z27/1z120/8z8033/408z1546/1z376/1001z689/8z546/4z2647/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0471 : QuadLayer := (.leaf (sunMask% [
    "8z24/4z104/2z153/1z172/4z107/2z1463/1z18/1z116/8z81/4z543/8z619/8z3324/4z4348/2z1036/",
    "4z1025/1z929/4z449/4z717/2z22/a08z17/201z2066/8z31/2z545/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0472 : QuadLayer := (.node layer6_3_part_0470 layer6_3_part_0471)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0473 : QuadLayer := (.node layer6_3_part_0469 layer6_3_part_0472)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0474 : QuadLayer := (.node layer6_3_part_0466 layer6_3_part_0473)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0475 : QuadLayer := (.node layer6_3_part_0459 layer6_3_part_0474)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0476 : QuadLayer := (.leaf (sunMask% ["2z11361/4z7945/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0477 : QuadLayer := (.leaf (sunMask%
      ["2z10/1z1307/2z305/1z16/8z499/4z1088/8z11447/1z1771/4z914/1z3260/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0478 : QuadLayer := (.node layer6_3_part_0476 layer6_3_part_0477)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0479 : QuadLayer := (.leaf (sunMask%
    ["4z440/8z2520/8z3360/1z4459/4z2038/2z1204/8z635/8z760/4z4933/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0480 : QuadLayer := (.leaf (sunMask%
    ["8z585/8z684/2z710/8z236/8z976/4z7915/1z2389/4z2417/8z484/4z796/1z18/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0481 : QuadLayer := (.node layer6_3_part_0479 layer6_3_part_0480)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0482 : QuadLayer := (.node layer6_3_part_0478 layer6_3_part_0481)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0483 : QuadLayer := (.leaf (sunMask%
    ["8z7998/1z2679/2z4173/2z3891/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0484 : QuadLayer := (.leaf (sunMask%
      ["4z3128/8z7925/8z2093/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0485 : QuadLayer := (.node layer6_3_part_0483 layer6_3_part_0484)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0486 : QuadLayer := (.leaf (sunMask%
      ["1z3572/8z2187/200000004z207/840004z959/8z107/1z3933/1z269/8z1394/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0487 : QuadLayer := (.leaf (sunMask%
["4z327/1z1197/1z5482/2z2721/4z1439/8z249/2z764/1z2995/8z698/100000002z53/2z863/8z1394/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0488 : QuadLayer := (.node layer6_3_part_0486 layer6_3_part_0487)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0489 : QuadLayer := (.node layer6_3_part_0485 layer6_3_part_0488)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0490 : QuadLayer := (.node layer6_3_part_0482 layer6_3_part_0489)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0491 : QuadLayer := (.leaf (sunMask%
    ["2z5735/8z3093/1z4190/4z6286/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0492 : QuadLayer := (.leaf (sunMask%
      ["1z726/2z12954/2z2355/1z239/4z3756/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0493 : QuadLayer := (.node layer6_3_part_0491 layer6_3_part_0492)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0494 : QuadLayer := (.leaf (sunMask%
      ["2z468/1z3485/8z276/4z2124/4z5308/1z2484/2z6352/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0495 : QuadLayer := (.leaf (sunMask%
      ["2z1459/2z5844/2z12556/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0496 : QuadLayer := (.node layer6_3_part_0494 layer6_3_part_0495)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0497 : QuadLayer := (.node layer6_3_part_0493 layer6_3_part_0496)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0498 : QuadLayer := (.leaf (sunMask% [
    "1z322/1z220/2z77/4z284/1z339/2z48/1z168/4z107/1z437/1z3207/2z4510/8z216/2z217/8z48/4z",
    "509/2z694/2z594/8z274/2z53/4z1627/4z1520/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0499 : QuadLayer := (.leaf (sunMask% [
    "2z55/1z211/2z1854/8z11158/4z385/4z600/4z158/82001z649/8z216/2z543/8002z48/200002z2117",
    "/4z541/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0500 : QuadLayer := (.node layer6_3_part_0498 layer6_3_part_0499)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0501 : QuadLayer := (.leaf (sunMask% [
    "2z924/4z54/1z488/cz431/2z9463/8z19/4z305/4z876/8z645/8z271/8z2338/8z432/1000008z48/8z",
    "378/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0502 : QuadLayer := (.leaf (sunMask% [
    "4z325/4z1890/2z130/8z86/1z541/2z219/8z3870/1z5370/8z135/2z299/8z998/4z522/1z326/8z325",
    "/4z1413/8z1737/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0503 : QuadLayer := (.node layer6_3_part_0501 layer6_3_part_0502)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0504 : QuadLayer := (.node layer6_3_part_0500 layer6_3_part_0503)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0505 : QuadLayer := (.node layer6_3_part_0497 layer6_3_part_0504)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0506 : QuadLayer := (.node layer6_3_part_0490 layer6_3_part_0505)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0507 : QuadLayer := (.node layer6_3_part_0475 layer6_3_part_0506)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0508 : QuadLayer := (.node layer6_3_part_0444 layer6_3_part_0507)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0509 : QuadLayer := (.node layer6_3_part_0381 layer6_3_part_0508)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0510 : QuadLayer := (.node layer6_3_part_0254 layer6_3_part_0509)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0511 : QuadLayer := (.leaf (sunMask% ["2z2264/1z991/2z4767/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0512 : QuadLayer := (.leaf (sunMask% ["2z3150/2z6352/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0513 : QuadLayer := (.node layer6_3_part_0511 layer6_3_part_0512)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0514 : QuadLayer := (.leaf (sunMask% [
    "1z323/4z6014/4z1419/2z811/7z42/1z445/2z1182/2z1637/2z441/8z25/24z842/8z274/8z1141/1z1",
    "985/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0515 : QuadLayer := (.leaf (sunMask%
      ["8z44/8z1225/1z648/4z98/8z2937/1z1303/4z2150/1z5216/4z988/1z2284/8z1411/81z13/4z561/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0516 : QuadLayer := (.node layer6_3_part_0514 layer6_3_part_0515)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0517 : QuadLayer := (.node layer6_3_part_0513 layer6_3_part_0516)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0518 : QuadLayer := (.leaf (sunMask% ["8z4380/8z7632/1z5759/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0519 : QuadLayer := (.leaf (sunMask%
      ["4z818/4z7878/8z5269/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0520 : QuadLayer := (.node layer6_3_part_0518 layer6_3_part_0519)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0521 : QuadLayer := (.leaf (sunMask% [
    "2z792/1z2692/4z38/8z2747/240002z13/4z10/8z10/20001z13/4z92/2z110/4z510/200002z22/1000",
    "08z12/2z5892/4z411/1z27/8z199/4z543/8z519/8z541/80004z12/1z1831/4008z3419/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0522 : QuadLayer := (.leaf (sunMask% [
    "4z50/8z1302/8z665/8z724/400004z44/4z2266/8z511/2009z27/9z18/28z59/4z649/10108z25/108z",
    "16/8z770/8z842/4z4733/8z1106/4z652/8004z27/4z1819/8z26/1z3392/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0523 : QuadLayer := (.node layer6_3_part_0521 layer6_3_part_0522)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0524 : QuadLayer := (.node layer6_3_part_0520 layer6_3_part_0523)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0525 : QuadLayer := (.node layer6_3_part_0517 layer6_3_part_0524)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0526 : QuadLayer := (.leaf (sunMask%
      ["8z1905/2z6345/1z72/4z252/1z70/8z254/1z68/2z648/2z152/cz67/2z4702/4z4266/4z254/2z911/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0527 : QuadLayer := (.leaf (sunMask% [
    "8z43/8z621/4z1739/400040000000001z1266/2z3968/208z1368/4z244/8z319/4z698/4z106/808z84",
    "/2z3445/4z651/1z1794/4z4224/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0528 : QuadLayer := (.node layer6_3_part_0526 layer6_3_part_0527)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0529 : QuadLayer := (.leaf (sunMask%
      ["8z217/4z106/148z648/8z586/8z609/4z108/81z3586/1004z41/2z9938/2z4742/200000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0530 : QuadLayer := (.leaf (sunMask%
    ["1z5832/1z3268/8z863/4z329/4z1818/8z567/408z1382/2z1079/4z5129/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0531 : QuadLayer := (.node layer6_3_part_0529 layer6_3_part_0530)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0532 : QuadLayer := (.node layer6_3_part_0528 layer6_3_part_0531)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0533 : QuadLayer := (.leaf (sunMask%
      ["2z46/2z714/1z44/4z869/1z62/28z44/8z1911/2z52/1z260/2z1689/2z10590/2z1529/2z2562/8z29/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0534 : QuadLayer := (.leaf (sunMask%
      ["8008z107/34z104/20008z45/2z5063/1z105/2z1525/2z321/2z1037/4z4514/4z4611/4z881/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0535 : QuadLayer := (.node layer6_3_part_0533 layer6_3_part_0534)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0536 : QuadLayer := (.leaf (sunMask% [
    "28z192/2z95/2z12/40000000001z634/1z288/8z649/202z68/8z1471/2z774/2z3356/1z50/2z1480/2",
    "z5113/8z107/1z1272/4z4973/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0537 : QuadLayer := (.leaf (sunMask%
      ["1z531/8z444/2z659/2z1939/8z389/8z368/104z9522/1z2055/2z3940/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0538 : QuadLayer := (.node layer6_3_part_0536 layer6_3_part_0537)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0539 : QuadLayer := (.node layer6_3_part_0535 layer6_3_part_0538)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0540 : QuadLayer := (.node layer6_3_part_0532 layer6_3_part_0539)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0541 : QuadLayer := (.node layer6_3_part_0525 layer6_3_part_0540)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0542 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0543 : QuadLayer := (.leaf (sunMask% ["1z13937/8z3599/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0544 : QuadLayer := (.node layer6_3_part_0542 layer6_3_part_0543)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0545 : QuadLayer := (.leaf (sunMask%
      ["4z55/8z526/1z4120/8z840/4z5928/2z4173/4z3626/2z287/2z14/4z82/200000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0546 : QuadLayer := (.leaf (sunMask%
      ["4z439/2z17610/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0547 : QuadLayer := (.node layer6_3_part_0545 layer6_3_part_0546)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0548 : QuadLayer := (.node layer6_3_part_0544 layer6_3_part_0547)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0549 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0550 : QuadLayer := (.leaf (sunMask%
      ["4z4857/2z33/1z961/4z416/4z1955/2z2486/1z3274/4z964/1z21/4z63/4z881/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0551 : QuadLayer := (.node layer6_3_part_0549 layer6_3_part_0550)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0552 : QuadLayer := (.leaf (sunMask% ["2z8506/2z3821/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0553 : QuadLayer := (.leaf (sunMask% ["8z4137/4z12383/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0554 : QuadLayer := (.node layer6_3_part_0552 layer6_3_part_0553)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0555 : QuadLayer := (.node layer6_3_part_0551 layer6_3_part_0554)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0556 : QuadLayer := (.node layer6_3_part_0548 layer6_3_part_0555)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0557 : QuadLayer := (.leaf (sunMask%
      ["1z723/1z434/1z37/2z70/1z7637/4z2021/2z1744/2z11/1z6781/20020000000004z451/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0558 : QuadLayer := (.leaf (sunMask% ["8z12076/400000002z8080/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0559 : QuadLayer := (.node layer6_3_part_0557 layer6_3_part_0558)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0560 : QuadLayer := (.leaf (sunMask% [
    "8z170/808z23/2z98/4z202/4z458/2z1066/4z2016/2z327/2z12/8000001z9861/2z2092/2z1078/8z2",
    "742/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0561 : QuadLayer := (.leaf (sunMask% ["8z421/8z322/1z15776/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0562 : QuadLayer := (.node layer6_3_part_0560 layer6_3_part_0561)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0563 : QuadLayer := (.node layer6_3_part_0559 layer6_3_part_0562)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0564 : QuadLayer := (.leaf (sunMask%
      ["2z3250/8z1251/80000008z1868/8z2481/2z325/1z43/1z174/1z8089/10008z14/2z2089/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0565 : QuadLayer := (.leaf (sunMask% [
    "8z3764/102000001z257/4z1377/2z3574/4z117/2z320/1z2438/2z28/10000004z2365/8z2301/8z238",
    "4/8z1214/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0566 : QuadLayer := (.node layer6_3_part_0564 layer6_3_part_0565)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0567 : QuadLayer := (.leaf (sunMask% ["8z4476/40000008z15681/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0568 : QuadLayer := (.leaf (sunMask%
      ["4z1950/8z7831/4z8267/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0569 : QuadLayer := (.node layer6_3_part_0567 layer6_3_part_0568)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0570 : QuadLayer := (.node layer6_3_part_0566 layer6_3_part_0569)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0571 : QuadLayer := (.node layer6_3_part_0563 layer6_3_part_0570)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0572 : QuadLayer := (.node layer6_3_part_0556 layer6_3_part_0571)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0573 : QuadLayer := (.node layer6_3_part_0541 layer6_3_part_0572)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0575 : QuadLayer := (.node layer6_3_part_0573 layer6_3_part_0574)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0577 : QuadLayer := (.node layer6_3_part_0575 layer6_3_part_0576)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0579 : QuadLayer := (.node layer6_3_part_0577 layer6_3_part_0578)
/-- Generated certificate helper. -/
noncomputable def layer6_3_part_0580 : QuadLayer := (.node layer6_3_part_0510 layer6_3_part_0579)

/-- Generated certificate root. -/
noncomputable def L3 : QuadLayer := layer6_3_part_0580

end Sun273568.Quad.Prune6
