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

/-- Four-prime pruning layer `L2` for the quad layers8layer2 case. -/
noncomputable def layer8_2_part_0000 : QuadLayer := (.leaf (sunMask%
    ["1z17969/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0001 : QuadLayer := (.leaf (sunMask% [
    "4z869/4z1753/1z626/8z10/2z869/2z534/2z153/1z36/408z939/20002z32/8z217/8z1301/8z617/20",
    "0004z31/8z507/2z268/4z164/4z35/1z158/8z885/8z6594/4z2726/2z3846/2z203/2z434/2z2632/1z",
    "1580/2z820/242z27/84z31/8400000002z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0002 : QuadLayer := (.node layer8_2_part_0000 layer8_2_part_0001)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0003 : QuadLayer := (.leaf (sunMask%
      ["8z4720/1z493/1z5864/1z5695/2z7752/8008z3388/2z892/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0004 : QuadLayer := (.leaf (sunMask%
      ["2z11144/2z337/4z554/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0005 : QuadLayer := (.node layer8_2_part_0003 layer8_2_part_0004)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0006 : QuadLayer := (.node layer8_2_part_0002 layer8_2_part_0005)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0007 : QuadLayer := (.leaf (sunMask%
      ["2z10206/4z5062/2z1183/4z1989/8z1549/1z15/4z276/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0008 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0009 : QuadLayer := (.node layer8_2_part_0007 layer8_2_part_0008)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0010 : QuadLayer := (.leaf (sunMask%
      ["4z2281/4z4232/1z291/2z5464/4z4217/2z1867/4z59/1z513/2z883/8z20/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0011 : QuadLayer := (.leaf (sunMask%
      ["8z4435/8z4161/8z2891/4z12/2z5219/2z11550/4z1478/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0012 : QuadLayer := (.node layer8_2_part_0010 layer8_2_part_0011)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0013 : QuadLayer := (.node layer8_2_part_0009 layer8_2_part_0012)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0014 : QuadLayer := (.node layer8_2_part_0006 layer8_2_part_0013)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0015 : QuadLayer := (.leaf (sunMask%
    ["8z50/2z3893/2z1398/8z3483/8z5686/4z8893/2z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0016 : QuadLayer := (.leaf (sunMask%
      ["4z4061/4z2527/4z9617/4z2097/4z3256/8z3600/1z1539/1z495/2z61/2z879/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0017 : QuadLayer := (.node layer8_2_part_0015 layer8_2_part_0016)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0018 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0019 : QuadLayer := (.leaf (sunMask%
    ["2z12829/8z3202/1z1442/8z2313/8004z407/1z1844/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0020 : QuadLayer := (.node layer8_2_part_0018 layer8_2_part_0019)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0021 : QuadLayer := (.node layer8_2_part_0017 layer8_2_part_0020)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0022 : QuadLayer := (.leaf (sunMask% ["4z8613/2z229/2z410/2z580/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0023 : QuadLayer := (.leaf (sunMask%
      ["8z8129/4z734/2z2226/8z8555/4z5400/88z3211/2z229/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0024 : QuadLayer := (.node layer8_2_part_0022 layer8_2_part_0023)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0025 : QuadLayer := (.leaf (sunMask% [
    "4z821/1z4952/2z1639/1z42/84z131/8z911/4002z38/2z242/8z40/2z41/1z199/1z195/4z1017/8z17",
    "4/10001z38/8z1017/2z325/48z766/2z537/8z433/1z5872/2z2131/4z2773/4z434/4z17/1z2035/2z1",
    "58/42z25/8084z12/42z26/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0026 : QuadLayer := (.leaf (sunMask% ["4z20125/2z991/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0027 : QuadLayer := (.node layer8_2_part_0025 layer8_2_part_0026)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0028 : QuadLayer := (.node layer8_2_part_0024 layer8_2_part_0027)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0029 : QuadLayer := (.node layer8_2_part_0021 layer8_2_part_0028)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0030 : QuadLayer := (.node layer8_2_part_0014 layer8_2_part_0029)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0031 : QuadLayer := (.leaf (sunMask%
    ["8z4057/1z878/8z1319/4z7238/1z1082/8z10720/2z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0032 : QuadLayer := (.leaf (sunMask%
    ["8z2888/8z13476/1z830/4z10991/2z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0033 : QuadLayer := (.node layer8_2_part_0031 layer8_2_part_0032)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0034 : QuadLayer := (.leaf (sunMask%
      ["2z1255/1z1813/1z5180/4z6085/4z1478/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0035 : QuadLayer := (.leaf (sunMask%
      ["1z2121/8z1313/1z3096/2z3050/1z5012/8z6272/4z1478/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0036 : QuadLayer := (.node layer8_2_part_0034 layer8_2_part_0035)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0037 : QuadLayer := (.node layer8_2_part_0033 layer8_2_part_0036)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0038 : QuadLayer := (.leaf (sunMask%
      ["1z975/8z107/2040000000001z17108/4z6089/4z2674/2z247/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0039 : QuadLayer := (.leaf (sunMask%
      ["8z542/4z1966/2z21/1z8436/8z2467/2z8273/4z3044/4z1485/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0040 : QuadLayer := (.node layer8_2_part_0038 layer8_2_part_0039)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0041 : QuadLayer := (.leaf (sunMask%
      ["8z7663/8z21/4z2033/2z769/2z2240/2z7628/4z4240/2z934/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0042 : QuadLayer := (.leaf (sunMask%
      ["4z6633/41z11/1z90/2z5497/2z8103/1z2009/4z203/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0043 : QuadLayer := (.node layer8_2_part_0041 layer8_2_part_0042)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0044 : QuadLayer := (.node layer8_2_part_0040 layer8_2_part_0043)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0045 : QuadLayer := (.node layer8_2_part_0037 layer8_2_part_0044)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0046 : QuadLayer := (.leaf (sunMask%
    ["2z109/2z4474/1z35/8z1601/4z1333/8z7131/8z13431/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0047 : QuadLayer := (.leaf (sunMask%
      ["4z6836/200002z18/4z15/1z1132/1z8708/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0048 : QuadLayer := (.node layer8_2_part_0046 layer8_2_part_0047)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0049 : QuadLayer := (.leaf (sunMask%
      ["4000002z1152/2z1431/4z12004/2z3003/2z323/201z2248/4z6991/2002z865/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0050 : QuadLayer := (.leaf (sunMask%
      ["1z4301/8z325/1z279/1z638/8z277/2z277/808z696/4z690/2z5725/4z2998/1z7547/2z1160/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0051 : QuadLayer := (.node layer8_2_part_0049 layer8_2_part_0050)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0052 : QuadLayer := (.node layer8_2_part_0048 layer8_2_part_0051)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0053 : QuadLayer := (.leaf (sunMask%
    ["8z4690/2z22/8z5269/2z2075/2z5472/1z5449/8z2407/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0054 : QuadLayer := (.leaf (sunMask%
    ["1z760/10008z977/1z873/4z23/1z3527/1z2096/401z4372/8z13873/4z1533/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0055 : QuadLayer := (.node layer8_2_part_0053 layer8_2_part_0054)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0056 : QuadLayer := (.leaf (sunMask%
    ["4z4806/8z16649/20004000004z15/1z7014/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0057 : QuadLayer := (.leaf (sunMask%
["4z57/1z801/80000000004z2342/1z649/4z7200/2z653/8z12046/2z703/8z820/2z760/2z2413/2z32/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0058 : QuadLayer := (.node layer8_2_part_0056 layer8_2_part_0057)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0059 : QuadLayer := (.node layer8_2_part_0055 layer8_2_part_0058)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0060 : QuadLayer := (.node layer8_2_part_0052 layer8_2_part_0059)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0061 : QuadLayer := (.node layer8_2_part_0045 layer8_2_part_0060)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0062 : QuadLayer := (.node layer8_2_part_0030 layer8_2_part_0061)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0063 : QuadLayer := (.leaf (sunMask%
      ["8z6037/8z637/4z7352/1z1197/4z176/1z434/10004z6994/8z1157/8z579/2z2014/1z1248/1z1715/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0064 : QuadLayer := (.leaf (sunMask%
    ["8z2537/1z8300/4002z17/2000008z5823/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0065 : QuadLayer := (.node layer8_2_part_0063 layer8_2_part_0064)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0066 : QuadLayer := (.leaf (sunMask%
      ["2z2819/400008z867/208z2232/4z3638/2z437/44z1952/8z12922/4z550/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0067 : QuadLayer := (.leaf (sunMask%
      ["4z2744/2z6024/2z21/2z3934/8z3866/4z9915/2z1641/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0068 : QuadLayer := (.node layer8_2_part_0066 layer8_2_part_0067)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0069 : QuadLayer := (.node layer8_2_part_0065 layer8_2_part_0068)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0070 : QuadLayer := (.leaf (sunMask%
      ["4z648/1z1548/4z219/2z458/4z166/1z811/cz166/8z352/8z10245/4z2668/1z5217/4z2568/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0071 : QuadLayer := (.leaf (sunMask%
    ["8z1337/2z12597/8z1981/cz1901/1z2314/408z325/4z6845/200002z2060/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0072 : QuadLayer := (.node layer8_2_part_0070 layer8_2_part_0071)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0073 : QuadLayer := (.leaf (sunMask%
    ["4z10633/2z15/402z15/4z2535/4z10455/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0074 : QuadLayer := (.leaf (sunMask%
      ["8z3006/8z5540/1z2720/4z13/2z3295/2z93/4z13361/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0075 : QuadLayer := (.node layer8_2_part_0073 layer8_2_part_0074)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0076 : QuadLayer := (.node layer8_2_part_0072 layer8_2_part_0075)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0077 : QuadLayer := (.node layer8_2_part_0069 layer8_2_part_0076)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0078 : QuadLayer := (.leaf (sunMask%
      ["2z4241/4z2074/2z591/2z325/1z579/2z2338/8z938/2z7500/4z1462/2z1631/8z3145/1z4214/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0079 : QuadLayer := (.leaf (sunMask%
    ["2z12294/44000002z1423/1z8708/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0080 : QuadLayer := (.node layer8_2_part_0078 layer8_2_part_0079)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0081 : QuadLayer := (.leaf (sunMask%
      ["2z19152/4z1381/200800000001z9062/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0082 : QuadLayer := (.leaf (sunMask%
      ["4z325/2z1735/1z1486/8z1070/8z542/1z798/8z4372/1z2319/1z1854/2z1588/1z3217/4z5490/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0083 : QuadLayer := (.node layer8_2_part_0081 layer8_2_part_0082)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0084 : QuadLayer := (.node layer8_2_part_0080 layer8_2_part_0083)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0085 : QuadLayer := (.leaf (sunMask%
      ["8z1303/2z1499/4z6335/1z5698/1z407/2z3112/4z3878/2z1626/2z474/2z2356/4z543/4z1748/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0086 : QuadLayer := (.leaf (sunMask%
    ["1z75/81000000002z13807/1z257/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0087 : QuadLayer := (.node layer8_2_part_0085 layer8_2_part_0086)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0088 : QuadLayer := (.leaf (sunMask%
      ["102000001z121/4z26299/1z2197/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0089 : QuadLayer := (.leaf (sunMask%
      ["4z853/2z6016/8z5661/1z1321/2z870/8z5126/1z3588/2z587/1z1413/8z760/4z541/8z1750/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0090 : QuadLayer := (.node layer8_2_part_0088 layer8_2_part_0089)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0091 : QuadLayer := (.node layer8_2_part_0087 layer8_2_part_0090)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0092 : QuadLayer := (.node layer8_2_part_0084 layer8_2_part_0091)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0093 : QuadLayer := (.node layer8_2_part_0077 layer8_2_part_0092)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0094 : QuadLayer := (.leaf (sunMask% [
    "4z234/4z1521/1z424/8z790/4z529/2z1093/8z878/2z501/2z978/8z1662/1z2525/1z2130/8z65/8z2",
    "526/2z4788/2z3373/1z2262/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0095 : QuadLayer := (.leaf (sunMask% [
    "4z515/2z3802/1z5672/4z1304/4z331/2z894/1z448/1z3011/8z320/1z1297/1z7129/8z167/1z29/1z",
    "1057/4z305/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0096 : QuadLayer := (.node layer8_2_part_0094 layer8_2_part_0095)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0097 : QuadLayer := (.leaf (sunMask%
    ["2z2384/2z3075/4z4018/4z4778/8z15727/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0098 : QuadLayer := (.leaf (sunMask%
      ["1z1590/4z10543/1z589/2z11/1z23/2z3783/2z1396/1z42/8z1670/2z978/4z2359/4z1384/1z3506/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0099 : QuadLayer := (.node layer8_2_part_0097 layer8_2_part_0098)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0100 : QuadLayer := (.node layer8_2_part_0096 layer8_2_part_0099)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0101 : QuadLayer := (.leaf (sunMask%
    ["8z4196/1z11174/1z419/8z4926/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0102 : QuadLayer := (.leaf (sunMask%
      ["1z4115/8z10696/2z4475/8z1649/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0103 : QuadLayer := (.node layer8_2_part_0101 layer8_2_part_0102)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0104 : QuadLayer := (.leaf (sunMask%
      ["1z8043/1z1037/8z10422/1z5002/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0105 : QuadLayer := (.leaf (sunMask%
      ["2z10192/2z4607/4z1161/8z13439/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0106 : QuadLayer := (.node layer8_2_part_0104 layer8_2_part_0105)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0107 : QuadLayer := (.node layer8_2_part_0103 layer8_2_part_0106)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0108 : QuadLayer := (.node layer8_2_part_0100 layer8_2_part_0107)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0109 : QuadLayer := (.leaf (sunMask% [
    "200000008z299/4z721/4z338/1z10514/2z3948/2z109/2801z42/2z633/4z297/2z638/4z1070/4z199",
    "6/1z40/4z4021/4z1147/8z1507/1z294/1z1024/1z330/8z285/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0110 : QuadLayer := (.leaf (sunMask% [
    "4z1848/8z5725/1z1590/1z394/2000000004z227/8z68/4z214/2z32/1z116/2z207/4z291/14z14/38z",
    "16/6044400002z3251/2z5702/8z198/4z292/2z331/8000000001z316/4z183/8z1122/8z5415/8z360/",
    "8z310/4z1338/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0111 : QuadLayer := (.node layer8_2_part_0109 layer8_2_part_0110)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0112 : QuadLayer := (.leaf (sunMask% [
    "8z274/8z516/4z43/2z576/1z289/4z7322/2z192/8z676/4z978/50002z23/4z625/2z734/1z543/2z28",
    "38/4z44/4z2945/4z1373/8z5850/2z1991/10008z1783/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0113 : QuadLayer := (.leaf (sunMask% [
    "1z156/2z4030/2z220/1z2387/2z1195/11z651/4z1312/1z100/8z216/2z382/3400000az40/a0002100",
    "00000804z3097/4z4014/4z947/8z630/2z774/4z591/2z51/1z3836/8z369/4z1221/100000002z1405/",
    "2z1761/4z120/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0114 : QuadLayer := (.node layer8_2_part_0112 layer8_2_part_0113)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0115 : QuadLayer := (.node layer8_2_part_0111 layer8_2_part_0114)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0116 : QuadLayer := (.leaf (sunMask%
    ["8z6949/4z3139/2z2396/2z2840/1z182/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0117 : QuadLayer := (.leaf (sunMask%
      ["1z6960/2z674/801z15/8z576/8z71/4z139/4z3600/1z2365/4z1348/8z295/1z1366/8z6876/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0118 : QuadLayer := (.node layer8_2_part_0116 layer8_2_part_0117)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0119 : QuadLayer := (.leaf (sunMask% [
    "8z568/2z1413/4z3682/2z747/8z6691/8z2986/4z1420/1z1835/2z1116/8z1485/4z216/1z464/1z62/",
    "4z1683/8z220/2z3784/2z1380/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0120 : QuadLayer := (.leaf (sunMask% [
    "2z567/4z2684/4z2232/1z16/4z2391/1z1594/2z905/1z1815/8z2043/2z869/2z903/1z6100/1z1685/",
    "2z1313/2z3153/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0121 : QuadLayer := (.node layer8_2_part_0119 layer8_2_part_0120)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0122 : QuadLayer := (.node layer8_2_part_0118 layer8_2_part_0121)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0123 : QuadLayer := (.node layer8_2_part_0115 layer8_2_part_0122)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0124 : QuadLayer := (.node layer8_2_part_0108 layer8_2_part_0123)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0125 : QuadLayer := (.node layer8_2_part_0093 layer8_2_part_0124)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0126 : QuadLayer := (.node layer8_2_part_0062 layer8_2_part_0125)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0127 : QuadLayer := (.leaf (sunMask%
      ["2z6028/4z4870/1z1403/2z5437/8000001z40/1z4075/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0128 : QuadLayer := (.leaf (sunMask%
      ["4z5844/1z5640/8z10059/1z6467/4z134/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0129 : QuadLayer := (.node layer8_2_part_0127 layer8_2_part_0128)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0130 : QuadLayer := (.leaf (sunMask%
      ["2z2929/4z32/4z760/2z4292/1z5282/2z2785/8z1231/4z2636/2z2490/4z3039/2z33/2z1449/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0131 : QuadLayer := (.leaf (sunMask% ["1z9329/1z3118/4z12701/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0132 : QuadLayer := (.node layer8_2_part_0130 layer8_2_part_0131)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0133 : QuadLayer := (.node layer8_2_part_0129 layer8_2_part_0132)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0134 : QuadLayer := (.leaf (sunMask%
      ["2z29/2z603/4z1208/1z3713/4z217/2z4566/4z434/4z609/2z950/8z1955/2z5891/1z2492/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0135 : QuadLayer := (.leaf (sunMask% ["2z4509/4z3812/1z7263/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0136 : QuadLayer := (.node layer8_2_part_0134 layer8_2_part_0135)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0137 : QuadLayer := (.leaf (sunMask%
      ["4z18/4z29/4z3960/2z2019/1z276/1z895/4z7256/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0138 : QuadLayer := (.leaf (sunMask%
      ["8z876/2z884/2z5337/1z9705/1z5443/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0139 : QuadLayer := (.node layer8_2_part_0137 layer8_2_part_0138)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0140 : QuadLayer := (.node layer8_2_part_0136 layer8_2_part_0139)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0141 : QuadLayer := (.node layer8_2_part_0133 layer8_2_part_0140)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0142 : QuadLayer := (.leaf (sunMask%
      ["2z1087/8z16736/2z87/2z326/48z17/8z8985/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0143 : QuadLayer := (.leaf (sunMask%
      ["21z3147/4z7351/1z433/2z3792/8z529/8z10/2z645/8z5188/8z61/4z913/8z3783/4z1176/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0144 : QuadLayer := (.node layer8_2_part_0142 layer8_2_part_0143)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0145 : QuadLayer := (.leaf (sunMask%
    ["4z1273/2z1096/1z60/4z5275/1z8230/8z3387/8z930/2z3634/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0146 : QuadLayer := (.leaf (sunMask%
    ["4z8858/2z344/1z1828/8z2024/2z178/2z1292/8z634/21z2683/2z325/1z102/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0147 : QuadLayer := (.node layer8_2_part_0145 layer8_2_part_0146)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0148 : QuadLayer := (.node layer8_2_part_0144 layer8_2_part_0147)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0149 : QuadLayer := (.leaf (sunMask%
    ["1z14218/4z2779/2z5074/1z4344/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0150 : QuadLayer := (.leaf (sunMask%
      ["2z1340/2z10926/1z881/208z184/1z400/2z1464/8z2478/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0151 : QuadLayer := (.node layer8_2_part_0149 layer8_2_part_0150)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0152 : QuadLayer := (.leaf (sunMask%
      ["8z18797/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0153 : QuadLayer := (.leaf (sunMask%
    ["8z19570/2z825/8z536/20000000008z3192/4z4853/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0154 : QuadLayer := (.node layer8_2_part_0152 layer8_2_part_0153)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0155 : QuadLayer := (.node layer8_2_part_0151 layer8_2_part_0154)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0156 : QuadLayer := (.node layer8_2_part_0148 layer8_2_part_0155)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0157 : QuadLayer := (.node layer8_2_part_0141 layer8_2_part_0156)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0158 : QuadLayer := (.leaf (sunMask%
    ["2z996/8z20050/4z53/8z565/4z3592/1z548/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0159 : QuadLayer := (.leaf (sunMask%
    ["8z2658/2z31/2z8127/2z9169/2z959/2z1651/2z14/8z5884/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0160 : QuadLayer := (.node layer8_2_part_0158 layer8_2_part_0159)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0161 : QuadLayer := (.leaf (sunMask% [
    "2z652/8z204/8z11/21z64/1z1447/8z288/1z315/2z10/1z262/8z25/1z241/1z166/8z3471/4z213/4z",
    "1414/4z408/4z543/1z1521/2z3699/1z105/2z253/4z63/40000000002z367/8z1429/4z3625/1z2023/",
    "1z6926/4z138/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0162 : QuadLayer := (.leaf (sunMask%
      ["2z8004/1z97/1z2053/8z4620/4z103/1z362/4z2046/84z40/2z5422/4z6340/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0163 : QuadLayer := (.node layer8_2_part_0161 layer8_2_part_0162)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0164 : QuadLayer := (.node layer8_2_part_0160 layer8_2_part_0163)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0165 : QuadLayer := (.leaf (sunMask%
    ["1z3107/2z108/4z6607/8z1266/2z13480/1z1816/2z2527/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0166 : QuadLayer := (.leaf (sunMask%
      ["2z3026/2z18177/2z3286/1z1816/2z2527/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0167 : QuadLayer := (.node layer8_2_part_0165 layer8_2_part_0166)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0168 : QuadLayer := (.leaf (sunMask%
      ["3z48/2z887/1z5318/8z3162/8z10786/1z2365/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0169 : QuadLayer := (.leaf (sunMask% [
    "8z430/1z31/2z124/1z85/1z326/8z768/8z7664/4z104/4z1001/8z4356/8z4835/8z1671/4z859/8z19",
    "00/1z133/2z2513/2z48/2z1242/1z1139/1z85/4000000000"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0170 : QuadLayer := (.node layer8_2_part_0168 layer8_2_part_0169)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0171 : QuadLayer := (.node layer8_2_part_0167 layer8_2_part_0170)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0172 : QuadLayer := (.node layer8_2_part_0164 layer8_2_part_0171)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0173 : QuadLayer := (.leaf (sunMask%
    ["2z8871/4z356/1z947/4z91/1z16975/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0174 : QuadLayer := (.leaf (sunMask%
      ["1z434/1z383/2z1772/8z542/1z7289/8z3555/1z8076/4z85/4z4883/1004z82/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0175 : QuadLayer := (.node layer8_2_part_0173 layer8_2_part_0174)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0176 : QuadLayer := (.leaf (sunMask% ["8z7390/2z20138/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0177 : QuadLayer := (.leaf (sunMask%
      ["4z37/4z8528/1z469/4z10129/2z813/1z6592/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0178 : QuadLayer := (.node layer8_2_part_0176 layer8_2_part_0177)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0179 : QuadLayer := (.node layer8_2_part_0175 layer8_2_part_0178)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0180 : QuadLayer := (.leaf (sunMask%
      ["4z1199/8z2941/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0181 : QuadLayer := (.leaf (sunMask%
      ["8z1587/1z12924/2z1836/2z2061/1z760/40008z12/2000002z906/8z2389/1z3108/1z18/2z1107/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0182 : QuadLayer := (.node layer8_2_part_0180 layer8_2_part_0181)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0183 : QuadLayer := (.leaf (sunMask%
      ["8z3157/8z1079/2z718/8z2127/88000040800004z24/1z1177/4z5891/8z4297/1z11213/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0184 : QuadLayer := (.leaf (sunMask% ["1z6592/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0185 : QuadLayer := (.node layer8_2_part_0183 layer8_2_part_0184)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0186 : QuadLayer := (.node layer8_2_part_0182 layer8_2_part_0185)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0187 : QuadLayer := (.node layer8_2_part_0179 layer8_2_part_0186)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0188 : QuadLayer := (.node layer8_2_part_0172 layer8_2_part_0187)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0189 : QuadLayer := (.node layer8_2_part_0157 layer8_2_part_0188)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0190 : QuadLayer := (.leaf (sunMask%
      ["2z969/8z3489/1z2558/1z2881/8z1332/2z217/8z869/8z3885/14z2093/4z3593/2z436/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0191 : QuadLayer := (.leaf (sunMask%
    ["2z991/8z216/2z8590/1z52/1z1631/102z2381/4z2938/4z21/4z6788/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0192 : QuadLayer := (.node layer8_2_part_0190 layer8_2_part_0191)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0193 : QuadLayer := (.leaf (sunMask%
      ["8z13/4z1974/8z4553/1z326/8z21/2z5869/8z4873/5z4240/2z584/2z67/8z4560/8z1711/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0194 : QuadLayer := (.leaf (sunMask% [
    "2z40/1z70/4z88/4z15/40009z12/10000004z57/1z573/2z1017/4z3740/2z4263/4z1086/8z10/2z753",
    "/2z1848/4z108/84z294/408000000008z781/4z87/8z452/4z83/8z2136/2z4956/1z196/1z76/2z47/8",
    "z520/8z108/2z1249/2z1649/4z3321/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0195 : QuadLayer := (.node layer8_2_part_0193 layer8_2_part_0194)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0196 : QuadLayer := (.node layer8_2_part_0192 layer8_2_part_0195)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0197 : QuadLayer := (.leaf (sunMask%
      ["8z2331/2z8482/8z5271/2z9846/8z2047/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0198 : QuadLayer := (.leaf (sunMask%
      ["4z1770/41z434/1z5862/4z9112/1z784/8z971/1z8664/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0199 : QuadLayer := (.node layer8_2_part_0197 layer8_2_part_0198)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0200 : QuadLayer := (.leaf (sunMask%
      ["1z965/4z5200/4z130/4z2343/4z14537/1z1317/1z638/1z695/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0201 : QuadLayer := (.leaf (sunMask%
      ["8z3589/4z24848/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0202 : QuadLayer := (.node layer8_2_part_0200 layer8_2_part_0201)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0203 : QuadLayer := (.node layer8_2_part_0199 layer8_2_part_0202)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0204 : QuadLayer := (.node layer8_2_part_0196 layer8_2_part_0203)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0205 : QuadLayer := (.leaf (sunMask%
      ["2000002z1958/1z6956/4z1450/4z5004/2z3652/1z129/2z4602/1z5092/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0206 : QuadLayer := (.leaf (sunMask% [
    "80008z42/1z37/8z3323/2z1667/8z257/8z209/1z3420/4z1856/1z543/1z981/1z3995/8z12/4z1520/",
    "1z1898/2z447/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0207 : QuadLayer := (.node layer8_2_part_0205 layer8_2_part_0206)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0208 : QuadLayer := (.leaf (sunMask%
      ["8z3018/1z66/8z464/1z1039/1z234/4z2266/4z2753/1z5452/4z4571/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0209 : QuadLayer := (.leaf (sunMask%
      ["8z14121/1z3078/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0210 : QuadLayer := (.node layer8_2_part_0208 layer8_2_part_0209)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0211 : QuadLayer := (.node layer8_2_part_0207 layer8_2_part_0210)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0212 : QuadLayer := (.leaf (sunMask% [
    "4z4799/2z12/8z5195/4z796/8z283/2z1105/4z409/1z1349/4z254/1z1049/4z651/1z764/2z329/8z1",
    "099/1z1288/4z249/4z2138/4z1269/1z3411/1z80/1z21/301z26/4z188/2z216/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0213 : QuadLayer := (.leaf (sunMask%
      ["8z9374/4z3801/4z48/8z1235/4z2153/8z4551/2z7741/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0214 : QuadLayer := (.node layer8_2_part_0212 layer8_2_part_0213)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0215 : QuadLayer := (.leaf (sunMask%
      ["8z697/1z5952/4z3677/2z4878/1z5883/2z557/4z254/1z254/1z2751/1z1020/1z252/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0216 : QuadLayer := (.leaf (sunMask% ["4z12419/8z15683/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0217 : QuadLayer := (.node layer8_2_part_0215 layer8_2_part_0216)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0218 : QuadLayer := (.node layer8_2_part_0214 layer8_2_part_0217)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0219 : QuadLayer := (.node layer8_2_part_0211 layer8_2_part_0218)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0220 : QuadLayer := (.node layer8_2_part_0204 layer8_2_part_0219)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0221 : QuadLayer := (.leaf (sunMask%
      ["1z10551/4z720/2z1896/1z1618/1z2452/2z710/4z5330/2z651/44z211/1z155/2z4831/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0222 : QuadLayer := (.leaf (sunMask%
    ["1z5578/4z1413/2z614/4z94/6z3420/808z8263/8z2241/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0223 : QuadLayer := (.node layer8_2_part_0221 layer8_2_part_0222)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0224 : QuadLayer := (.leaf (sunMask%
      ["4z664/8z17806/4z88/2z4574/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0225 : QuadLayer := (.leaf (sunMask%
      ["4z3353/2z978/4z3258/1z4757/2z29/1z15723/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0226 : QuadLayer := (.node layer8_2_part_0224 layer8_2_part_0225)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0227 : QuadLayer := (.node layer8_2_part_0223 layer8_2_part_0226)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0228 : QuadLayer := (.leaf (sunMask%
      ["4z3620/8z2940/1z4702/2z5774/408z55/4z154/2z1169/1z958/4z1639/2z261/2z2674/4z3837/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0229 : QuadLayer := (.leaf (sunMask%
    ["4z13826/10000000001z380/4z1256/8z4576/2z1495/4z2404/2z270/2z3544/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0230 : QuadLayer := (.node layer8_2_part_0228 layer8_2_part_0229)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0231 : QuadLayer := (.leaf (sunMask% [
    "1z2866/2z1517/8z1613/8z971/2z6101/1z1561/1z2746/1z371/8z101/8z306/2z82/2z2166/4z325/2",
    "z1248/2z387/1z1614/2z978/1z115/40008z742/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0232 : QuadLayer := (.leaf (sunMask%
      ["4z817/8z253/2z378/4z36/8z4836/1z459/4z3707/1z564/8z3036/1z3078/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0233 : QuadLayer := (.node layer8_2_part_0231 layer8_2_part_0232)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0234 : QuadLayer := (.node layer8_2_part_0230 layer8_2_part_0233)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0235 : QuadLayer := (.node layer8_2_part_0227 layer8_2_part_0234)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0236 : QuadLayer := (.leaf (sunMask% ["1z8382/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0237 : QuadLayer := (.leaf (sunMask%
      ["2z2190/8z6700/4z121/1z7494/8z120/4z964/1z1731/8z344/4z2008/1z3291/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0238 : QuadLayer := (.node layer8_2_part_0236 layer8_2_part_0237)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0239 : QuadLayer := (.leaf (sunMask%
    ["4z1042/8z8547/1z325/4z3676/1z3077/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0240 : QuadLayer := (.leaf (sunMask%
      ["4z1953/1z1951/2z11/8z3442/1z2949/1z6809/1z406/8z27/1z462/4z4974/4z6754/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0241 : QuadLayer := (.node layer8_2_part_0239 layer8_2_part_0240)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0242 : QuadLayer := (.node layer8_2_part_0238 layer8_2_part_0241)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0243 : QuadLayer := (.leaf (sunMask% ["1z8382/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0244 : QuadLayer := (.leaf (sunMask%
      ["4z868/4z5670/4z894/4z5847/8z11206/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0245 : QuadLayer := (.node layer8_2_part_0243 layer8_2_part_0244)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0246 : QuadLayer := (.leaf (sunMask%
      ["1z6893/1z2420/1z3465/2z5222/1z866/2z1863/4z866/4z5774/8z1721/2z87/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0247 : QuadLayer := (.leaf (sunMask%
      ["8z668/1z6609/8z13/2z3220/4z412/8z21/4z674/1z8785/2z4275/4z1879/4z1897/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0248 : QuadLayer := (.node layer8_2_part_0246 layer8_2_part_0247)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0249 : QuadLayer := (.node layer8_2_part_0245 layer8_2_part_0248)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0250 : QuadLayer := (.node layer8_2_part_0242 layer8_2_part_0249)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0251 : QuadLayer := (.node layer8_2_part_0235 layer8_2_part_0250)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0252 : QuadLayer := (.node layer8_2_part_0220 layer8_2_part_0251)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0253 : QuadLayer := (.node layer8_2_part_0189 layer8_2_part_0252)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0254 : QuadLayer := (.node layer8_2_part_0126 layer8_2_part_0253)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0255 : QuadLayer := (.leaf (sunMask%
      ["1z382/4z1431/8z7524/2z3142/1z3655/4z1835/2z15/1z5339/4z1329/2z21/8z65/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0256 : QuadLayer := (.leaf (sunMask%
    ["8z1297/1z8073/1z1092/4z18/204z10523/2z6087/1z1337/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0257 : QuadLayer := (.node layer8_2_part_0255 layer8_2_part_0256)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0258 : QuadLayer := (.leaf (sunMask%
      [
    "201z61/4z5425/2z648/1z2777/4z3211/1z19/2z316/1z1024/4z5104/1z522/2z1278/2z533/2z3475/",
    "4z874/1z1338/2z108/4z1744/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0259 : QuadLayer := (.leaf (sunMask%
      ["2004z5100/4z381/1z10686/4008z3342/2z1680/2z1853/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0260 : QuadLayer := (.node layer8_2_part_0258 layer8_2_part_0259)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0261 : QuadLayer := (.node layer8_2_part_0257 layer8_2_part_0260)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0262 : QuadLayer := (.leaf (sunMask%
      ["8z13/2z2030/4z3340/2z1636/80000000002z376/4z1044/8z3097/8z8527/1z4527/1z377/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0263 : QuadLayer := (.leaf (sunMask% [
    "8z6959/8z2475/1z208/4z1055/4z365/1z2608/4z3357/2z256/2z683/8002z36/4z68/2z4085/4z480/",
    "4z1796/4z12/2z1501/1z3727/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0264 : QuadLayer := (.node layer8_2_part_0262 layer8_2_part_0263)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0265 : QuadLayer := (.leaf (sunMask%
      ["4z544/4z3476/1z13554/8z4915/4z26/4000000008z3977/1z2767/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0266 : QuadLayer := (.leaf (sunMask%
      ["8z2865/1z8128/801z5927/4001z533/2z5473/4z6754/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0267 : QuadLayer := (.node layer8_2_part_0265 layer8_2_part_0266)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0268 : QuadLayer := (.node layer8_2_part_0264 layer8_2_part_0267)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0269 : QuadLayer := (.node layer8_2_part_0261 layer8_2_part_0268)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0270 : QuadLayer := (.leaf (sunMask%
    ["4z3476/1z35/8z3976/1z21977/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0271 : QuadLayer := (.leaf (sunMask%
      ["1z71/2z9562/1z1226/1z106/102z303/1z10353/8z7069/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0272 : QuadLayer := (.node layer8_2_part_0270 layer8_2_part_0271)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0273 : QuadLayer := (.leaf (sunMask%
      ["4z3362/8z1583/4z22164/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0274 : QuadLayer := (.leaf (sunMask%
      ["2z2406/8z898/1z1148/4z1232/4z4234/1z1059/1z14655/94z23/2z2744/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0275 : QuadLayer := (.node layer8_2_part_0273 layer8_2_part_0274)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0276 : QuadLayer := (.node layer8_2_part_0272 layer8_2_part_0275)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0277 : QuadLayer := (.leaf (sunMask%
    ["4z42/2z10481/2z6006/2z641/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0278 : QuadLayer := (.leaf (sunMask% ["4z6804/2z1902/4z2740/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0279 : QuadLayer := (.node layer8_2_part_0277 layer8_2_part_0278)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0280 : QuadLayer := (.leaf (sunMask%
    ["1z7835/4z6214/4z536/40000008z438/1z84/1z2193/1z7939/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0281 : QuadLayer := (.leaf (sunMask%
    ["68z40/4z9677/2z5550/4z212/2z1717/2z6893/1z116/2z1217/8z1708/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0282 : QuadLayer := (.node layer8_2_part_0280 layer8_2_part_0281)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0283 : QuadLayer := (.node layer8_2_part_0279 layer8_2_part_0282)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0284 : QuadLayer := (.node layer8_2_part_0276 layer8_2_part_0283)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0285 : QuadLayer := (.node layer8_2_part_0269 layer8_2_part_0284)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0286 : QuadLayer := (.leaf (sunMask%
      ["1z2901/8z2301/4z559/2z18/1z262/4z25/2z9788/2z108/2z216/1z669/8z5808/4z299/4z6858/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0287 : QuadLayer := (.leaf (sunMask%
    ["1z10/8z13388/2z946/4z463/2z499/4z1130/1z11461/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0288 : QuadLayer := (.node layer8_2_part_0286 layer8_2_part_0287)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0289 : QuadLayer := (.leaf (sunMask%
      ["1z1224/8z149/2z5519/2z7018/4z43/400008z7852/2z2631/8z803/4z149/2z1813/8z349/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0290 : QuadLayer := (.leaf (sunMask%
    ["8z14752/8z5215/2z1253/4z3091/2z1964/8z607/1z1493/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0291 : QuadLayer := (.node layer8_2_part_0289 layer8_2_part_0290)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0292 : QuadLayer := (.node layer8_2_part_0288 layer8_2_part_0291)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0293 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0294 : QuadLayer := (.leaf (sunMask% [
    "1z2285/2z624/108z157/4z312/2z1159/4z587/108z86/2z519/8z541/2z270/2z10398/4z5725/1z434",
    "/1z167/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0295 : QuadLayer := (.node layer8_2_part_0293 layer8_2_part_0294)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0296 : QuadLayer := (.leaf 0x0)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0297 : QuadLayer := (.leaf (sunMask% [
    "1z2657/2z108/4z2307/1z1007/4z186/2z1842/8z1876/2z3077/1z1379/1z2578/8z2779/208z96/1z3",
    "119/1z13/2z241/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0298 : QuadLayer := (.node layer8_2_part_0296 layer8_2_part_0297)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0299 : QuadLayer := (.node layer8_2_part_0295 layer8_2_part_0298)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0300 : QuadLayer := (.node layer8_2_part_0292 layer8_2_part_0299)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0301 : QuadLayer := (.leaf (sunMask% ["2z7992/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0302 : QuadLayer := (.leaf (sunMask%
      ["2z1253/1z2371/2z4878/2z5258/8z715/1z5973/4z4792/8z2404/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0303 : QuadLayer := (.node layer8_2_part_0301 layer8_2_part_0302)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0304 : QuadLayer := (.leaf (sunMask%
      ["2z26190/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0305 : QuadLayer := (.leaf (sunMask%
      ["4z1577/2z4401/4z5080/1z2074/4z565/1z1209/4z1237/8z10723/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0306 : QuadLayer := (.node layer8_2_part_0304 layer8_2_part_0305)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0307 : QuadLayer := (.node layer8_2_part_0303 layer8_2_part_0306)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0308 : QuadLayer := (.leaf (sunMask%
    ["1z2891/1z197/1z5968/1z63/2004z2256/4z2251/8z736/1z190/4z4648/1z2695/2z7992/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0309 : QuadLayer := (.leaf (sunMask%
    ["8z3949/1z3187/1z1886/1z6415/2z1388/2z2103/8z10891/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0310 : QuadLayer := (.node layer8_2_part_0308 layer8_2_part_0309)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0311 : QuadLayer := (.leaf (sunMask%
      ["8z4457/2z7795/2z1680/1z948/4z29/2z1358/8z37/4z326/2z1507/1z4637/8z364/4z1318/1z781/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0312 : QuadLayer := (.leaf (sunMask%
    ["1z5619/1000002z1475/2z978/4z2331/4z9418/1z3173/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0313 : QuadLayer := (.node layer8_2_part_0311 layer8_2_part_0312)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0314 : QuadLayer := (.node layer8_2_part_0310 layer8_2_part_0313)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0315 : QuadLayer := (.node layer8_2_part_0307 layer8_2_part_0314)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0316 : QuadLayer := (.node layer8_2_part_0300 layer8_2_part_0315)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0317 : QuadLayer := (.node layer8_2_part_0285 layer8_2_part_0316)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0318 : QuadLayer := (.leaf (sunMask%
    ["2z1145/2z249/1z1183/2z12402/4z3223/1z3934/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0319 : QuadLayer := (.leaf (sunMask%
    ["1z6526/1z60/2z1679/8z5001/4z609/2z3166/2z6303/2z2477/2z1133/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0320 : QuadLayer := (.node layer8_2_part_0318 layer8_2_part_0319)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0321 : QuadLayer := (.leaf (sunMask%
    ["1z867/4z246/2008000004z4894/8z21004/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0322 : QuadLayer := (.leaf (sunMask%
      ["4z601/8z1901/2z1887/1z6857/2z10220/4z75/1z207/2z6874/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0323 : QuadLayer := (.node layer8_2_part_0321 layer8_2_part_0322)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0324 : QuadLayer := (.node layer8_2_part_0320 layer8_2_part_0323)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0325 : QuadLayer := (.leaf (sunMask%
    ["800200000001z8723/1z9157/1z5658/1z2372/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0326 : QuadLayer := (.leaf (sunMask%
      ["8z4335/8z10560/2z48/1z839/8z765/2z3370/8z3516/2z4452/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0327 : QuadLayer := (.node layer8_2_part_0325 layer8_2_part_0326)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0328 : QuadLayer := (.leaf (sunMask%
      ["4z1063/2z749/1z2388/2z4192/1z5135/1z3666/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0329 : QuadLayer := (.leaf (sunMask%
      ["8z428/4z1246/4z4850/4z912/4z188/2z12423/8z2176/8z74/2z247/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0330 : QuadLayer := (.node layer8_2_part_0328 layer8_2_part_0329)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0331 : QuadLayer := (.node layer8_2_part_0327 layer8_2_part_0330)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0332 : QuadLayer := (.node layer8_2_part_0324 layer8_2_part_0331)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0333 : QuadLayer := (.leaf (sunMask%
    ["1z645/8z74/2z18500/4z3801/2z3209/14z532/2z217/8z1630/4z505/2z402/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0334 : QuadLayer := (.leaf (sunMask% ["4z6074/2z402/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0335 : QuadLayer := (.node layer8_2_part_0333 layer8_2_part_0334)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0336 : QuadLayer := (.leaf (sunMask%
      ["1z2887/8z933/4z924/2z2199/2z9545/4z6184/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0337 : QuadLayer := (.leaf (sunMask%
      ["2z274/2z217/8z39/4z4840/2z3902/2z543/4z1517/1z885/1z1940/840004z1777/4z56/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0338 : QuadLayer := (.node layer8_2_part_0336 layer8_2_part_0337)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0339 : QuadLayer := (.node layer8_2_part_0335 layer8_2_part_0338)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0340 : QuadLayer := (.leaf (sunMask%
    ["4z9674/2z1399/8z4258/4z74/2z2501/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0341 : QuadLayer := (.leaf (sunMask%
      ["8z19887/4z77/4z242/2z948/2z1558/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0342 : QuadLayer := (.node layer8_2_part_0340 layer8_2_part_0341)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0343 : QuadLayer := (.leaf (sunMask%
      ["2z10225/8z2342/1z1930/2z731/2z903/4z1696/4z15/8z1720/4z187/8z1210/4z1351/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0344 : QuadLayer := (.leaf (sunMask%
    ["1z10548/4z509/4z689/4z2932/4z3251/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0345 : QuadLayer := (.node layer8_2_part_0343 layer8_2_part_0344)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0346 : QuadLayer := (.node layer8_2_part_0342 layer8_2_part_0345)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0347 : QuadLayer := (.node layer8_2_part_0339 layer8_2_part_0346)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0348 : QuadLayer := (.node layer8_2_part_0332 layer8_2_part_0347)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0349 : QuadLayer := (.leaf (sunMask%
    ["4z421/8z9196/2z4107/1z2422/2z2866/1z409/8z4920/8z2708/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0350 : QuadLayer := (.leaf (sunMask% [
    "1z497/1480002000000004z11/200002z1305/8z162/4z5712/1z1639/1z3178/8z2729/2z867/2z98/2z",
    "325/1z691/4z1330/1z16/8z206/4042z105/8z218/a1z15/2z104/2z250/8z1910/42z43/4z291/4z502",
    "8/2z355/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0351 : QuadLayer := (.node layer8_2_part_0349 layer8_2_part_0350)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0352 : QuadLayer := (.leaf (sunMask%
    ["8z8522/2z4781/1z899/2z1522/2z1450/1z9455/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0353 : QuadLayer := (.leaf (sunMask% ["8z26634/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0354 : QuadLayer := (.node layer8_2_part_0352 layer8_2_part_0353)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0355 : QuadLayer := (.node layer8_2_part_0351 layer8_2_part_0354)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0356 : QuadLayer := (.leaf (sunMask%
      ["82z29/41z20/4z313/2z2024/8z1916/4z1888/4z3522/2z518/8z6866/2z11516/2z402/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0357 : QuadLayer := (.leaf (sunMask% [
    "4z640/2z93/4z822/4z1085/8z2401/1z1493/4z110/8z215/1z189/2z623/8z380/8z819/1z49/108000",
    "8z1145/1z43/4z276/8z107/1z289/2z88/4z6118/8z5789/4z1763/8z517/4z1226/1z2565/2z114/820",
    "000000004z276/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0358 : QuadLayer := (.node layer8_2_part_0356 layer8_2_part_0357)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0359 : QuadLayer := (.leaf (sunMask% [
    "1z53/8z1358/2z4878/2z48/1z217/2z1363/1z922/8z3224/4z33/2z2947/4z1584/2z2594/2z108/4z7",
    "346/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0360 : QuadLayer := (.leaf (sunMask%
    ["8z1041/82z1331/4z25/2z18732/8z3535/4z3006/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0361 : QuadLayer := (.node layer8_2_part_0359 layer8_2_part_0360)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0362 : QuadLayer := (.node layer8_2_part_0358 layer8_2_part_0361)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0363 : QuadLayer := (.node layer8_2_part_0355 layer8_2_part_0362)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0364 : QuadLayer := (.leaf (sunMask%
    ["2z5506/1z1958/1z774/2z14945/1z2564/4z389/20004z33/1z2095/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0365 : QuadLayer := (.leaf (sunMask% [
    "8z1035/2z6525/1z3087/2z6143/1z4104/az30/8z403/2z27/4z110/1z1165/200000001z890/808z39/",
    "10802z11/4z2305/8z2085/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0366 : QuadLayer := (.node layer8_2_part_0364 layer8_2_part_0365)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0367 : QuadLayer := (.leaf (sunMask% [
    "2z752/1z23/4z281/1z653/1z650/1z261/8z391/1z1673/4z6154/401z86/12z11/1z2952/20002z78/1",
    "z6976/2z225/1z2684/2z593/2z1648/8z2126/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0368 : QuadLayer := (.leaf (sunMask% [
    "4z7472/1z131/4z816/8z269/4z217/6z194/8z719/2z505/2z82/1z409/1z2328/2z540/8z214/1z3222",
    "/4z4041/8z107/1z778/2z221/200008z1213/1z2559/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0369 : QuadLayer := (.node layer8_2_part_0367 layer8_2_part_0368)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0370 : QuadLayer := (.node layer8_2_part_0366 layer8_2_part_0369)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0371 : QuadLayer := (.leaf (sunMask%
      ["8z832/4z2706/1z3487/8z528/4z184/8z1480/1z8032/2z4002/1z1293/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0372 : QuadLayer := (.leaf (sunMask%
      ["1z1293/1z17607/4z3826/8z46/4z376/1z268/2z2104/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0373 : QuadLayer := (.node layer8_2_part_0371 layer8_2_part_0372)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0374 : QuadLayer := (.leaf (sunMask%
      ["2z3061/4z266/1z7737/1z4971/8z3218/4z2387/4z2750/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0375 : QuadLayer := (.leaf (sunMask%
["8z32/1z4239/4084z26/84z15/8z3095/1z1790/1z1910/8z378/2z1587/8z44/8z1916/1z434/1z8960/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0376 : QuadLayer := (.node layer8_2_part_0374 layer8_2_part_0375)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0377 : QuadLayer := (.node layer8_2_part_0373 layer8_2_part_0376)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0378 : QuadLayer := (.node layer8_2_part_0370 layer8_2_part_0377)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0379 : QuadLayer := (.node layer8_2_part_0363 layer8_2_part_0378)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0380 : QuadLayer := (.node layer8_2_part_0348 layer8_2_part_0379)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0381 : QuadLayer := (.node layer8_2_part_0317 layer8_2_part_0380)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0382 : QuadLayer := (.leaf (sunMask%
      ["1z7660/1z3429/8z538/8z273/8z3410/8z1534/8z1133/8z11178/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0383 : QuadLayer := (.leaf (sunMask%
      ["2z1815/2z100/2z4714/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0384 : QuadLayer := (.node layer8_2_part_0382 layer8_2_part_0383)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0385 : QuadLayer := (.leaf (sunMask%
      ["4z6747/4z3219/1z326/8z4332/8z4546/2z62/8z53/4z209/2z1663/4z4640/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0386 : QuadLayer := (.leaf (sunMask% [
    "8z141/8z1009/1z326/8z57/8z919/1z368/1z1673/1z8047/2z1001/4z900/1z1531/2z2281/2z830/2z",
    "475/2z650/8z329/2z167/1z61/1z5140/8z2161/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0387 : QuadLayer := (.node layer8_2_part_0385 layer8_2_part_0386)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0388 : QuadLayer := (.node layer8_2_part_0384 layer8_2_part_0387)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0389 : QuadLayer := (.leaf (sunMask% [
    "1z2986/8z500/1z41/1z36/2z95/2z1443/81z2335/4z552/8z103/8z3421/4z1828/8z195/4z2266/8z3",
    "008/4z1321/20802z17/820000401z17/4000008z408/4z108/8z25/4z3968/8z1032/1z299/1z108/2z2",
    "5/1z3391/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0390 : QuadLayer := (.leaf (sunMask% [
    "4z535/2z654/2z3120/1z339/2z331/1z1867/2z309/2z5142/8z75/8z32/8z2028/2z1204/8z5883/8z6",
    "34/400024z755/2z327/8z212/4z54/1z920/8z331/4z761/1z2460/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0391 : QuadLayer := (.node layer8_2_part_0389 layer8_2_part_0390)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0392 : QuadLayer := (.leaf (sunMask% [
    "4z1132/1z203/8z456/1z170/8z1448/2z543/4z5654/4004z540/8008z7637/4z44/1z429/41z21/1040",
    "02z10/24002z22/1z41/28z82/4z199/2z2531/4008z2171/4z446/2z218/2z589/8z1018/8z2064/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0393 : QuadLayer := (.leaf (sunMask% [
    "1z434/1z895/2z408/1z51/1z703/8z112/8z754/1z111/2z110/1z347/8z978/4z54/1z7208/2z217/8z",
    "873/1z103/1z652/400201z3244/8z1154/8z2760/4z2958/2z2788/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0394 : QuadLayer := (.node layer8_2_part_0392 layer8_2_part_0393)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0395 : QuadLayer := (.node layer8_2_part_0391 layer8_2_part_0394)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0396 : QuadLayer := (.node layer8_2_part_0388 layer8_2_part_0395)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0397 : QuadLayer := (.leaf (sunMask% [
    "8z107/1z1413/2z3198/4z3830/8z475/8z1221/4z354/1z2024/8z59/1002z1787/8z2441/2z6091/4z3",
    "152/4z706/8z494/1z1052/2z364/2z993/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0398 : QuadLayer := (.leaf (sunMask% ["8z6521/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0399 : QuadLayer := (.node layer8_2_part_0397 layer8_2_part_0398)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0400 : QuadLayer := (.leaf (sunMask% [
    "2z895/2z461/1z224/4z1878/4z1565/4z28/1z35/2z265/8z83/4z708/8z870/2z328/8z5516/2z6613/",
    "4z2969/1z3537/1z326/8z336/2z1604/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0401 : QuadLayer := (.leaf (sunMask% ["1z24458/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0402 : QuadLayer := (.node layer8_2_part_0400 layer8_2_part_0401)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0403 : QuadLayer := (.node layer8_2_part_0399 layer8_2_part_0402)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0404 : QuadLayer := (.leaf (sunMask%
    ["1z580/1z727/8z3105/8z1373/4z808/8z74/1z1990/8z9037/8z3942/4z7235/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0405 : QuadLayer := (.leaf (sunMask% [
    "4z1274/4z109/4z465/8z434/4z3848/4z108/8z2306/4z560/2z3135/2z265/4z1704/8z1588/2z59/8z",
    "186/4z9036/1z943/2z55/4z596/8z760/4z2451/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0406 : QuadLayer := (.node layer8_2_part_0404 layer8_2_part_0405)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0407 : QuadLayer := (.leaf (sunMask%
      ["1z472/2z4202/8z9875/8z1575/8z760/4z3255/1z2174/8z3410/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0408 : QuadLayer := (.leaf (sunMask%
      ["1z4173/8z12471/4z9810/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0409 : QuadLayer := (.node layer8_2_part_0407 layer8_2_part_0408)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0410 : QuadLayer := (.node layer8_2_part_0406 layer8_2_part_0409)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0411 : QuadLayer := (.node layer8_2_part_0403 layer8_2_part_0410)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0412 : QuadLayer := (.node layer8_2_part_0396 layer8_2_part_0411)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0413 : QuadLayer := (.leaf (sunMask%
      ["8z2028/1z2786/8z9524/84z766/8z1124/1z2531/1z10100/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0414 : QuadLayer := (.leaf (sunMask%
      ["2z10060/2z4815/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0415 : QuadLayer := (.node layer8_2_part_0413 layer8_2_part_0414)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0416 : QuadLayer := (.leaf (sunMask%
      ["1z3498/4z10659/4z857/4z1900/4z370/1z26/1z1013/108z17/8z832/1z2539/2z2349/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0417 : QuadLayer := (.leaf (sunMask% ["4z3683/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0418 : QuadLayer := (.node layer8_2_part_0416 layer8_2_part_0417)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0419 : QuadLayer := (.node layer8_2_part_0415 layer8_2_part_0418)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0420 : QuadLayer := (.leaf (sunMask%
      ["8z213/404z26/1z140/1z11/1z5074/1z5550/4z3032/8z2642/4z464/1z9296/8z586/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0421 : QuadLayer := (.leaf (sunMask% ["1z22178/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0422 : QuadLayer := (.node layer8_2_part_0420 layer8_2_part_0421)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0423 : QuadLayer := (.leaf (sunMask%
      ["4z13362/2z3325/4z651/1z4662/2z1057/2z1421/24z3226/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0424 : QuadLayer := (.leaf (sunMask%
      ["2z5065/4z9810/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0425 : QuadLayer := (.node layer8_2_part_0423 layer8_2_part_0424)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0426 : QuadLayer := (.node layer8_2_part_0422 layer8_2_part_0425)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0427 : QuadLayer := (.node layer8_2_part_0419 layer8_2_part_0426)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0428 : QuadLayer := (.leaf (sunMask%
      ["8z2499/4z6983/41z407/43z24/cz24/4z409/8z5846/1z2623/2z760/1z10410/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0429 : QuadLayer := (.leaf (sunMask%
      ["1z17877/1z1410/4z2503/1z2349/8z1162/8z211/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0430 : QuadLayer := (.node layer8_2_part_0428 layer8_2_part_0429)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0431 : QuadLayer := (.leaf (sunMask%
      ["4z870/2z2554/4z5297/8z7975/4z570/1z2312/4z9384/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0432 : QuadLayer := (.leaf (sunMask% [
    "4z3306/2z161/80000000004z216/1z108/22z17/8z840/4z410/104z1085/42z159/2z545/1z1537/4z2",
    "0/4z639/44z223/4z426/1z1011/8z578/8z104/8z997/1z1284/1z109/4z1197/8z1804/4z846/2z314/",
    "4z10/1002z954/1z346/1z333/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0433 : QuadLayer := (.node layer8_2_part_0431 layer8_2_part_0432)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0434 : QuadLayer := (.node layer8_2_part_0430 layer8_2_part_0433)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0435 : QuadLayer := (.leaf (sunMask%
      ["8z2864/8z1060/8z20/8z3691/4z7304/1z760/8z7298/1z6208/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0436 : QuadLayer := (.leaf (sunMask% [
    "28z25/200004z11/8z615/az127/1z81/2z26/20002z11/41z832/2000004z139/2z32/1z5386/1z773/2",
    "z509/8z673/4z112/9z4403/8z779/8z1457/8z2162/2z11/4004z15/8z620/4z434/2z429/20008z158/",
    "4z823/2z11/4z206/1z74/8z99/1z5170/4z470/4z566/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0437 : QuadLayer := (.node layer8_2_part_0435 layer8_2_part_0436)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0438 : QuadLayer := (.leaf (sunMask%
      ["1z255/8z663/4z111/4z1401/9z43/2z2522/4z8065/8z11945/8z1561/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0439 : QuadLayer := (.leaf (sunMask% [
    "8z2278/1z1050/1z999/1z2493/1z771/1z1304/1z652/4z1304/4z2363/2z133/1z160/1z358/1z252/1",
    "z314/2088z10/20000000004z145/1z2641/4z324/1z594/2z31/1z2101/1z3190/4z1695/1z1795/2z32",
    "3/4z637/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0440 : QuadLayer := (.node layer8_2_part_0438 layer8_2_part_0439)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0441 : QuadLayer := (.node layer8_2_part_0437 layer8_2_part_0440)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0442 : QuadLayer := (.node layer8_2_part_0434 layer8_2_part_0441)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0443 : QuadLayer := (.node layer8_2_part_0427 layer8_2_part_0442)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0444 : QuadLayer := (.node layer8_2_part_0412 layer8_2_part_0443)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0445 : QuadLayer := (.leaf (sunMask%
      ["2z921/8z380/2z8339/8z1469/1z6471/1z11406/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0446 : QuadLayer := (.leaf (sunMask%
      ["8z977/1z266/1z4351/4z10467/4z2890/5z3554/42z6223/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0447 : QuadLayer := (.node layer8_2_part_0445 layer8_2_part_0446)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0448 : QuadLayer := (.leaf (sunMask%
      ["8z7414/4z677/2z1137/8z1987/4z11014/1z4923/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0449 : QuadLayer := (.leaf (sunMask%
      ["2z1194/4z7688/4z2641/2z638/1z1913/2z3958/4z136/2z79/1z882/48000001z2973/4z2703/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0450 : QuadLayer := (.node layer8_2_part_0448 layer8_2_part_0449)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0451 : QuadLayer := (.node layer8_2_part_0447 layer8_2_part_0450)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0452 : QuadLayer := (.leaf (sunMask% ["8z6626/1z6474/8z6246/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0453 : QuadLayer := (.leaf (sunMask%
      ["2z20132/8z5224/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0454 : QuadLayer := (.node layer8_2_part_0452 layer8_2_part_0453)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0455 : QuadLayer := (.leaf (sunMask% [
    "1z6163/2z434/2z1695/2z689/8z1854/2z217/8z64/8z10440/8z687/2z87/8z129/8z70/1z3263/4z16",
    "29/2z369/1z1739/2z198/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0456 : QuadLayer := (.leaf (sunMask%
      ["1z9064/2z2189/4z605/28z9332/4z760/2z1034/1z1248/4z519/4z3532/2z1193/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0457 : QuadLayer := (.node layer8_2_part_0455 layer8_2_part_0456)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0458 : QuadLayer := (.node layer8_2_part_0454 layer8_2_part_0457)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0459 : QuadLayer := (.node layer8_2_part_0451 layer8_2_part_0458)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0460 : QuadLayer := (.leaf (sunMask% ["4z16389/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0461 : QuadLayer := (.leaf (sunMask%
    ["1z1851/2z19429/1z213/8z5994/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0462 : QuadLayer := (.node layer8_2_part_0460 layer8_2_part_0461)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0463 : QuadLayer := (.leaf (sunMask%
      ["4z2718/8z2465/1z2553/1z2568/44z10/2z205/1z1571/8z22/1z3686/1z11697/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0464 : QuadLayer := (.leaf (sunMask%
      ["10000000004z947/8z5087/4z6421/1z1849/4z3749/1z3281/8z7486/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0465 : QuadLayer := (.node layer8_2_part_0463 layer8_2_part_0464)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0466 : QuadLayer := (.node layer8_2_part_0462 layer8_2_part_0465)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0467 : QuadLayer := (.leaf (sunMask%
    ["408z286/11z61/8z5810/4z2391/1z817/4z450/1z3190/4z3016/8z5541/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0468 : QuadLayer := (.leaf (sunMask% ["8z23540/8z1374/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0469 : QuadLayer := (.node layer8_2_part_0467 layer8_2_part_0468)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0470 : QuadLayer := (.leaf (sunMask%
      ["2z4512/4z1782/2z3851/4z4819/4z2559/4z8558/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0471 : QuadLayer := (.leaf (sunMask%
      ["8z1268/2z780/8z4894/4z848/2z4145/4z867/4000200001z4650/8z1635/2z215/4z5236/2z3321/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0472 : QuadLayer := (.node layer8_2_part_0470 layer8_2_part_0471)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0473 : QuadLayer := (.node layer8_2_part_0469 layer8_2_part_0472)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0474 : QuadLayer := (.node layer8_2_part_0466 layer8_2_part_0473)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0475 : QuadLayer := (.node layer8_2_part_0459 layer8_2_part_0474)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0476 : QuadLayer := (.leaf (sunMask%
      ["8z3592/2z627/8z1929/8z4145/1z36/2z56/1z2947/2z1199/1z10504/4z4162/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0477 : QuadLayer := (.leaf (sunMask%
      ["4z9283/2z8783/8z70/8z16/8z4563/2z1416/4z1909/4z42/4z2066/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0478 : QuadLayer := (.node layer8_2_part_0476 layer8_2_part_0477)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0479 : QuadLayer := (.leaf (sunMask% [
    "4z1116/12z98/2z3237/2z107/2z1304/2z3729/4z2784/100002z11/1z1618/1z534/2z328/2z639/2z1",
    "76/4z159/2z543/8z325/2z45/8z2132/2z1014/8z67/8z2764/4z2673/1z440/4z904/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0480 : QuadLayer := (.leaf (sunMask%
      ["1z5358/4z4361/4z12/42z2588/1z3409/1z2953/1z118/4000000200000004z1975/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0481 : QuadLayer := (.node layer8_2_part_0479 layer8_2_part_0480)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0482 : QuadLayer := (.node layer8_2_part_0478 layer8_2_part_0481)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0483 : QuadLayer := (.leaf (sunMask% [
    "8z2300/8z700/2z1038/8z542/1z1288/2z232/2z109/8z1375/202z18/8z16/28z14/8z292/1z1173/2z",
    "1087/8z6741/2z3826/20002z542/1z629/2z5384/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0484 : QuadLayer := (.leaf (sunMask% ["1z6624/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0485 : QuadLayer := (.node layer8_2_part_0483 layer8_2_part_0484)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0486 : QuadLayer := (.leaf (sunMask%
    ["1z831/2z5469/1z316/2z5051/8z287/8z19/1z9004/8z4078/4z2479/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0487 : QuadLayer := (.leaf (sunMask%
      ["1z639/8z72/4z5834/8z3283/2z2286/1z5574/4z9403/400008z2813/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0488 : QuadLayer := (.node layer8_2_part_0486 layer8_2_part_0487)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0489 : QuadLayer := (.node layer8_2_part_0485 layer8_2_part_0488)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0490 : QuadLayer := (.node layer8_2_part_0482 layer8_2_part_0489)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0491 : QuadLayer := (.leaf (sunMask% ["2z891/2z11414/1z7457/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0492 : QuadLayer := (.leaf (sunMask%
      ["8z10641/2z3162/1z10226/2z4286/1z1195/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0493 : QuadLayer := (.node layer8_2_part_0491 layer8_2_part_0492)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0494 : QuadLayer := (.leaf (sunMask%
      ["1z2131/4z1252/1z4492/2z10731/4z43/1z5549/2z3141/8z2191/8z134/4z13/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0495 : QuadLayer := (.leaf (sunMask%
      ["8z20837/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0496 : QuadLayer := (.node layer8_2_part_0494 layer8_2_part_0495)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0497 : QuadLayer := (.node layer8_2_part_0493 layer8_2_part_0496)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0498 : QuadLayer := (.leaf (sunMask% [
    "8z10083/2z625/4z1837/2z10/8z250/1z156/8z245/6z324/4z841/2z699/1z4392/2z18/8z2158/84z2",
    "57/8z96/2z366/2z431/4z384/2z251/20001z553/4z2837/1z138/4z1879/1z348/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0499 : QuadLayer := (.leaf (sunMask% [
    "8z651/2z251/2z2111/8z7315/8z1195/4z716/1z155/2z7170/4z1404/2z3162/1804z29/8z97/2z2100",
    "/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0500 : QuadLayer := (.node layer8_2_part_0498 layer8_2_part_0499)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0501 : QuadLayer := (.leaf (sunMask% [
    "8z1860/1z2517/4z2190/1z1235/8z7565/4z3132/4z2762/8z212/2z815/1z57/2z179/1z38/1z514/1z",
    "3050/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0502 : QuadLayer := (.leaf (sunMask%
    ["2z329/4z11463/4z3379/2z2712/4z35/4z2192/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0503 : QuadLayer := (.node layer8_2_part_0501 layer8_2_part_0502)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0504 : QuadLayer := (.node layer8_2_part_0500 layer8_2_part_0503)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0505 : QuadLayer := (.node layer8_2_part_0497 layer8_2_part_0504)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0506 : QuadLayer := (.node layer8_2_part_0490 layer8_2_part_0505)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0507 : QuadLayer := (.node layer8_2_part_0475 layer8_2_part_0506)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0508 : QuadLayer := (.node layer8_2_part_0444 layer8_2_part_0507)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0509 : QuadLayer := (.node layer8_2_part_0381 layer8_2_part_0508)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0510 : QuadLayer := (.node layer8_2_part_0254 layer8_2_part_0509)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0511 : QuadLayer := (.leaf (sunMask%
      ["2z4995/1z14126/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0512 : QuadLayer := (.leaf (sunMask%
      ["4z3862/4z29/8z1848/2z1121/1z8643/200008z3326/2z954/1z1195/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0513 : QuadLayer := (.node layer8_2_part_0511 layer8_2_part_0512)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0514 : QuadLayer := (.leaf (sunMask%
      ["4z16631/1z7172/2z5482/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0515 : QuadLayer := (.leaf (sunMask% [
    "1z2248/1z11/1z5641/1z1921/2z4629/2z420/1z5294/4z3833/4z233/1z369/2z325/1z978/2z598/4z",
    "246/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0516 : QuadLayer := (.node layer8_2_part_0514 layer8_2_part_0515)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0517 : QuadLayer := (.node layer8_2_part_0513 layer8_2_part_0516)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0518 : QuadLayer := (.leaf (sunMask% [
    "8z2593/8z2796/3z1661/2z433/28000000002z208/8z1194/50000000004z623/4z97/8z6114/8z1526/",
    "220000000080004z849/400000a0000000008z611/1z1444/4z4457/20000000008z529/4z2356/18004z",
    "10/40020001z775/8z1276/8z157/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0519 : QuadLayer := (.leaf (sunMask% [
    "8z1317/8z211/4z1016/4z387/8z3478/2z742/2z18/4z1511/8z21/2z11/1z316/4z85/2z214/2008z31",
    "/4z1038/1z5157/8z547/8z4312/800000802z13/2z11/1z316/4z75/8z791/4z18/8z2023/2z32/804z2",
    "05/180cz29/8004z16/4z2178/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0520 : QuadLayer := (.node layer8_2_part_0518 layer8_2_part_0519)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0521 : QuadLayer := (.leaf (sunMask% [
    "8z1371/4z596/1z246/1z351/1z189/6z436/2z1093/201z867/201z543/2z2989/8z1966/1z761/1z174",
    "/4z195/2z432/2z30/2z27/408004z41/109404z27/4000000020001z59/40008z25/4z392/4z17/1008z",
    "1770/1z1925/2z452/8z1828/4z1850/8z523/4z780/8z319/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0522 : QuadLayer := (.leaf (sunMask% [
    "8z10/8z893/8z1550/8z593/4z1503/8z456/2z4553/8z467/4z816/2z830/8z17/1z1086/2z4128/2z32",
    "0/100001z23/90004z12/1z11/8z409/4z213/1z111/2z4646/8z3942/3z44/1z172/84z264/4z60/2z10",
    "2/4z2228/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0523 : QuadLayer := (.node layer8_2_part_0521 layer8_2_part_0522)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0524 : QuadLayer := (.node layer8_2_part_0520 layer8_2_part_0523)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0525 : QuadLayer := (.node layer8_2_part_0517 layer8_2_part_0524)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0526 : QuadLayer := (.leaf (sunMask%
      ["1z652/4z973/8z884/4z483/1z911/1z3369/4z4239/4z215/4z4797/4z2117/4z6464/4z1581/8z2308/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0527 : QuadLayer := (.leaf (sunMask% [
    "4z3061/2z5470/4z3014/1z1083/4z604/1z3642/2z1519/8z773/8z815/8z280/8z3250/8z3253/4z106",
    "9/2z48/1z291/1z360/4z1355/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0528 : QuadLayer := (.node layer8_2_part_0526 layer8_2_part_0527)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0529 : QuadLayer := (.leaf (sunMask%
      ["8z799/2z7223/1z1304/1z10019/1z5117/8z421/8z1669/2z2003/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0530 : QuadLayer := (.leaf (sunMask%
      ["4z67/2z391/1z1629/1z4281/2z730/8z52/1z2122/4z3352/4z3931/2z5936/4z7402/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0531 : QuadLayer := (.node layer8_2_part_0529 layer8_2_part_0530)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0532 : QuadLayer := (.node layer8_2_part_0528 layer8_2_part_0531)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0533 : QuadLayer := (.leaf (sunMask% [
    "2z1411/2z6477/8z842/4z547/8z3056/2z2009/4z2436/8z237/8z2702/8z2277/1z2090/4z432/4z169",
    "8/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0534 : QuadLayer := (.leaf (sunMask%
    ["2z5203/8z815/4z1665/1z5316/1z1509/8z4484/4z8237/1z516/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0535 : QuadLayer := (.node layer8_2_part_0533 layer8_2_part_0534)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0536 : QuadLayer := (.leaf (sunMask% [
    "1z4236/8z543/1z584/2z173/2z136/4z1019/8z45/4z1184/4z3604/8z1612/2z2280/2z2950/8z5109/",
    "4z1952/1z317/4z3348/1z207/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0537 : QuadLayer := (.leaf (sunMask%
      ["2z600/2z316/2z7102/2z6803/2z11440/4z650/1z30/2z1128/4z428/1z50/1z156/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0538 : QuadLayer := (.node layer8_2_part_0536 layer8_2_part_0537)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0539 : QuadLayer := (.node layer8_2_part_0535 layer8_2_part_0538)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0540 : QuadLayer := (.node layer8_2_part_0532 layer8_2_part_0539)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0541 : QuadLayer := (.node layer8_2_part_0525 layer8_2_part_0540)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0542 : QuadLayer := (.leaf (sunMask% [
    "1z787/88z434/8z309/1z614/8z7502/2z4887/8z267/4z224/1z925/2z4188/8z1676/1z151/2z668/4z",
    "49/208z2238/1z2519/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0543 : QuadLayer := (.leaf (sunMask%
      ["1z3912/4z37/1z13413/8z1663/8z1793/4z3595/2z2598/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0544 : QuadLayer := (.node layer8_2_part_0542 layer8_2_part_0543)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0545 : QuadLayer := (.leaf (sunMask%
      ["4z2471/1z15271/8z1009/8z1171/8z2826/2z272/2z217/8z11/1z95/1z926/1z2879/8z1567/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0546 : QuadLayer := (.leaf (sunMask%
    ["2z4637/8z17296/4z1175/2z638/1z3179/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0547 : QuadLayer := (.node layer8_2_part_0545 layer8_2_part_0546)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0548 : QuadLayer := (.node layer8_2_part_0544 layer8_2_part_0547)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0549 : QuadLayer := (.leaf (sunMask% [
    "1z5697/2z1546/2z2424/1z704/2z1002/18z1014/1z2500/8z1749/2z2102/8z398/8z977/2z1300/1z2",
    "721/12z495/8z4137/2z713/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0550 : QuadLayer := (.leaf (sunMask%
      ["8z1702/1z217/4z40/2z2624/8z5815/1z3588/2z14/8z3174/2z1050/1z695/2z2252/1z7418/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0551 : QuadLayer := (.node layer8_2_part_0549 layer8_2_part_0550)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0552 : QuadLayer := (.leaf (sunMask%
    ["4z2001/8z43/8z7528/2z2104/4z6954/2z9913/8z1025/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0553 : QuadLayer := (.leaf (sunMask%
    ["2z4222/8z1969/8z12628/8z4037/1z1608/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0554 : QuadLayer := (.node layer8_2_part_0552 layer8_2_part_0553)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0555 : QuadLayer := (.node layer8_2_part_0551 layer8_2_part_0554)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0556 : QuadLayer := (.node layer8_2_part_0548 layer8_2_part_0555)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0557 : QuadLayer := (.leaf (sunMask% [
    "4z227/2z3953/4002z774/8z3099/2z3808/2z393/2z3514/8z868/1z624/8z4502/2z3688/1z203/2z21",
    "7/8z104/8z220/4z473/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0558 : QuadLayer := (.leaf (sunMask%
      ["4z8503/4z1695/8z2255/1z10/8z11291/2z803/8z273/2z2467/2z2124/4z473/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0559 : QuadLayer := (.node layer8_2_part_0557 layer8_2_part_0558)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0560 : QuadLayer := (.leaf (sunMask%
    ["1z385/2z159/4z2422/2z7732/1z1108/1z3038/1z1839/1z11459/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0561 : QuadLayer := (.leaf (sunMask%
      ["4z11193/8z18709/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0562 : QuadLayer := (.node layer8_2_part_0560 layer8_2_part_0561)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0563 : QuadLayer := (.node layer8_2_part_0559 layer8_2_part_0562)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0564 : QuadLayer := (.leaf (sunMask% [
    "4z220/8z216/2z2612/1z1180/2z215/8z2514/2z116/1z644/8z7260/1z2856/8z388/2z2592/4z171/2",
    "z1078/1z3075/204z2280/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0565 : QuadLayer := (.leaf (sunMask%
      ["1z325/1z4016/1z412/1z190/2z5683/1z4099/1z8108/8z5238/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0566 : QuadLayer := (.node layer8_2_part_0564 layer8_2_part_0565)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0567 : QuadLayer := (.leaf (sunMask%
      ["4z2924/4z5266/2z910/2z270/8z227/8z2524/101z7409/8z9827/1z207/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0568 : QuadLayer := (.leaf (sunMask%
      ["8z18501/1z207/"]))
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0569 : QuadLayer := (.node layer8_2_part_0567 layer8_2_part_0568)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0570 : QuadLayer := (.node layer8_2_part_0566 layer8_2_part_0569)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0571 : QuadLayer := (.node layer8_2_part_0563 layer8_2_part_0570)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0572 : QuadLayer := (.node layer8_2_part_0556 layer8_2_part_0571)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0573 : QuadLayer := (.node layer8_2_part_0541 layer8_2_part_0572)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0575 : QuadLayer := (.node layer8_2_part_0573 layer8_2_part_0574)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0577 : QuadLayer := (.node layer8_2_part_0575 layer8_2_part_0576)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0579 : QuadLayer := (.node layer8_2_part_0577 layer8_2_part_0578)
/-- Generated certificate helper. -/
noncomputable def layer8_2_part_0580 : QuadLayer := (.node layer8_2_part_0510 layer8_2_part_0579)

/-- Generated certificate root. -/
noncomputable def L2 : QuadLayer := layer8_2_part_0580

end Sun273568.Quad.Prune8
