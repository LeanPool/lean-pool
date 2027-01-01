/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers2 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite

/-- Four-prime pruning layer `L1` for the quad layers2layer1 case. -/
noncomputable def layer2_1_part_0000 : QuadLayer := (.leaf (sunMask%
    ["1z3643/4z5243/4z657/1z464/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0001 : QuadLayer := (.leaf (sunMask% [
    "4z94/1z13/2z503/2020000000004z12/8z15/241004z70/2z166/408z35/10202z49/4z38/2002z64/20",
    "22000000004z933/4z27/1z798/2z206/2000000004z2081/4z1075/2z239/1z2547/2020000000004z28",
    "/2z164/1z48/2z856/1z44/1z349/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0002 : QuadLayer := (.node layer2_1_part_0000 layer2_1_part_0001)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0003 : QuadLayer := (.leaf (sunMask%
      ["8z442/4z178/4z1950/1z1501/14z3448/1z838/10000400002z218/2z444/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0004 : QuadLayer := (.leaf (sunMask%
      ["4z962/2z3734/2z3980/2z794/4z440/4z227/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0005 : QuadLayer := (.node layer2_1_part_0003 layer2_1_part_0004)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0006 : QuadLayer := (.node layer2_1_part_0002 layer2_1_part_0005)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0007 : QuadLayer := (.leaf (sunMask%
      ["2z205/1z152/1040004z152/1z49/4z93/8z4783/4z125/4z434/2z425/4z91/2z98/4z63/4z264/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0008 : QuadLayer := (.leaf (sunMask% [
    "1z1102/8z241/1z1561/2z63/8z735/8z15/8z171/4z372/4z31/14z1130/8z168/1z1756/1z117/1z82/",
    "4z1247/4z767/8z738/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0009 : QuadLayer := (.node layer2_1_part_0007 layer2_1_part_0008)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0010 : QuadLayer := (.leaf (sunMask%
    ["1z2078/4z640/2z1707/4z874/2001z315/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0011 : QuadLayer := (.leaf (sunMask%
    ["1z214/4z943/4z2686/142z459/4z32/8z310/8z52/1z400/20004z25/2z1613/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0012 : QuadLayer := (.node layer2_1_part_0010 layer2_1_part_0011)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0013 : QuadLayer := (.node layer2_1_part_0009 layer2_1_part_0012)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0014 : QuadLayer := (.node layer2_1_part_0006 layer2_1_part_0013)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0015 : QuadLayer := (.leaf (sunMask%
      ["1z97/1z106/1z101/8z703/184z3512/1z240/4z342/4z2002/21z21/2z501/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0016 : QuadLayer := (.leaf (sunMask%
      ["1z878/4z2575/1z2388/4z644/4z14/4z122/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0017 : QuadLayer := (.node layer2_1_part_0015 layer2_1_part_0016)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0018 : QuadLayer := (.leaf (sunMask% [
    "1z860/1z242/2z2003/1z50/5z273/4z25/1z370/4z1969/4z451/1z858/400008z464/1z470/8z66/8z7",
    "35/2z616/2z668/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0019 : QuadLayer := (.leaf (sunMask%
      ["2z3916/800400001z158/4z166/2z18/1z101/4z907/1z24/1z261/1z306/8z409/2z413/2z144/1z109/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0020 : QuadLayer := (.node layer2_1_part_0018 layer2_1_part_0019)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0021 : QuadLayer := (.node layer2_1_part_0017 layer2_1_part_0020)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0022 : QuadLayer := (.leaf (sunMask%
    ["2z1350/2z5603/8z1874/4z863/2z398/4z230/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0023 : QuadLayer := (.leaf (sunMask%
    ["4z415/1z365/4z4190/8000000004z1635/8z894/8z202/4z10/2z12/4z829/4z663/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0024 : QuadLayer := (.node layer2_1_part_0022 layer2_1_part_0023)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0025 : QuadLayer := (.leaf (sunMask% [
    "4z575/1000000008z206/8z15/2z12/1004000000002z28/14041z23/100400000000202z65/202z89/1z",
    "41/42z27/22008z1003/1z97/1z2933/2z518/1z229/2z2321/8z344/80000001z1211/4z22/8z28/1004",
    "000000002z28/1z588/1z38/10000"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0026 : QuadLayer := (.leaf (sunMask% ["4z7698/1z949/1z843/1z857/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0027 : QuadLayer := (.node layer2_1_part_0025 layer2_1_part_0026)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0028 : QuadLayer := (.node layer2_1_part_0024 layer2_1_part_0027)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0029 : QuadLayer := (.node layer2_1_part_0021 layer2_1_part_0028)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0030 : QuadLayer := (.node layer2_1_part_0014 layer2_1_part_0029)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0031 : QuadLayer := (.leaf (sunMask%
      ["2z2069/2z1315/1z482/1z716/8z927/4z79/1z2163/4z1354/1z1382/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0032 : QuadLayer := (.leaf (sunMask%
      ["2z275/2z609/2z56/8z1103/8z1592/1z275/1z1859/2z1874/4z206/1z2684/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0033 : QuadLayer := (.node layer2_1_part_0031 layer2_1_part_0032)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0034 : QuadLayer := (.leaf (sunMask%
    ["2z344/2z764/8z18/8z1103/8z1389/2z158/8z333/1z2609/2z898/2z2901/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0035 : QuadLayer := (.leaf (sunMask%
    ["2z2138/2z2034/4z1909/2z206/2z58/4z721/2z529/2z1517/2z1383/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0036 : QuadLayer := (.node layer2_1_part_0034 layer2_1_part_0035)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0037 : QuadLayer := (.node layer2_1_part_0033 layer2_1_part_0036)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0038 : QuadLayer := (.leaf (sunMask% [
    "4z76/1z137/8z18/8z68/8z317/4z298/1z176/10000004z336/2z279/44z29/2z168/2002z627/1z306/",
    "1z37/1z387/4z531/800000001z390/1z917/4z285/4008z14/8z316/4z442/800000001z307/4z584/2z",
    "409/1z218/1z424/2z858/8z133/1004z594/8z706/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0039 : QuadLayer := (.leaf (sunMask% [
    "2z21/1z275/1z2836/2z275/2z275/2z612/100000002z12/8z1938/8z1213/100000002z63/8z279/4z1",
    "51/8z599/8z1493/1z241/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0040 : QuadLayer := (.node layer2_1_part_0038 layer2_1_part_0039)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0041 : QuadLayer := (.leaf (sunMask% [
    "1z222/8z52/1z2116/8z275/8z711/10000000002z68/2z125/8z70/10000000002z207/2z1870/4z887/",
    "2z827/2z1163/2z1469/4z266/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0042 : QuadLayer := (.leaf (sunMask% [
    "1z49/2z18/1z117/1z26/4z206/4z324/4z236/2z329/800004z210/11z55/8z278/4z14/2z650/8z784/",
    "1z223/1z329/1z907/2z120/2z356/40000000002z322/2z118/1z53/1z259/82z13/8z310/2z954/2000",
    "00008z420/1z130/8z935/8z144/8z516/1z27/1z724/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0043 : QuadLayer := (.node layer2_1_part_0041 layer2_1_part_0042)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0044 : QuadLayer := (.node layer2_1_part_0040 layer2_1_part_0043)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0045 : QuadLayer := (.node layer2_1_part_0037 layer2_1_part_0044)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0046 : QuadLayer := (.leaf (sunMask%
      ["2z115/8z987/2z4393/4z3329/1z1070/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0047 : QuadLayer := (.leaf (sunMask% [
    "1z1064/4z873/4z93/400002z519/2z31/2z243/2z31/2z306/2z322/4z439/3z284/100000088z184/2z",
    "67/4z146/4z12/8z52/1z508/4z1077/3z913/8z68/8z550/1z68/1z263/8z425/8z138/8z283/1z53/1z",
    "155/8z283/4z102/8z215/2002z14/cz295/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0048 : QuadLayer := (.node layer2_1_part_0046 layer2_1_part_0047)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0049 : QuadLayer := (.leaf (sunMask% [
    "1z955/8z50/1000000008z113/800000084000001101z80/4z420/8z99/80000000004z308/88z46/4z10",
    "3/4z308/2z113/2z18/4z350/4z35/4z38/188002z21/8z18/8z161/4z139/1z109/4z25/12z105/8z73/",
    "4z225/4z117/8z373/8z31/4z61/2z32/4z58/4z19/2z137/2z409/8z59/2z2358/8z538/2z375/4z275/",
    "4z493/1z23/1z516/4z151/2z12/8z297/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0050 : QuadLayer := (.leaf (sunMask%
      ["4z13/2z26/2z96/4z40/2z1228/1z1438/8z1086/8z961/10008000000004z2612/2z393/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0051 : QuadLayer := (.node layer2_1_part_0049 layer2_1_part_0050)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0052 : QuadLayer := (.node layer2_1_part_0048 layer2_1_part_0051)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0053 : QuadLayer := (.leaf (sunMask%
    ["2z1103/2z69/1z1697/8z6208/4z817/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0054 : QuadLayer := (.leaf (sunMask% [
    "54z30/40000002000002z64/1z26/41z57/4z427/8z135/4z10/4z381/8z1267/101z39/1080000080000",
    "4z121/2z155/1z38/1z73/2z10/4z20/4z183/2z137/2z1070/200008z11/1z36/2z99/8z260/201z275/",
    "4z65/2z656/8z248/8z174/2z29/8z95/2z67/20000004z35/8z268/2z53/4z511/2z275/2z1215/2z206",
    "/2z224/8z26/4z782/2z429/4z21/8z90/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0055 : QuadLayer := (.node layer2_1_part_0053 layer2_1_part_0054)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0056 : QuadLayer := (.leaf (sunMask% [
    "1z1553/2z639/40001z35/2z408/40002z31/2z205/1z84/8z124/1z30/44z929/40001z316/9z344/800",
    "0001z200/8000001z152/4z317/2z68/2z673/8z681/1z137/1z207/1z305/4z1437/4z72/2z196/1z444",
    "/4z57/1z116/2z181/8z292/800000000104z33/8z78/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0057 : QuadLayer := (.leaf (sunMask%
      ["4z273/8008008z338/8000008z823/cz24/8z1060/8z975/4z2625/4z380/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0058 : QuadLayer := (.node layer2_1_part_0056 layer2_1_part_0057)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0059 : QuadLayer := (.node layer2_1_part_0055 layer2_1_part_0058)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0060 : QuadLayer := (.node layer2_1_part_0052 layer2_1_part_0059)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0061 : QuadLayer := (.node layer2_1_part_0045 layer2_1_part_0060)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0062 : QuadLayer := (.node layer2_1_part_0030 layer2_1_part_0061)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0063 : QuadLayer := (.leaf (sunMask%
      ["1z1939/2z116/202z47/8z366/6z62/1z623/2z49/8z849/4z2488/1z58/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0064 : QuadLayer := (.leaf (sunMask% [
    "4z706/8z2342/40004z343/1z743/4z137/4z205/4z227/1z365/4z693/2z68/2z481/2z105/41z343/41",
    "z223/88z412/88z205/1z152/200001z50/1z16/11z117/8z37/8z375/2z91/8z129/2z173/1z82/1z371",
    "/1z134/1z347/10400000008z27/2z288/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0065 : QuadLayer := (.node layer2_1_part_0063 layer2_1_part_0064)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0066 : QuadLayer := (.leaf (sunMask% [
    "8z13/4z35/2z45/1z55/51z10/88z12/1z34/4000000001z139/8z921/2z764/4z848/8z194/2z189/1z2",
    "20/8z357/8z134/8z610/8z207/10000000400000002z146/44z28/210001004z16/8z107/10000002z60",
    "/1z30/8z65/4z1012/2z235/801z197/4z78/4z838/1z84/8z10/4z44/1z16/4z145/2z137/2z159/8z46",
    "/1z42/2z137/2z1034/2z261/4z22/2z301/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0067 : QuadLayer := (.leaf (sunMask%
      ["8z1032/1z70/8z2580/8z4829/1z1208/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0068 : QuadLayer := (.node layer2_1_part_0066 layer2_1_part_0067)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0069 : QuadLayer := (.node layer2_1_part_0065 layer2_1_part_0068)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0070 : QuadLayer := (.leaf (sunMask%
      ["2z12/4z30/2z232/200010000000002z1931/2z531/2z1626/1z253/4z30/2z2178/8z43/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0071 : QuadLayer := (.leaf (sunMask% [
    "1z979/4z140/481z10/20401z82/4z54/100000004z45/1z10/8z50/8z719/4z111/1z98/8z540/8z874/",
    "2z316/8z1549/4z113/1z317/8z299/480004z17/2080000000002z131/1z40/2z39/1z17/4z33/2z205/",
    "8z137/8z62/88z34/8z52/4z65/4z57/9z82/4z153/8z283/8z53/4z93/1z119/8z148/4z51/1z103/4z6",
    "8/4z1034/4z535/2z33/2z94/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0072 : QuadLayer := (.node layer2_1_part_0070 layer2_1_part_0071)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0073 : QuadLayer := (.leaf (sunMask% [
    "1z1194/4z1338/1z68/1z222/2z554/8z187/2z68/2z1381/800004z477/800004z441/1z12/1z128/4z5",
    "28/4z64/2z190/800022z69/8z67/2z15/4z145/1z244/8z434/8z32/1z242/8z32/1z499/2z195/4z14/",
    "2z384/2z100/4z104/1z237/2z484/202z34/6z93/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0074 : QuadLayer := (.leaf (sunMask%
      ["8z112/8z1103/8z506/1z7156/4z955/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0075 : QuadLayer := (.node layer2_1_part_0073 layer2_1_part_0074)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0076 : QuadLayer := (.node layer2_1_part_0072 layer2_1_part_0075)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0077 : QuadLayer := (.node layer2_1_part_0069 layer2_1_part_0076)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0078 : QuadLayer := (.leaf (sunMask% [
    "8z67/1840000004z1255/4z1346/2z156/1z267/800000004z267/4z622/1z1255/8z57/2z2214/4z481/",
    "2z1307/4z68/4z60/800000004z13/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0079 : QuadLayer := (.leaf (sunMask% [
    "8z32/1z482/1z67/8z548/2z19/8z93/1z80/40000000001z111/1z23/2z145/1z36/5z23/2z294/2z178",
    "/44z577/4000000002z68/2z513/2z399/108z20/8z562/8z1205/4z363/4z949/1z23/2z1005/2000000",
    "1z1152/2z120/4z16/2z173/4z1113/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0080 : QuadLayer := (.node layer2_1_part_0078 layer2_1_part_0079)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0081 : QuadLayer := (.leaf (sunMask% [
    "1z81/8z192/2z69/1z496/4z14/1z129/4000008z51/1z43/8002z356/1z13/5z14/1z60/44z107/2z190",
    "5/8z42/1z335/2z427/4z14/1z1235/2z150/4z260/4z1165/84z13/4z435/8z68/800000001z888/8z58",
    "8/4z98/808z739/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0082 : QuadLayer := (.leaf (sunMask% [
    "3040000000004z56/2z2082/4z1366/4z1117/1z77/4z511/2z1117/4z363/1z81/8z177/2z11/4z2002/",
    "8z261/2z11/4z68/4z137/4z151/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0083 : QuadLayer := (.node layer2_1_part_0081 layer2_1_part_0082)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0084 : QuadLayer := (.node layer2_1_part_0080 layer2_1_part_0083)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0085 : QuadLayer := (.leaf (sunMask% [
    "1z33/110008z68/8z475/4z554/4z551/8z26/8z687/2z1704/8z47/8z428/100008z575/4z1688/2z124",
    "8/1z68/1z206/100008z21/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0086 : QuadLayer := (.leaf (sunMask% [
    "800000004z66/8z11/8z124/4z60/8z228/8z256/8010000041z130/4z15/8z128/4z275/1z174/2z277/",
    "8z98/1z786/2z238/800000004z440/8z485/4z186/8z1442/42z22/8z972/102z484/1002z65/1z2069/",
    "1z125/4z149/1z16/4z1108/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0087 : QuadLayer := (.node layer2_1_part_0085 layer2_1_part_0086)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0088 : QuadLayer := (.leaf (sunMask% [
    "2z289/4z26/2z94/12z76/101z66/1010401z273/1z125/2z12/4z284/8z127/4z275/4z148/2z787/8z2",
    "040/1z65/2001z1173/108z91/2z274/802z24/2z1217/4z362/2z145/101z1047/1z551/1z21/8z72/4z",
    "756/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0089 : QuadLayer := (.leaf (sunMask% [
    "2z57/400000000012001z623/1z840/4z1421/4z598/8z100/2z65/12z1831/4z95/4z697/4z1541/8z24",
    "6/12z136/1z137/1z95/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0090 : QuadLayer := (.node layer2_1_part_0088 layer2_1_part_0089)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0091 : QuadLayer := (.node layer2_1_part_0087 layer2_1_part_0090)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0092 : QuadLayer := (.node layer2_1_part_0084 layer2_1_part_0091)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0093 : QuadLayer := (.node layer2_1_part_0077 layer2_1_part_0092)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0094 : QuadLayer := (.leaf (sunMask% [
    "1z335/2z45/4z51/2z12/1z586/8000002z123/8z41/7z22/cz15/1z25/800002z312/8z479/8000002z1",
    "23/8z54/4z24/8z931/4z892/1z28/8000000004z253/8z552/8z20/8z591/1002z53/4z111/1z20/4z51",
    "/1z688/8z529/2z207/4z193/1z632/4z695/8z129/8z265/1z33/8z343/2z140/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0095 : QuadLayer := (.leaf (sunMask%
      ["8z502/201z46/4z2324/1z1959/2z1103/9z725/8z3487/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0096 : QuadLayer := (.node layer2_1_part_0094 layer2_1_part_0095)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0097 : QuadLayer := (.leaf (sunMask% [
    "1z781/2z234/8z124/1z987/4z76/40000001z417/8z530/2z227/8z79/2z36/2z556/4z46/4z175/8z19",
    "01/8z10/8z127/2z77/1z203/4z29/2z172/8z128/40003z34/4z305/4z205/88z242/1z278/8z785/4z1",
    "63/1z848/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0098 : QuadLayer := (.leaf (sunMask% [
    "2z496/1z413/1z1338/4z404/1z268/400000000210800000000040000000004z187/cz52/2104z12/c1z",
    "12/4z94/8cz11/2z15/4z1829/8z869/1z360/2z46/4z306/1z391/1z583/1z485/2z167/40201z43/4z8",
    "40/c1000000001000000004z78/1z39/41z10/1z125/41z12/4z76/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0099 : QuadLayer := (.node layer2_1_part_0097 layer2_1_part_0098)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0100 : QuadLayer := (.node layer2_1_part_0096 layer2_1_part_0099)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0101 : QuadLayer := (.leaf (sunMask% [
    "az275/2z197/2z1485/4z781/2z355/1z246/2z71/81z51/1z44/8z13/2z216/1z383/4002z42/2z342/8",
    "8z26/1z412/1z358/1z53/8z14/108z277/2z888/2z145/2z876/40820001z22/2z154/9z206/1z177/24",
    "z990/2z24/20004z76/8z66/8z377/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0102 : QuadLayer := (.leaf (sunMask% [
    "4z69/2z241/8001z102/8z1207/8z316/8z327/2z543/100000002z44/2z1673/1z10/8z264/2z206/2z8",
    "73/8z116/2z778/1z658/4z13/1z275/8z2160/8z294/2z22/8z235/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0103 : QuadLayer := (.node layer2_1_part_0101 layer2_1_part_0102)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0104 : QuadLayer := (.leaf (sunMask% [
    "8z1434/10000008z206/8z681/1z206/8z422/8z110/1z71/1z23/2z10/4z499/20024z24/1z26/8z251/",
    "808z413/200000084z334/8z614/2z263/1008z11/8z525/2z52/8z47/1z583/4z404/8z510/1z240/1z8",
    "63/4z145/8z25/1001z74/8z24/8z179/1z24/1z70/8z636/1z92/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0105 : QuadLayer := (.leaf (sunMask% [
    "4z979/8z39/8z127/4z28/1z265/2z82/8z687/4z555/8z18/8z302/2z130/2z2726/8z274/1z11/1z140",
    "/4z206/4z432/4z359/10008z16/8z1763/4z993/8z15/4z219/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0106 : QuadLayer := (.node layer2_1_part_0104 layer2_1_part_0105)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0107 : QuadLayer := (.node layer2_1_part_0103 layer2_1_part_0106)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0108 : QuadLayer := (.node layer2_1_part_0100 layer2_1_part_0107)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0109 : QuadLayer := (.leaf (sunMask% [
    "28z57/8z10/8z495/4z135/4z106/4z594/3z33/8040008z97/1z40/8z165/3z33/80020004z346/2z95/",
    "4z179/2z95/4z2112/1z220/8z14/4z32/3z29/1000000042z31/8z1281/8z56/4z414/82z138/4008z44",
    "8/802z441/10008z202/3z33/801z342/4z241/1z386/8z163/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0110 : QuadLayer := (.leaf (sunMask% [
    "4z335/22z38/28z417/1z73/4z58/10000002z28/1z791/2z166/2z19/2z117/2z38/1z651/6z41/2z371",
    "/4z547/1z415/2z135/20002z203/80008z11/1z86/2z407/2z252/1z249/2z85/201z517/8z151/1z23/",
    "2z87/4z187/2z208/1z831/2z64/1z758/8z204/2z137/2z22/1z114/2z69/4z205/2z137/2z563/4z56/",
    "2z39/2z192/2z363/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0111 : QuadLayer := (.node layer2_1_part_0109 layer2_1_part_0110)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0112 : QuadLayer := (.leaf (sunMask% [
    "100004z200/8000004z227/4z265/80000000002z1813/8z10/8z923/4z101/2z35/4z139/801z316/8z3",
    "48/9z14/1z109/2z71/100020042z515/1z2228/2z32/8z84/804z50/840000001z178/402z17/8400000",
    "01z202/4z79/1z443/400000008z289/1z176/2z31/8z206/8z580/8z39/840000001z332/1z154/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0113 : QuadLayer := (.leaf (sunMask% [
    "2z686/1008z63/1z206/200008z339/140008z19/2z521/2z269/41z79/2z35/4z131/4z93/1z46/6z33/",
    "4z263/1z184/8z460/2z642/4z560/4z168/8z58/2z78/8z315/4z738/2z41/2z492/1z360/1z19/1z226",
    "/1z508/2000200008z275/8z313/2z249/8z581/208z68/8z132/100008z174/4z31/8z137/8z93/8z181",
    "/8z485/1z129/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0114 : QuadLayer := (.node layer2_1_part_0112 layer2_1_part_0113)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0115 : QuadLayer := (.node layer2_1_part_0111 layer2_1_part_0114)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0116 : QuadLayer := (.leaf (sunMask% [
    "4z335/1z124/8z1184/1z805/8z13/2z13/18z137/2z137/8z674/1z32/1z327/2z1400/4z44/8z63/2z3",
    "3/2z239/10001z277/4z68/1z86/2z257/4z984/48z195/4z354/1z275/11z48/4z236/8z11/4z230/8z1",
    "631/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0117 : QuadLayer := (.leaf (sunMask% [
    "4z413/4z1358/1z148/4z416/8z252/1z2342/8z204/1z296/9z2000/8z383/a200000008000008000000",
    "1z76/480080000000021z29/10808z20/4044z10/1z123/4004z181/2z794/4z378/8z142/900000002z5",
    "1/108z22/4z114/80000001z15/4z12/8z94/80000008z21/44004z87/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0118 : QuadLayer := (.node layer2_1_part_0116 layer2_1_part_0117)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0119 : QuadLayer := (.leaf (sunMask% [
    "1z45/1z99/4z91/2z33/1z10/2z317/200008000020000000001z26/4004z38/800002z62/8z683/8z132",
    "0/4z682/4z109/1z786/4z35/8z224/2z97/1001z68/2z144/8z592/4z683/8z13/1z21/1z164/8z482/8",
    "008z288/1z10/2z317/800004z151/8z445/2z552/1z35/8z337/40004z286/1z673/1z195/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0120 : QuadLayer := (.leaf (sunMask%
    ["4z909/808001z2167/1z413/42z676/2z2337/8z2710/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0121 : QuadLayer := (.node layer2_1_part_0119 layer2_1_part_0120)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0122 : QuadLayer := (.node layer2_1_part_0118 layer2_1_part_0121)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0123 : QuadLayer := (.node layer2_1_part_0115 layer2_1_part_0122)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0124 : QuadLayer := (.node layer2_1_part_0108 layer2_1_part_0123)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0125 : QuadLayer := (.node layer2_1_part_0093 layer2_1_part_0124)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0126 : QuadLayer := (.node layer2_1_part_0062 layer2_1_part_0125)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0127 : QuadLayer := (.leaf (sunMask%
      ["1z980/2z3105/8z854/1z31/4z1515/8z136/4z1247/4z1856/8z760/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0128 : QuadLayer := (.leaf (sunMask% [
    "4z221/1z328/4z137/4z204/2z780/1z888/2z52/1z90/10cz22/4z133/4000000001z109/8z84/2z590/",
    "4z275/4z609/4z801/8z182/2z1010/1z291/4z1162/1z21/8z13/1z69/1z658/40084z13/84z35/8z10/",
    "2z57/1z1594/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0129 : QuadLayer := (.node layer2_1_part_0127 layer2_1_part_0128)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0130 : QuadLayer := (.leaf (sunMask% [
    "2z240/1000000001z514/2z201/2z10/4z157/4z10/1z924/1z1529/100001z476/224z345/4z99/4z310",
    "/4z91/az69/8z13/4z14/1z135/2z341/8z809/1z68/108z235/18z74/2z565/4z48/8z1588/400002z59",
    "/1z115/1z60/1z177/2z620/2z549/2z55/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0131 : QuadLayer := (.leaf (sunMask% [
    "1z1712/1z67/4z208/8z23/2z43/1z231/30002z433/2008z959/2z38/1z869/2z992/1z91/4z17/8z33/",
    "8z223/8z236/88z23/2z358/8008z26/1z321/28z46/4z903/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0132 : QuadLayer := (.node layer2_1_part_0130 layer2_1_part_0131)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0133 : QuadLayer := (.node layer2_1_part_0129 layer2_1_part_0132)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0134 : QuadLayer := (.leaf (sunMask% [
    "1z910/2z491/2z40/2z269/4z227/2z12/2z108/5z369/4z216/18z1924/2z13/8z192/2z95/8z155/6z1",
    "40/8z615/8z70/4z398/4z174/1z78/2000402z115/1z10/8z323/8z1389/8z18/20001z329/2z562/2z2",
    "89/8z34/48z120/2z173/2z291/8z299/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0135 : QuadLayer := (.leaf (sunMask% [
    "4z876/8z35/4z167/1z480/1z11/2z27/1z98/8z269/80000001z576/4z645/1z489/1z24/4z54/8z264/",
    "1200001z2340/800080000000004z525/4z217/100001z19/4z259/208z46/4z419/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0136 : QuadLayer := (.node layer2_1_part_0134 layer2_1_part_0135)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0137 : QuadLayer := (.leaf (sunMask%
    ["2z2161/4z1029/1z1855/8z82/4z1456/2z99/8z1830/8z461/4z1574/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0138 : QuadLayer := (.leaf (sunMask%
      [
    "1z762/1z81/4z119/1z137/1z245/4z558/1z784/8z69/2z109/2z260/8z14/20004z16/8z1018/2z648/",
    "1z1326/1z619/cz104/2z36/41z12/4z191/1z139/1z186/1z344/1z1106/2z15/1z117/4108z16/21z14",
    "/8z695/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0139 : QuadLayer := (.node layer2_1_part_0137 layer2_1_part_0138)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0140 : QuadLayer := (.node layer2_1_part_0136 layer2_1_part_0139)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0141 : QuadLayer := (.node layer2_1_part_0133 layer2_1_part_0140)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0142 : QuadLayer := (.leaf (sunMask% [
    "1z198/8z94/4z265/8z17/1z377/2z89/4z82/2z80/1z197/8z202/8z424/2z110/az373/2z36/4z100/2",
    "z563/4z19/1z1164/8z732/1z88/8z41/8z484/4z95/2z110/4z88/4z55/2z1394/2z275/2z205/1z508/",
    "8z35/1z335/2z247/8z275/8z344/8z430/8z367/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0143 : QuadLayer := (.leaf (sunMask% ["1z3231/4z899/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0144 : QuadLayer := (.node layer2_1_part_0142 layer2_1_part_0143)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0145 : QuadLayer := (.leaf (sunMask% [
    "4z433/100008z373/18z105/1z13/2z216/4z240/4z34/8z145/4z332/2z11/4z107/8z563/1z346/208z",
    "138/2z24/4z68/4000000001z31/2z50/8z275/8z691/1z1134/2z397/2z110/8z206/8z380/8z46/8z55",
    "/8z148/80000004z489/1z193/4z203/1z88/1z13/5z102/2a1z12/8401z136/1z764/2z10/4z1241/200",
    "000002z296/5z51/14z143/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0146 : QuadLayer := (.leaf (sunMask%
      ["22z34/2z535/2z110/8z44/2z1551/2z34/2z3887/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0147 : QuadLayer := (.node layer2_1_part_0145 layer2_1_part_0146)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0148 : QuadLayer := (.node layer2_1_part_0144 layer2_1_part_0147)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0149 : QuadLayer := (.leaf (sunMask% [
    "1z3798/8z206/8z412/2z414/8z2478/4000004z23/1z695/8z68/8z656/2z443/2z274/1z555/8000000",
    "000"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0150 : QuadLayer := (.leaf (sunMask% [
    "8z40/18z206/8000000008z43/4z23/1z68/1z364/1z274/8z248/8z477/2z33/4z295/8z22/4z1934/8z",
    "456/4z1752/1z1110/8z410/8z1009/4z110/2z478/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0151 : QuadLayer := (.node layer2_1_part_0149 layer2_1_part_0150)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0152 : QuadLayer := (.leaf (sunMask% [
    "2z733/2z340/8z192/8z718/10808z37/2z406/4z130/2z344/2z114/2z360/1z136/cz441/8z920/4z34",
    "5/1z329/2z439/a000001z13/1z341/2004z180/8z615/1z492/4z13/2z109/9102z10/4408z120/8z166",
    "9/2z16/4z689/4z37/8804z10/201z14/4z68/4z20/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0153 : QuadLayer := (.leaf (sunMask%
      ["2z968/21002z409/2z90/8z40/84z2322/4z27/2z761/1z3455/2z128/2z565/4z1454/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0154 : QuadLayer := (.node layer2_1_part_0152 layer2_1_part_0153)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0155 : QuadLayer := (.node layer2_1_part_0151 layer2_1_part_0154)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0156 : QuadLayer := (.node layer2_1_part_0148 layer2_1_part_0155)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0157 : QuadLayer := (.node layer2_1_part_0141 layer2_1_part_0156)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0158 : QuadLayer := (.leaf (sunMask%
      ["2z2454/4z284/1z360/1z1545/2z123/2z829/8z229/1z3336/4z1000/8z354/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0159 : QuadLayer := (.leaf (sunMask%
      ["4z814/1z36/cz26/4z456/2z3673/8z1826/2z302/24z26/1z179/4z96/1z694/8z1275/804z15/2z497/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0160 : QuadLayer := (.node layer2_1_part_0158 layer2_1_part_0159)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0161 : QuadLayer := (.leaf (sunMask% [
    "8z16/8z361/8z960/104z26/4z1053/4000200002z686/8z482/8z413/8z345/1z136/8z844/8z258/820",
    "2z479/80008z601/1z105/8z37/8z149/1z65/8z51/2z202/4z20/8z68/80028z11/18z120/8005z12/1z",
    "735/28z26/4z116/9z899/2z58/4z64/8z69/8001z27/4z116/8z73/8z15/8z158/200000001z18/88z12",
    "/2z106/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0162 : QuadLayer := (.leaf (sunMask%
      ["1z213/4z58/8z285/4z629/8z902/2z67/1z23/8z113/1z1099/2z2927/1z1064/2z1725/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0163 : QuadLayer := (.node layer2_1_part_0161 layer2_1_part_0162)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0164 : QuadLayer := (.node layer2_1_part_0160 layer2_1_part_0163)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0165 : QuadLayer := (.leaf (sunMask%
      ["cz291/1z2798/2z3567/1z29/8z171/21z38/1z123/1z139/8z238/1z1295/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0166 : QuadLayer := (.leaf (sunMask%
      ["6z43/2z226/8z73/4z474/8z743/2008000008z3552/8z48/4z480/2z2257/8z347/8z2010/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0167 : QuadLayer := (.node layer2_1_part_0165 layer2_1_part_0166)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0168 : QuadLayer := (.leaf (sunMask% ["1z4373/4z20/8z2583/4z89/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0169 : QuadLayer := (.leaf (sunMask% [
    "42z204/8z70/2z113/9000004z62/1000004z746/8z718/4z2101/8z85/28z188/80000410088z68/8z63",
    "1/2z27/100000008z242/1z1790/8z274/48z110/21002z275/2z452/42z24/20002z729/2z31/az433/a",
    "008z11/8z12/40000000008z76/2z11/8z95/608z28/802z156/4z62/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0170 : QuadLayer := (.node layer2_1_part_0168 layer2_1_part_0169)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0171 : QuadLayer := (.node layer2_1_part_0167 layer2_1_part_0170)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0172 : QuadLayer := (.node layer2_1_part_0164 layer2_1_part_0171)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0173 : QuadLayer := (.leaf (sunMask% [
    "4z162/2z126/4z480/4z495/2z814/1z207/2z491/1z344/1z517/1z34/4z1933/8z1523/202z116/1400",
    "00008z10/2z118/1z78/1z267/2z16/2z532/1z1286/1z39/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0174 : QuadLayer := (.leaf (sunMask% [
    "2z72/8z1100/8z40/2z143/2z71/4z164/8z921/8z90/40001z59/200008z84/400001z113/4z52/2z18/",
    "40000000001z53/20004c00000001z311/4z551/4z571/4z324/4z68/4z87/84z367/2z23/az46/2z266/",
    "1z77/2z650/5z29/2z34/2z776/4z468/4z372/1z107/8z70/4z135/8z16/8z357/4z26/4z358/4z193/1",
    "z213/4z24/4z62/2z914/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0175 : QuadLayer := (.node layer2_1_part_0173 layer2_1_part_0174)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0176 : QuadLayer := (.leaf (sunMask% [
    "4z385/8z284/8z416/2z639/4z85/1z21/4z282/4004z28/2z447/4z1540/2z329/208z135/4z991/802z",
    "19/1z344/1z100/8z778/4z256/2z35/1z137/1z100/az13/8z626/4z392/28z543/4z1072/2z21/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0177 : QuadLayer := (.leaf (sunMask% [
    "1z781/4z342/2z1538/2z10/2z540/8z1152/46z25/2z248/4z26/30004z237/4z15/2z127/8z803/4z68",
    "/4z24/4z26/2z1112/4z283/4z1393/8z42/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0178 : QuadLayer := (.node layer2_1_part_0176 layer2_1_part_0177)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0179 : QuadLayer := (.node layer2_1_part_0175 layer2_1_part_0178)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0180 : QuadLayer := (.leaf (sunMask%
      ["4z1720/2z5245/8z71/8z344/8z65/8z1175/8z266/24z434/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0181 : QuadLayer := (.leaf (sunMask% [
    "1z1389/4z661/1z301/2z58/1z106/2z41/4200001000000001z11/2z879/2z130/cz851/4z46/8000001",
    "z1016/1z11/41z58/1z14/2z254/4z155/1z3123/6z1026/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0182 : QuadLayer := (.node layer2_1_part_0180 layer2_1_part_0181)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0183 : QuadLayer := (.leaf (sunMask%
      ["1z3896/4z1013/1z1756/8z1076/2z1596/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0184 : QuadLayer := (.leaf (sunMask%
      ["4z482/4z1434/8z1871/4z2000/4z2359/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0185 : QuadLayer := (.node layer2_1_part_0183 layer2_1_part_0184)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0186 : QuadLayer := (.node layer2_1_part_0182 layer2_1_part_0185)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0187 : QuadLayer := (.node layer2_1_part_0179 layer2_1_part_0186)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0188 : QuadLayer := (.node layer2_1_part_0172 layer2_1_part_0187)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0189 : QuadLayer := (.node layer2_1_part_0157 layer2_1_part_0188)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0190 : QuadLayer := (.leaf (sunMask% [
    "8z216/8z30/2z179/4z335/2z962/2z827/2z11/4z23/1z51/4z278/41z11/2z193/4z67/108000001000",
    "002z131/8z11/2z206/2z437/2z43/8z263/4z95/2z25/4z37/1z37/1z11/1040000201z138/2z376/1z2",
    "4/8z80/2z174/2z1314/2z135/2z204/5z18/2z325/44z48/1z352/2z1936/28z68/11z183/2z620/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0191 : QuadLayer := (.leaf (sunMask% [
    "1z87/2z540/1z79/2z230/401z22/4z284/8z97/1z36/4z1164/2001z10/4z90/4z102/40000000001z33",
    "7/508z277/4z683/4z342/108z13/4z73/2z130/1z1367/8z482/8z379/8z42/1000002z478/4z113/400",
    "00001z65/2z146/8z61/12000208z164/8z1214/2z68/8z12/28z70/4z146/1z901/1z59/4z10/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0192 : QuadLayer := (.node layer2_1_part_0190 layer2_1_part_0191)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0193 : QuadLayer := (.leaf (sunMask% [
    "1z272/8001z390/3z22/4z19/84z44/900002z310/8z141/1z475/2z802/8z447/2z275/2z483/18z23/1",
    "z389/8z89/10004z180/1z508/1z880/1z540/202z34/2z102/8z1568/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0194 : QuadLayer := (.leaf (sunMask% [
    "88000000021z127/8z138/4z152/2z177/8z11/20d040000168az11/8000050482z67/1z36/2040000000",
    "2z68/20000001z61/6z18/4z49/2000000001z888/2z554/2z305/2z24/6040102z284/8z98/4z43/2z49",
    "/8z42/4001z29/8z105/5z136/4z153/4z10/800000002z172/4z25/8002z142/2z141/1z611/28z13/2z",
    "590/1z605/4z344/4z1028/1z643/1z206/1z293/8z170/44z10/8z230/4z303/2z158/10000000002040",
    "0000002z50/1z17/2z20/2z37/20001020002z68/6z18/4z325/2z120/8z23/1z218/4z13/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0195 : QuadLayer := (.node layer2_1_part_0193 layer2_1_part_0194)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0196 : QuadLayer := (.node layer2_1_part_0192 layer2_1_part_0195)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0197 : QuadLayer := (.leaf (sunMask% [
    "2z277/1z1007/4z421/8z712/80040008z738/1z1039/40000000002z10/8z610/1z68/1z264/2z296/2z",
    "538/2z172/8z24/2000000002z575/4z208/4z26/1z1050/2z580/2z833/4z81/8z644/1z168/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0198 : QuadLayer := (.leaf (sunMask%
      ["8z15/2z270/401z176/8z303/8z3725/2z13/cz156/1z3169/8z386/41z26/8z68/8z345/2z1585/8000"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0199 : QuadLayer := (.node layer2_1_part_0197 layer2_1_part_0198)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0200 : QuadLayer := (.leaf (sunMask%
    ["4z224/8z112/1z1947/8z689/8z1862/8z67/81z2289/4z1644/1z1638/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0201 : QuadLayer := (.leaf (sunMask% [
    "4z344/4z1234/2z1602/4z836/6000000004z499/1z464/1z180/4z224/800000001z20/8z34/88z13/8z",
    "740/2z714/8z70/2z1940/8z535/1z442/4z316/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0202 : QuadLayer := (.node layer2_1_part_0200 layer2_1_part_0201)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0203 : QuadLayer := (.node layer2_1_part_0199 layer2_1_part_0202)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0204 : QuadLayer := (.node layer2_1_part_0196 layer2_1_part_0203)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0205 : QuadLayer := (.leaf (sunMask% [
    "1z307/8z845/28z1375/8z210/1z412/8z473/81000000009z30/2z96/8z932/1z67/2z344/2z229/8z25",
    "7/1z17/8z70/2z353/8z285/2z23/200000004z433/2z296/2z156/1z252/4z673/2z276/4z659/2z32/1",
    "4z102/2z79/84z15/8z113/2z307/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0206 : QuadLayer := (.leaf (sunMask% [
    "1z12/8z127/8z3259/2z363/8z13/1z13/4z1045/4z97/2z315/4z236/a000000002z11/1z15/8z346/8z",
    "37/2z996/cz348/8z830/1z345/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0207 : QuadLayer := (.node layer2_1_part_0205 layer2_1_part_0206)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0208 : QuadLayer := (.leaf (sunMask% [
    "8z17/1z568/1z327/1z722/2z246/1z232/4z66/1z67/2z35/21z27/808z81/208z38/8z67/4z79/80004",
    "z347/8z32/4z142/400008z1074/4z185/2z1588/8z551/8z136/4z1140/4z584/8z1158/2z833/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0209 : QuadLayer := (.leaf (sunMask% [
    "8z15/6z136/1z25/2z43/21z34/4z13/4z227/4z100/20600081810000004000000002040000001312z11",
    "/8000000112z83/6z37/101z13/2000000801000az32/2z35/602z30/2z34/8400021z34/1z14/1z543/4",
    "z208/1z1967/8z16/2z206/2z343/8z815/8z344/8000220000001z14/4z88/8z50/8z77/2z57/4z450/4",
    "z17/21004z271/2z73/1z310/80000000004000280002z60/8z277/4z2010/4z228/40000002z37/20200",
    "0002z60/400000002z35/4z22/2z31/1z354/1z52/4z146/1z145/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0210 : QuadLayer := (.node layer2_1_part_0208 layer2_1_part_0209)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0211 : QuadLayer := (.node layer2_1_part_0207 layer2_1_part_0210)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0212 : QuadLayer := (.leaf (sunMask% [
    "8z3266/8z775/4z265/8z125/8z1100/1z162/1z527/2z51/8z10/4z42/8z99/4z224/8z54/200000001z",
    "141/108004z47/6000200000001z40/2z107/1z396/4z16/1z94/1z515/2z129/4z137/4z13/4z137/4z5",
    "4/4z547/80024001z11/8z133/2z57/4001z11/8z12/1z182/4z214/8z56/4001000000008008z203/8z2",
    "5/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0213 : QuadLayer := (.leaf (sunMask% [
    "8z153/1z3953/1z47/2z20/1z57/c4z498/8z51/8010000001z1710/2z268/10002z277/8z221/8z318/1",
    "z85/8z919/2z1034/4z46/8z93/8z475/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0214 : QuadLayer := (.node layer2_1_part_0212 layer2_1_part_0213)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0215 : QuadLayer := (.leaf (sunMask% [
    "14z33/8z141/4z68/4z443/2z176/4z1002/4z642/1z289/4z24/2z1380/4z119/408z16/4z1169/4z246",
    "/8z205/1z759/8z21/1200001z178/8z351/8z1095/1z849/8z162/4z275/4z616/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0216 : QuadLayer := (.leaf (sunMask% [
    "8z981/1z498/11z41/az336/1z347/8z13/4z294/8z49/4z604/4z539/20000001z830/1z68/1z68/8z27",
    "63/2z172/8z1640/804z42/1z232/4z754/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0217 : QuadLayer := (.node layer2_1_part_0215 layer2_1_part_0216)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0218 : QuadLayer := (.node layer2_1_part_0214 layer2_1_part_0217)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0219 : QuadLayer := (.node layer2_1_part_0211 layer2_1_part_0218)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0220 : QuadLayer := (.node layer2_1_part_0204 layer2_1_part_0219)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0221 : QuadLayer := (.leaf (sunMask% [
    "8002000002z27/4z25/1z209/2z557/4z930/20000008z620/8z217/8001z13/4z137/5z382/404z53/2z",
    "1601/4z39/1z458/4z44/14z68/4z1284/1z274/804z95/2z467/1z216/1z176/2z33/4z32/804z516/2z",
    "30/40003z33/1z801/8z127/4z35/2z103/5z33/2z51/1z66/1z571/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0222 : QuadLayer := (.leaf (sunMask%
      ["4z2658/4z138/8z2134/2z583/8z425/2z2484/4z983/2z46/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0223 : QuadLayer := (.node layer2_1_part_0221 layer2_1_part_0222)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0224 : QuadLayer := (.leaf (sunMask%
      ["8z754/1z878/8z811/2z1182/2z128/8z750/1z3200/1z2521/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0225 : QuadLayer := (.leaf (sunMask% [
    "1z1064/4z13/1z162/1z41/2z277/1z681/4z250/4z97/2z24/8z2294/8z65/4z1507/2z989/2z816/4z1",
    "030/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0226 : QuadLayer := (.node layer2_1_part_0224 layer2_1_part_0225)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0227 : QuadLayer := (.node layer2_1_part_0223 layer2_1_part_0226)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0228 : QuadLayer := (.leaf (sunMask% [
    "2z11/8z19/80000002z131/8z155/4z401/2z32/28z46/4z1433/4z126/8z32/8z1106/4z461/1z251/2z",
    "49/2z41/2z105/18z308/4z36/1z517/4z1305/2z90/4z55/1z104/2z607/2z188/2z19/8z46/4z21/1z6",
    "31/4z139/4z1504/1z329/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0229 : QuadLayer := (.leaf (sunMask% [
    "4z1388/1z300/4z373/24z13/1z1299/810002z583/4z260/2z540/1z10/2z1448/2z1668/2z461/2z989",
    "/2z133/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0230 : QuadLayer := (.node layer2_1_part_0228 layer2_1_part_0229)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0231 : QuadLayer := (.leaf (sunMask% [
    "4z316/8z186/8z334/1z176/4z21/8z32/1002000000001z33/2z305/2z32/4z481/4z82/8z588/8z329/",
    "8z964/8z30/8z34/4z556/2z342/1z919/2z113/1z317/802z72/1z547/2z621/8z271/8z76/8z169/8z1",
    "143/4z15/200000002z22/2z180/4z182/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0232 : QuadLayer := (.leaf (sunMask%
      ["4z548/2z36/4z1304/8z317/8z1076/4z458/1z422/4z314/2z23/4z2443/1z47/4z20/1z620/1z145/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0233 : QuadLayer := (.node layer2_1_part_0231 layer2_1_part_0232)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0234 : QuadLayer := (.node layer2_1_part_0230 layer2_1_part_0233)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0235 : QuadLayer := (.node layer2_1_part_0227 layer2_1_part_0234)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0236 : QuadLayer := (.leaf (sunMask%
      ["1z1806/21z66/8z4044/1z21/8z46/1z791/1z204/2001z34/1z644/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0237 : QuadLayer := (.leaf (sunMask% [
    "4z17/8z20/8z26/1z296/4z137/8z924/4z477/8z194/8z68/4z385/2z786/111z1166/1z14/1z322/802",
    "z19/1z716/1008z135/2008021z34/18z24/40010800108z42/4z777/1z72/2z135/800138z45/20"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0238 : QuadLayer := (.node layer2_1_part_0236 layer2_1_part_0237)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0239 : QuadLayer := (.leaf (sunMask% [
    "4z66/104z1775/2z191/6z10/1z1108/8z205/8z69/8z60/8z2146/8z321/1z1193/1z135/20008z13/21",
    "08z31/2z10/10000"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0240 : QuadLayer := (.leaf (sunMask%
      ["1z286/8z1122/1z2417/201000008z151/100004z378/c00001z438/1z393/1000008z4882/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0241 : QuadLayer := (.node layer2_1_part_0239 layer2_1_part_0240)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0242 : QuadLayer := (.node layer2_1_part_0238 layer2_1_part_0241)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0243 : QuadLayer := (.leaf (sunMask%
      ["8z45/400000008z1833/8z3994/4z16/2z137/2z358/1z675/208z30/2z564/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0244 : QuadLayer := (.leaf (sunMask% [
    "8z313/210000000002z204/1z231/2z172/4000000001z821/100001z63/1z3800/1z204/2z1205/1z171",
    "/204110002z25/1z13/20000"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0245 : QuadLayer := (.node layer2_1_part_0243 layer2_1_part_0244)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0246 : QuadLayer := (.leaf (sunMask% [
    "2z499/1z2281/2002000000002z218/2z326/4z143/2z316/8z26/4z317/804z25/2z237/4z173/1z71/2",
    "z315/2z12/40000000001z1440/1z18/2z28/8010400208z38/8z16/40000010008008z23/104z480/1z3",
    "9/4z117/4008z14/100002080000004z35/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0247 : QuadLayer := (.leaf (sunMask%
      ["4z934/4z183/4z770/88z18/8z79/4000000002z276/142z4481/2z235/88z2802/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0248 : QuadLayer := (.node layer2_1_part_0246 layer2_1_part_0247)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0249 : QuadLayer := (.node layer2_1_part_0245 layer2_1_part_0248)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0250 : QuadLayer := (.node layer2_1_part_0242 layer2_1_part_0249)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0251 : QuadLayer := (.node layer2_1_part_0235 layer2_1_part_0250)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0252 : QuadLayer := (.node layer2_1_part_0220 layer2_1_part_0251)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0253 : QuadLayer := (.node layer2_1_part_0189 layer2_1_part_0252)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0254 : QuadLayer := (.node layer2_1_part_0126 layer2_1_part_0253)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0255 : QuadLayer := (.leaf (sunMask% [
    "8z572/8z371/1000000000a00002z13/8z174/2z426/2z68/2z18/8z10/2z185/4z749/200002z14/8000",
    "000001z39/2z18/800000001z370/2z846/1z478/2z1177/2z429/2z79/4z2791/1400002z29/208z510/",
    "14z48/4000000004z36/4z129/4z68/4z598/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0256 : QuadLayer := (.leaf (sunMask% [
    "4z137/4z344/4z140/4z44/2z275/2z2009/2z252/4z395/28z13/4z417/8z302/18z39/4z116/1z814/4",
    "z2103/1z123/1z1028/2z71/8z16/1z189/8z606/2z458/2z472/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0257 : QuadLayer := (.node layer2_1_part_0255 layer2_1_part_0256)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0258 : QuadLayer := (.leaf (sunMask% [
    "8z1689/4z545/1z39/2002082001z18/41z17/4z96/2001z19/10008z1146/a2z24/1z111/804z53/8z34",
    "/1z21/8z115/10008z179/3001z19/1z184/804z112/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0259 : QuadLayer := (.leaf (sunMask% [
    "2z344/4z654/2z215/11z32/1z40/8z68/8z2964/2z326/2z88/8z66/408z579/1z60/4z68/4z617/4z14",
    "/2z997/1z418/8z19/4z48/2z226/1z197/8z920/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0260 : QuadLayer := (.node layer2_1_part_0258 layer2_1_part_0259)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0261 : QuadLayer := (.node layer2_1_part_0257 layer2_1_part_0260)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0262 : QuadLayer := (.leaf (sunMask% [
    "4z188/100000000490000008z428/4z46/9z68/1z90/1z315/1z606/8z993/1z945/2z138/1z828/4z10/",
    "9z39/1z18/20000000041z244/1z1630/2z1162/1z1260/4z25/8z19/1100002z97/2200800000004z192",
    "/4z450/2z68/2z559/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0263 : QuadLayer := (.leaf (sunMask% [
    "4z2220/4z1463/2z135/202210088z27/40000001z96/301z31/4z1826/8z21/401000000001z117/2z19",
    "/1z503/40008z12/2z137/3z148/2z19/1z175/201z31/402z78/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0264 : QuadLayer := (.node layer2_1_part_0262 layer2_1_part_0263)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0265 : QuadLayer := (.leaf (sunMask% [
    "1z137/1z137/1z16/1z137/2z206/2z278/8001z27/2z37/8z304/4z2131/8z523/2z69/1z713/2040000",
    "0002z468/8z861/1z1050/8z135/2z34/2z275/2z264/4z668/2z547/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0266 : QuadLayer := (.leaf (sunMask% [
    "2z166/1z3034/2z72/8z10/4z57/8z684/8z65/40100008z69/8z68/8z730/104z2523/2z46/4z73/1z68",
    "/1z415/8z480/1008z180/2z223/4z273/8z735/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0267 : QuadLayer := (.node layer2_1_part_0265 layer2_1_part_0266)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0268 : QuadLayer := (.node layer2_1_part_0264 layer2_1_part_0267)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0269 : QuadLayer := (.node layer2_1_part_0261 layer2_1_part_0268)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0270 : QuadLayer := (.leaf (sunMask%
      ["1z28/4z841/1z1073/4z749/8z1865/8z50/2z1475/2z1050/2z475/2z2698/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0271 : QuadLayer := (.leaf (sunMask%
      ["1z137/1z3395/8z2481/201z31/4z106/4z134/2z171/4z2069/4z433/2z222/4z259/201z68/1z58/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0272 : QuadLayer := (.node layer2_1_part_0270 layer2_1_part_0271)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0273 : QuadLayer := (.leaf (sunMask% [
    "1z690/8z235/81z26/1z337/100000002z85/2z740/140000000001z822/1z73/1z471/1z319/8z145/2z",
    "11/2z58/1z58/1z20/4z466/208z959/4z34/1z92/8z178/2z31/8z375/600020000001z413/8z135/8z3",
    "8/4z255/4z384/1z708/2z113/1z191/2z107/600008z14/80002z360/8z988/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0274 : QuadLayer := (.leaf (sunMask%
      ["4z2026/8z3820/1z773/2z3544/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0275 : QuadLayer := (.node layer2_1_part_0273 layer2_1_part_0274)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0276 : QuadLayer := (.node layer2_1_part_0272 layer2_1_part_0275)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0277 : QuadLayer := (.leaf (sunMask%
      ["8z61/8z33/4z949/8z716/2z90/4z934/8z828/8z1081/4z2737/4z2000/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0278 : QuadLayer := (.leaf (sunMask% [
    "408z10/4z36/8z551/1z30/4z40/1z557/1z936/8z108/8z20/8z116/1z187/2z40/4z392/2z14/8z179/",
    "1z23/4z49/4z315/8z13/1z142/8z349/12000000004z1083/210000000006z131/4z359/4z265/1z423/",
    "4z1843/8z100/1z46/8z246/2z77/1z114/8z171/1z345/248z45/200008z967/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0279 : QuadLayer := (.node layer2_1_part_0277 layer2_1_part_0278)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0280 : QuadLayer := (.leaf (sunMask%
      ["8z137/8z260/1z5807/2001z19/1z85/1z51/1z114/2z1241/2z160/8z260/4z63/8z19/8z255/8z43/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0281 : QuadLayer := (.leaf (sunMask%
    ["4z2479/1z787/8z3711/2z2302/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0282 : QuadLayer := (.node layer2_1_part_0280 layer2_1_part_0281)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0283 : QuadLayer := (.node layer2_1_part_0279 layer2_1_part_0282)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0284 : QuadLayer := (.node layer2_1_part_0276 layer2_1_part_0283)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0285 : QuadLayer := (.node layer2_1_part_0269 layer2_1_part_0284)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0286 : QuadLayer := (.leaf (sunMask% [
    "1z300/20004z62/402z154/8z110/2z165/4z27/8z161/2z631/2z33/8z469/4z376/8z1660/4z65/2z44",
    "0/2z120/1z1794/1z299/4z167/2z284/8z1443/4z90/4z57/8z130/1z687/3000000000"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0287 : QuadLayer := (.leaf (sunMask% [
    "1z2065/1z1019/1z2121/8z25/2z43/8801z20/1z119/1z847/1z687/8z590/400008z68/4z137/4z671/",
    "2z362/4z583/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0288 : QuadLayer := (.node layer2_1_part_0286 layer2_1_part_0287)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0289 : QuadLayer := (.leaf (sunMask% [
    "1z24/1z387/8z42/4z2435/4z1753/1z84/1z1492/2004z20/2z73/22000000800000002z872/1z1073/3",
    "z27/4z946/8z87/2z446/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0290 : QuadLayer := (.leaf (sunMask% [
    "2z68/2z1091/8z924/2z2139/4z1768/12z23/4800000902z342/1z244/4z924/1z71/1z73/4z36/1z106",
    "1/100004z660/2z32/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0291 : QuadLayer := (.node layer2_1_part_0289 layer2_1_part_0290)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0292 : QuadLayer := (.node layer2_1_part_0288 layer2_1_part_0291)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0293 : QuadLayer := (.leaf (sunMask%
      ["1z362/1z19/10008z116/4z2148/8z748/8z135/4z499/2z111/1z2197/1z772/4z1359/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0294 : QuadLayer := (.leaf (sunMask% [
    "1z1036/2z11/42z433/2z35/204z10/2z1711/2z11/42z619/1z115/1z35/4004z24/8008001z100/1z33",
    "/8z3158/8z221/8z243/4z338/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0295 : QuadLayer := (.node layer2_1_part_0293 layer2_1_part_0294)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0296 : QuadLayer := (.leaf (sunMask%
      ["2z1348/4z1755/2z691/2z547/8z1052/1z352/241z147/8z161/4z2099/8z1364/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0297 : QuadLayer := (.leaf (sunMask%
      [
    "2z88/904z24/104z17/2z229/84z1097/8z740/901z66/901z1170/10108z21/2z923/4z315/4z1205/80",
    "0000"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0298 : QuadLayer := (.node layer2_1_part_0296 layer2_1_part_0297)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0299 : QuadLayer := (.node layer2_1_part_0295 layer2_1_part_0298)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0300 : QuadLayer := (.node layer2_1_part_0292 layer2_1_part_0299)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0301 : QuadLayer := (.leaf (sunMask% [
    "4z162/2z192/1z27/8z65/4z689/400000200000008z106/4z350/2z775/11z619/1z495/2z137/2z256/",
    "404z218/4z146/4z146/4z388/2z68/2z420/1z293/2z242/1z816/2z203/1z183/4z470/2z11/1z457/1",
    "z402/4z42/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0302 : QuadLayer := (.leaf (sunMask% [
    "1z171/2z175/8z21/1z235/1z137/10002000000001z21/2z420/2z137/2z544/az13/2z1343/1z1553/2",
    "z192/8z620/8z213/2z1025/2z60/4z768/8000000010000004z23/400008z384/8z20/8z558/4z319/20",
    "0104z13/208z410/2z393/4z93/8z41/2z36/8z224/2z17/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0303 : QuadLayer := (.node layer2_1_part_0301 layer2_1_part_0302)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0304 : QuadLayer := (.leaf (sunMask% [
    "8z1532/8z17/2z247/1z475/1z1040/2z49/8z181/2z32/2z101/8z137/1z324/8z254/8z258/2z68/2z6",
    "6/8z738/8z376/4z28/1z482/1z89/4z328/200000008z33/8z387/4z528/8z275/201z69/1z144/8z531",
    "/2z485/8z276/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0305 : QuadLayer := (.leaf (sunMask% [
    "4z137/4z825/1008000000004z332/1z180/1z311/10002z273/45z35/2z68/2z90/4z704/24z120/808z",
    "11/1z925/2z94/4z1036/8z147/1z151/1z388/1z687/1z692/8z1680/1z243/8z500/8z185/3z27/6z25",
    "/1z240/4z51/8z211/1z42/4000000000"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0306 : QuadLayer := (.node layer2_1_part_0304 layer2_1_part_0305)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0307 : QuadLayer := (.node layer2_1_part_0303 layer2_1_part_0306)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0308 : QuadLayer := (.leaf (sunMask% [
    "1z25/2z1197/24z972/8z499/2z366/1z1880/10008001z31/8z175/108z40/4z1376/8z2206/8z151/4z",
    "180/10400000002z915/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0309 : QuadLayer := (.leaf (sunMask% [
    "1z1107/8z137/8z588/2z1267/4z1202/2z204/10300401802z273/8z2164/8z799/4z137/408z278/4z4",
    "10/8z728/8z292/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0310 : QuadLayer := (.node layer2_1_part_0308 layer2_1_part_0309)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0311 : QuadLayer := (.leaf (sunMask% [
    "41z293/4z48/1z319/8z981/1z276/9z109/8z27/1z630/2z439/8z618/8z2030/1z690/8z108/4z111/1",
    "z12/4z246/2z65/2z432/2z261/4z831/8z202/2z63/401z1313/10001z309/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0312 : QuadLayer := (.leaf (sunMask% [
    "8z3351/8z764/10001z64/2z21/804z21/2z241/2z741/2z2132/2z522/4z319/1z31/2z311/1z64/4z20",
    "6/4z344/4z891/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0313 : QuadLayer := (.node layer2_1_part_0311 layer2_1_part_0312)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0314 : QuadLayer := (.node layer2_1_part_0310 layer2_1_part_0313)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0315 : QuadLayer := (.node layer2_1_part_0307 layer2_1_part_0314)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0316 : QuadLayer := (.node layer2_1_part_0300 layer2_1_part_0315)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0317 : QuadLayer := (.node layer2_1_part_0285 layer2_1_part_0316)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0318 : QuadLayer := (.leaf (sunMask% [
    "4z177/1z49/2z106/4z272/840000000002z41/1z42/2z162/21z18/8z1084/4z202/2z135/2z394/8z39",
    "1/1002z29/4z1828/800004z195/10205000028z27/11z161/8z62/4z65/1z1030/8z250/20001z30/8z1",
    "31/1z189/2z657/1z484/8z208/2z68/8z1099/4z340/1z52/1z216/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0319 : QuadLayer := (.leaf (sunMask% [
    "42z449/2z32/2z132/21z431/1z341/1z2001/8z142/40000004z156/2z143/8z1272/100000208200002",
    "001z120/100040000804z38/800000002z21/4z109/2000000004z604/20400000000102z781/2z205/2z",
    "1299/1c0000400200002z824/4z33/2z211/8z513/2z258/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0320 : QuadLayer := (.node layer2_1_part_0318 layer2_1_part_0319)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0321 : QuadLayer := (.leaf (sunMask% [
    "1z549/4z26/1z206/1z3254/1z51/4z431/8z89/1z1823/1z275/4z618/28z551/1z467/8z536/2z325/1",
    "z744/1z216/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0322 : QuadLayer := (.leaf (sunMask% [
    "2z73/1082z22/2z11/8z406/210000004z169/8z35/8z1696/1z1000/2z153/8z52/2z84/8z68/8z2973/",
    "8z196/20000000008z417/2z458/8z1376/2z222/4z35/201z244/8z61/8z68/80080008z11/1z237/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0323 : QuadLayer := (.node layer2_1_part_0321 layer2_1_part_0322)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0324 : QuadLayer := (.node layer2_1_part_0320 layer2_1_part_0323)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0325 : QuadLayer := (.leaf (sunMask% [
    "1z686/1z206/1z10/2z199/4z348/8001z940/1z1458/8z16/2z258/8z1096/1z158/8z1989/4z343/8z1",
    "047/8z195/1z244/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0326 : QuadLayer := (.leaf (sunMask% [
    "4801z29/8z10/4z215/2z567/4001z219/84z12/1z1037/8z579/4z1903/4z30/1z175/4z1775/8z375/1",
    "z279/8z64/1z72/8z68/8z340/1z543/4000000408z813/6z16/8z16/4z103/4z85/8z17/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0327 : QuadLayer := (.node layer2_1_part_0325 layer2_1_part_0326)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0328 : QuadLayer := (.leaf (sunMask% [
    "2z389/8z298/1z191/1z154/8z305/4z146/4z12/1z58/4z147/1z23/14000004z175/4z1454/8z167/4z",
    "1207/9z37/8z136/4z32/9z273/4z205/1z835/4z56/102z24/8z40/4z48/8z71/480000000224z28/200",
    "04000000002z313/1z205/2z1497/8z224/1z505/4z462/1z31/2z212/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0329 : QuadLayer := (.leaf (sunMask% [
    "2z356/2z702/9z206/1z27/8z466/4z12/1z2389/101z22/22z1136/1z197/4z915/1004z21/401z17/4z",
    "10/2z39/1z44/18z49/1420001z295/8z13/8z716/20000004z134/4z265/1z37/8z55/1z24/1z44/18z5",
    "1/6804z241/4z1335/4z219/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0330 : QuadLayer := (.node layer2_1_part_0328 layer2_1_part_0329)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0331 : QuadLayer := (.node layer2_1_part_0327 layer2_1_part_0330)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0332 : QuadLayer := (.node layer2_1_part_0324 layer2_1_part_0331)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0333 : QuadLayer := (.leaf (sunMask% [
    "8z857/4z97/1z157/4z15/810044000000004z32/2001z21/8z385/4z24/82000cz26/1z49/1z404/4z44",
    "1/8z1292/2z503/8z48/6z374/2z628/4z131/402z199/2z26/8010044z16/1z164/2z1172/4z1745/1z2",
    "4/2z72/8z136/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0334 : QuadLayer := (.leaf (sunMask% [
    "1z1319/42z30/2z727/28z41/4z1870/2z2157/4z41/2z370/200004z56/8z21/4z1277/2z1438/8z1043",
    "/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0335 : QuadLayer := (.node layer2_1_part_0333 layer2_1_part_0334)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0336 : QuadLayer := (.leaf (sunMask% [
    "801z2208/4z58/4z66/4000000008z275/c0000000910044z115/2z555/401z896/8z396/1z16/8z3589/",
    "1z207/8z134/8z26/4z1531/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0337 : QuadLayer := (.leaf (sunMask%
      ["az44/2z727/8z30/2z65/5z470/4z4087/1z783/4z65/1z353/4z32/5z78/4z551/4z2411/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0338 : QuadLayer := (.node layer2_1_part_0336 layer2_1_part_0337)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0339 : QuadLayer := (.node layer2_1_part_0335 layer2_1_part_0338)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0340 : QuadLayer := (.leaf (sunMask% [
    "2z275/2z275/2z584/2z69/4z29/4000000001z237/4z511/8z1172/100002z1164/4z68/40000000002z",
    "912/2z17/4z674/4z323/2z1935/4z263/4z639/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0341 : QuadLayer := (.leaf (sunMask% [
    "2z230/1z184/200000004z3928/2z1925/2z100/8z1484/4z12/8001804000800000001z244/4z137/4z3",
    "3/4z379/4004z27/1004z1051/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0342 : QuadLayer := (.node layer2_1_part_0340 layer2_1_part_0341)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0343 : QuadLayer := (.leaf (sunMask% [
    "20008z206/2z344/8z161/1z13/2z237/az38/8000002z19/20008z37/2z472/8z40/8z926/4z234/8z40",
    "/4z47/4z281/1z318/1z28/4z1295/8z173/8z12/2z46/4z273/204z258/4z151/4z275/4z595/1004z57",
    "/8z78/4z35/8z400/4z424/2z306/8z35/4z863/88z596/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0344 : QuadLayer := (.leaf (sunMask% [
    "804z169/2z28/8000008z592/4z1130/2z3098/1z317/4z447/8z326/1z17/8z11/8z333/1z288/4z262/",
    "2z539/2z424/8z995/8z1164/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0345 : QuadLayer := (.node layer2_1_part_0343 layer2_1_part_0344)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0346 : QuadLayer := (.node layer2_1_part_0342 layer2_1_part_0345)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0347 : QuadLayer := (.node layer2_1_part_0339 layer2_1_part_0346)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0348 : QuadLayer := (.node layer2_1_part_0332 layer2_1_part_0347)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0349 : QuadLayer := (.leaf (sunMask%
      ["1z148/2z47/4008z69/8z484/8z133/2z2139/2z651/4z314/4z1087/8z2465/2z62/4z258/2z761/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0350 : QuadLayer := (.leaf (sunMask% [
    "1z1703/41z21/12000001z38/4z344/4z22/11z1819/1z409/4z53/8z745/2z130/8z287/1z285/4z322/",
    "808z241/8z13/8z344/8z137/8z627/4z88/8z179/9z26/8z14/8z15/2z40/10000004z31/8z11/1z288/",
    "4z339/1z738/8z32/1z79/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0351 : QuadLayer := (.node layer2_1_part_0349 layer2_1_part_0350)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0352 : QuadLayer := (.leaf (sunMask%
    ["2z1156/4z1867/4z3188/2z2270/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0353 : QuadLayer := (.leaf (sunMask%
    ["1z515/4z2694/1z413/1z2069/1z2377/1z313/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0354 : QuadLayer := (.node layer2_1_part_0352 layer2_1_part_0353)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0355 : QuadLayer := (.node layer2_1_part_0351 layer2_1_part_0354)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0356 : QuadLayer := (.leaf (sunMask%
    ["9z1271/4z2189/4z261/11z3273/1z1247/4z587/8z942/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0357 : QuadLayer := (.leaf (sunMask% [
    "4z403/1z196/1z50/4z44/402z39/2z168/1z451/1200008z88/80001z50/8z344/8z67/2z57/4z34/1z3",
    "79/800004z88/4z63/208z938/8z185/8z123/44z28/4z139/1z119/8z20/8z240/14z30/108800008z20",
    "6/4z10/4z57/4z77/1z33/82z24/4z206/4z73/4z88/2z482/2z68/2z102/4z1031/2z525/4z344/4z287",
    "/2z470/41z37/4z68/200008z339/2z408/8z346/8z77/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0358 : QuadLayer := (.node layer2_1_part_0356 layer2_1_part_0357)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0359 : QuadLayer := (.leaf (sunMask% [
    "2z1875/1z122/400004z10/8z366/4z477/2z85/c0000001z717/20080001z23/8z1475/4z61/1z278/40",
    "0dz58/1z770/8z425/4z334/2z37/1z152/8z180/1z58/2z370/1z206/1z222/2z1026/4z267/1z344/1z",
    "155/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0360 : QuadLayer := (.leaf (sunMask% [
    "902z68/2z177/4z28/80000000002z12/4z127/2z138/4z190/8102z3020/4z623/4z657/2z406/2z26/1",
    "08z750/cz29/1z1728/4z780/4z168/4z224/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0361 : QuadLayer := (.node layer2_1_part_0359 layer2_1_part_0360)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0362 : QuadLayer := (.node layer2_1_part_0358 layer2_1_part_0361)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0363 : QuadLayer := (.node layer2_1_part_0355 layer2_1_part_0362)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0364 : QuadLayer := (.leaf (sunMask% [
    "8z482/8z68/8z922/104z40/2z439/104z354/8z332/1z42/8z2378/1z1131/1z174/2002z502/4000000",
    "02z862/104z247/8z2175/4z251/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0365 : QuadLayer := (.leaf (sunMask% [
    "184z1179/1z33/8z12/2z11/2z69/4z282/2z51/1z395/12z1067/2z15/2z143/8z115/28002z97/1z366",
    "/1z29/20400001z12/20004z84/2z226/4z137/4z331/2z119/808z815/8z206/8z447/4z176/1z401/1z",
    "24/1z57/2z34/401z43/1z401/20400000000018000000001042z447/8000000000202z22/2z43/4z718/",
    "4z688/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0366 : QuadLayer := (.node layer2_1_part_0364 layer2_1_part_0365)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0367 : QuadLayer := (.leaf (sunMask% [
    "8804z1465/1000002z308/2z18/4z60/1z201/8z795/2z158/4z861/1z49/1z81/1z143/1z269/82z37/1",
    "01000000004000001884z51/1z823/2z202/1z515/2z145/1z45/4z147/20000000008z103/2z68/2z176",
    "/140000000020002z271/2z58/2z407/8z576/2z107/8z32/4z25/2000010008z21/2z94/2z635/201z22",
    "/2z22/2z22/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0368 : QuadLayer := (.leaf (sunMask% [
    "18z725/1z12/4060000008z115/1004z11/4z68/2z204/40420000084z206/4z1783/4z575/8z322/4z64",
    "/38002z23/62z32/18000a001400000004z259/8001z348/3000000001z20/1z116/1z119/84z424/4z83",
    "5/4z58/40020000004z118/100010002z79/4z618/8040000000001z492/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0369 : QuadLayer := (.node layer2_1_part_0367 layer2_1_part_0368)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0370 : QuadLayer := (.node layer2_1_part_0366 layer2_1_part_0369)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0371 : QuadLayer := (.leaf (sunMask% [
    "2z13/8z119/204z549/200001z877/8z249/4z459/4002z16/8012z344/2z183/4z16/884z14/4z376/2z",
    "205/2z171/1z187/8z535/8z154/2z189/8004z13/8z1224/2z174/2z168/2202002z200/20200404z31/",
    "8z1617/2z2190/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0372 : QuadLayer := (.leaf (sunMask% [
    "8002z13/8z13/2z169/4z344/40420004z31/2z753/2z1815/2z149/4z332/2z573/88z44/8z138/48z11",
    "7/2z18/2z19/4004z67/8z1286/8z206/8z275/8z415/2z618/8z275/8z278/2z14/2z48/20004z1101/8",
    "z1176/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0373 : QuadLayer := (.node layer2_1_part_0371 layer2_1_part_0372)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0374 : QuadLayer := (.leaf (sunMask% [
    "2z52/800080000000004z68/2z40/4z179/8z65/2z305/1z23/20002z68/2z610/4z858/1z325/4z154/8",
    "4z188/610000000c200000084001z15/8z1754/2z68/2z1508/4000000cz70/1z608/1000000028040000",
    "01z81/1z272/4z882/1z914/8402z595/3z672/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0375 : QuadLayer := (.leaf (sunMask% [
    "2z27/4z17/2z160/2z413/2z1673/2z1820/4z40/4z51/2z13/8z234/a08z159/8z279/4z1119/8z163/2",
    "z245/8z469/2z1697/8z759/2z971/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0376 : QuadLayer := (.node layer2_1_part_0374 layer2_1_part_0375)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0377 : QuadLayer := (.node layer2_1_part_0373 layer2_1_part_0376)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0378 : QuadLayer := (.node layer2_1_part_0370 layer2_1_part_0377)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0379 : QuadLayer := (.node layer2_1_part_0363 layer2_1_part_0378)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0380 : QuadLayer := (.node layer2_1_part_0348 layer2_1_part_0379)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0381 : QuadLayer := (.node layer2_1_part_0317 layer2_1_part_0380)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0382 : QuadLayer := (.leaf (sunMask% [
    "2z23/2z482/2z13/1z94/4z316/2z114/2z60/1z105/2z315/2z206/2z364/1z370/4z572/8z3945/6z92",
    "/3z24/1z69/1z156/2z68/2z13/5z808/4z376/200001z270/2z228/2z69/1z137/1z490/2z238/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0383 : QuadLayer := (.leaf (sunMask% [
    "204z40/201z506/4z23/48z17/1z907/4z275/4z1472/8z820/4z45/4z504/8800002z27/80000000001z",
    "208/1z28/2z689/2z306/1z144/1z1695/18z124/1z80/2z1213/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0384 : QuadLayer := (.node layer2_1_part_0382 layer2_1_part_0383)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0385 : QuadLayer := (.leaf (sunMask% [
    "1z365/200000001z12/2z218/2z227/4z296/2z278/8z513/2z186/10084z274/8z20/1z2572/4z949/9z",
    "39/8z188/1z322/1z540/4z588/10018z13/84z1211/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0386 : QuadLayer := (.leaf (sunMask% [
    "4z26/4z101/2z148/8z475/40000408z57/4z35/4z112/8z1224/2z14/2z89/8z19/az27/2z414/1z58/2",
    "z148/2z15/4z213/204z551/4z929/2z105/1z40/2z912/2z192/28z17/1z187/88z16/8z12/4z55/2z31",
    "2/2z32/104z13/2z53/1z103/az30/201z479/8z68/4z600/2z86/14z19/1z18/4z311/4z651/2002z13/",
    "88z14/108008z201/80000"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0387 : QuadLayer := (.node layer2_1_part_0385 layer2_1_part_0386)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0388 : QuadLayer := (.node layer2_1_part_0384 layer2_1_part_0387)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0389 : QuadLayer := (.leaf (sunMask% [
    "4z314/8z98/4z36/4000000001z181/2100200000004z132/4z40/4z52/8z159/8z38/4z206/4z442/cz1",
    "34/10008z269/4z381/1z31/4z45/1z227/184z32/4z41/4z62/4z232/4z318/4z137/4z183/1z91/4z80",
    "0/2z485/4z1998/1z189/2z296/2000000004z31/4z490/2z41/4z757/2z139/az434/1z172/10az616/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0390 : QuadLayer := (.leaf (sunMask% [
    "801z125/42z335/2000000020000000008z75/1z281/2z161/1z1723/8z623/4z198/2z26/18z11/2z27/",
    "2008000000002z100/4201z368/18000000002z31/4z1053/1z137/1z359/4z1088/1000000004z727/2z",
    "154/8z85/2z272/8z42/1z211/2z158/8z440/8z67/cz14/4z407/1z293/4z212/2z133/8000000001z28",
    "5/1z187/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0391 : QuadLayer := (.node layer2_1_part_0389 layer2_1_part_0390)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0392 : QuadLayer := (.leaf (sunMask% [
    "8z65/8008z162/8008z451/8z44/2z85/88z33/4z131/1z281/4z67/408000004000002z295/4z35/4z12",
    "5/4z331/8z68/1z298/1z165/2z59/8z107/2z322/8z34/4z68/4z413/4z102/1z1688/4z278/1z100/2z",
    "1208/4z136/44000008000001z263/4z104/8z135/8z172/4z137/4z552/8z202/8z96/80000000001z29",
    "/2z596/4000000002z591/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0393 : QuadLayer := (.leaf (sunMask% [
    "80000008z1168/1000804z62/4z380/1z35/1z94/1z379/4z549/88002z12/2z143/8z45/8z361/4z129/",
    "4z13/2z137/2z117/8000000004z14/1z76/1z109/400004z275/4z1114/2z1539/8z551/8z326/4z497/",
    "24z25/2z275/2028000000004z374/8z351/2z42/8z20/1z333/8z104/28000000001z266/4z308/4z202",
    "/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0394 : QuadLayer := (.node layer2_1_part_0392 layer2_1_part_0393)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0395 : QuadLayer := (.node layer2_1_part_0391 layer2_1_part_0394)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0396 : QuadLayer := (.node layer2_1_part_0388 layer2_1_part_0395)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0397 : QuadLayer := (.leaf (sunMask% [
    "1004z41/4z91/4z321/2z368/1084000000002z20/8z11/2z23/104z963/1004000000002z60/1z515/80",
    "100008z199/80300008z1261/2z2244/4z282/100008z207/2z132/2z2167/1008z394/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0398 : QuadLayer := (.leaf (sunMask%
      ["1z2703/8z2697/1z748/1z32/28z1285/4z548/2z1697/8z836/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0399 : QuadLayer := (.node layer2_1_part_0397 layer2_1_part_0398)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0400 : QuadLayer := (.leaf (sunMask% [
    "2z255/4z144/1z25/8z16/2z475/20000002z107/21z11/az11/200002z1528/5z34/1z240/5z211/2z91",
    "/2z2600/4z672/1z1337/1z161/az16/2z217/5z31/4001z2147/8z13/2z72/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0401 : QuadLayer := (.leaf (sunMask%
      ["2z2265/2z769/1z254/4000000008z21/8z213/4z27/4z5299/1z1648/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0402 : QuadLayer := (.node layer2_1_part_0400 layer2_1_part_0401)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0403 : QuadLayer := (.node layer2_1_part_0399 layer2_1_part_0402)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0404 : QuadLayer := (.leaf (sunMask% [
    "4z796/2z54/8001z1706/8z39/1z203/1z22/4z162/8z802/4z518/4z476/8z2542/4z276/2z101/4z397",
    "/1z33/8z17/1z84/41z314/4z1202/3z15/4z17/8z27/2z554/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0405 : QuadLayer := (.leaf (sunMask% [
    "4z68/1z70/8z173/1z306/4z54/4z82/1z67/14z37/1z1126/1z16/1z84/8z17/2z94/1z38/4z192/9z15",
    "/2z300/10000000002000200000001z40/8z19/1z33/8z99/2z11/1z721/8z136/4z457/8z16/1z778/4z",
    "268/1z80/404z16/1z196/20200000001z672/1z553/8z1152/8z26/2z61/8z119/2z405/8z213/1z760/",
    "22z138/28z130/4z69/2z15/404z16/101z22/1z69/8z144/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0406 : QuadLayer := (.node layer2_1_part_0404 layer2_1_part_0405)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0407 : QuadLayer := (.leaf (sunMask% [
    "1z50/1z147/8z134/8z485/8z206/8z52/8z22/2z847/8z26/2z21/2z192/4z13/2z483/1z186/24z36/1",
    "z96/az21/2z137/2z2087/4z79/4z2198/4z1098/4z87/10002z31/1z68/1z156/2z979/1z234/8z254/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0408 : QuadLayer := (.leaf (sunMask% [
    "400000040400000002z226/4001z31/4z24/8z3529/1z36/400044000000001z453/1z46/1z827/1z105/",
    "4z25/4z585/2z654/4z45/4z658/8z137/8z883/1000004z1210/2z154/2z417/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0409 : QuadLayer := (.node layer2_1_part_0407 layer2_1_part_0408)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0410 : QuadLayer := (.node layer2_1_part_0406 layer2_1_part_0409)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0411 : QuadLayer := (.node layer2_1_part_0403 layer2_1_part_0410)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0412 : QuadLayer := (.node layer2_1_part_0396 layer2_1_part_0411)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0413 : QuadLayer := (.leaf (sunMask% [
    "2z177/4z283/4102z41/2z44/8z115/2206z30/1z29/4z38/8z141/1z30/1z36/2z1965/2z669/2803000",
    "082z198/11z11/8z82/102z38/28z141/4002004z111/8z24/4z257/8z16/1z294/1z912/1000000008z1",
    "7/1z72/2z273/2z1462/8z25/41z110/81002z24/2z24/8z52/1z32/2z137/1z1135/1z34/81z24/1z40/",
    "1z69/11z24/1z30/4z362/2z203/2z239/az15/1z175/80001z41/8z139/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0414 : QuadLayer := (.leaf (sunMask% [
    "8z1520/2z645/2z91/8z1561/2z190/1z918/1z17/402z18/4z30/8z16/2z986/10404z202/1z156/2z12",
    "40/1z25/8z68/8z119/1z1673/800000004z808/8z85/2z38/1z60/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0415 : QuadLayer := (.node layer2_1_part_0413 layer2_1_part_0414)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0416 : QuadLayer := (.leaf (sunMask% [
    "1z128/2z413/2z92/8z183/4z573/8z32/2z453/8z220/4z463/2z458/1z422/1z137/1z705/2z77/8z72",
    "4/1z568/2z51/2z3047/4z11/2005z26/8z23/1z935/22z273/4402z18/4z80/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0417 : QuadLayer := (.leaf (sunMask%
      ["4z392/8z1162/2z68/2z597/8z19/2z1070/1z2171/1z2486/1z1344/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0418 : QuadLayer := (.node layer2_1_part_0416 layer2_1_part_0417)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0419 : QuadLayer := (.node layer2_1_part_0415 layer2_1_part_0418)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0420 : QuadLayer := (.leaf (sunMask% [
    "4z386/8z15/1z319/1z132/1z848/4z52/1z133/804z2160/8z1737/4z183/8z414/4z206/4z433/4z127",
    "/2z506/2z137/2z896/200040000000208z30/200000008z936/80020004z11/1z242/8z30/8z85/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0421 : QuadLayer := (.leaf (sunMask%
    ["2z417/8z2013/1z2091/4z14/4z326/4z2771/2z68/2z1446/2z1320/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0422 : QuadLayer := (.node layer2_1_part_0420 layer2_1_part_0421)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0423 : QuadLayer := (.leaf (sunMask% [
    "8z1139/az23/4z26/4z67/4z361/8z118/4z160/400100001z38/4200001z111/2z17/8z124/2z106/2z1",
    "56/2z14/2z167/5z27/2000c001z126/40480000000002z19/4z83/4z50/8004z13/2z106/1z133/2z305",
    "8/2z917/4z154/40000000005z208/1z543/8001008z20/2z88/5z17/4z39/80001z65/8z10/8z16/8z36",
    "8/2z209/1z174/1z13/24z18/4z120/1z608/8z20/900000002z361/4z24/24z73/8010000008z85/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0424 : QuadLayer := (.leaf (sunMask% [
    "4z262/4z612/8z1898/8z16/2z51/8z233/2z1190/18z22/4z420/4z61/4z1782/80020044z77/88z785/",
    "1z666/2z442/2z98/8001z1506/2z80/2z124/2z169/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0425 : QuadLayer := (.node layer2_1_part_0423 layer2_1_part_0424)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0426 : QuadLayer := (.node layer2_1_part_0422 layer2_1_part_0425)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0427 : QuadLayer := (.node layer2_1_part_0419 layer2_1_part_0426)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0428 : QuadLayer := (.leaf (sunMask%
      ["2004z413/4z1755/8z3866/4z518/8z148/1z432/8z30/4z241/2z451/1z1715/4z521/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0429 : QuadLayer := (.leaf (sunMask% [
    "18001z1706/1z681/4z356/1z2050/4z431/12z10/1z275/1z732/8z43/1z231/81z341/8z66/c0008z76",
    "0/1z1851/4z521/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0430 : QuadLayer := (.node layer2_1_part_0428 layer2_1_part_0429)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0431 : QuadLayer := (.leaf (sunMask%
      ["4z580/1z2385/8z1341/4z1162/2z502/8z2838/1z1700/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0432 : QuadLayer := (.leaf (sunMask% [
    "az11/2z256/400000001z198/44z794/14z19/1z310/8z803/4z24/4z181/41z22/2z734/4z24/2z181/4",
    "z196/2004z17/1z195/8z275/4z206/4z618/1040004z202/5z218/8z235/4z98/1z129/108z11/8z592/",
    "1z357/4z13/8000005z15/8z605/1z1090/8z19/408z114/5z24/4z886/11000000008z34/2z106/4z96/",
    "2z117/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0433 : QuadLayer := (.node layer2_1_part_0431 layer2_1_part_0432)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0434 : QuadLayer := (.node layer2_1_part_0430 layer2_1_part_0433)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0435 : QuadLayer := (.leaf (sunMask% [
    "2z211/8z23/4z22/202z210/40000008z31/2z207/2808000000101z14/4000000008z589/4z985/1z68/",
    "1z344/1z165/4z73/4z1171/4z918/8z14/1z239/2z82/4z21/1z92/8z29/1z221/1z352/2z45/8z360/2",
    "z993/2z671/8z458/1z90/1z438/4z1065/8z173/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0436 : QuadLayer := (.leaf (sunMask% [
    "44z30/1z186/20000008z17/4z170/1z275/4z137/1z12/2z30/1z256/8z10/4z205/8z200/4z246/4z13",
    "7/4z442/1z68/1z759/4z52/204z12/1z58/8002z13/4z413/4z465/8z16/4z51/810000000010000004z",
    "69/4z136/4z117/4z19/4z183/2z24/8z52/2z129/2z67/22260089z11/1000ez10/100008z695/2z92/1",
    "00400000000800010000044000000004z1168/2801z486/2z401/4z1004/20000001004z19/4z93/80100",
    "0004z18/1z890/200004004z342/81z109/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0437 : QuadLayer := (.node layer2_1_part_0435 layer2_1_part_0436)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0438 : QuadLayer := (.leaf (sunMask% [
    "4z145/2z449/4z45/8z22/4z24/4z20/88z16/8z315/12z205/1z138/4z379/8z36/8z53/4z152/4z137/",
    "2z133/1z620/1z211/4z205/1z572/1z209/2z1390/402z96/1z3541/1z217/4z45/8z344/4z16/4z225/",
    "4z25/2z372/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0439 : QuadLayer := (.leaf (sunMask% [
    "2800001z13/28z18/8z187/8z225/3z770/840a000000100000000210300000489c000000800000000c00",
    "0000020003z40/8z65/a0804z94/4z71/4z26/8z221/4z28/40028z27/140048z27/1z19/1z143/4z10/2",
    "z19/8z109/4z876/48z103/1z18/102z521/1z277/8009021z13/22z11/8z35/2z37/6z60/4z167/20900",
    "000004z18/1z11/4z16/2z188/1z131/8z132/2z615/2z56/1z415/8z1221/1z1042/8z885/8z13/4z244",
    "/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0440 : QuadLayer := (.node layer2_1_part_0438 layer2_1_part_0439)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0441 : QuadLayer := (.node layer2_1_part_0437 layer2_1_part_0440)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0442 : QuadLayer := (.node layer2_1_part_0434 layer2_1_part_0441)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0443 : QuadLayer := (.node layer2_1_part_0427 layer2_1_part_0442)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0444 : QuadLayer := (.node layer2_1_part_0412 layer2_1_part_0443)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0445 : QuadLayer := (.leaf (sunMask% [
    "40000108z521/4z30/2z1768/2008000484z175/1z278/8z340/8z898/2z1299/4z157/4z280/4z76/4z1",
    "060/1z2030/4z746/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0446 : QuadLayer := (.leaf (sunMask%
      ["4z46/8z543/4z240/4z725/1z206/1z2679/1z4387/1z440/4z189/2z122/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0447 : QuadLayer := (.node layer2_1_part_0445 layer2_1_part_0446)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0448 : QuadLayer := (.leaf (sunMask% [
    "404z67/2z708/48800000040002000008z167/4z17/10008z29/1z4359/cz25/2z387/4z531/2z2091/1z",
    "480/4z187/2z872/8z502/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0449 : QuadLayer := (.leaf (sunMask% [
    "4z12/8z400/8z1705/1z213/1z921/4z728/1z30/4z396/2z198/1z441/2z20/8z185/2z60/4z141/1z24",
    "/8z818/4z2057/2z60/4z174/1z1487/8z65/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0450 : QuadLayer := (.node layer2_1_part_0448 layer2_1_part_0449)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0451 : QuadLayer := (.node layer2_1_part_0447 layer2_1_part_0450)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0452 : QuadLayer := (.leaf (sunMask% [
    "2z473/2z314/1z694/2z260/1z1068/2z2806/4z46/8z252/1z112/80002z24/2z275/2z425/8z27/1400",
    "8z1152/2z68/2z382/4z475/4z111/1z107/4z1016/2z57/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0453 : QuadLayer := (.leaf (sunMask% [
    "1z1514/8z18/2z36/2z842/2z203/2z1432/1z1480/1z128/1z203/14z39/42z111/2z26/2z275/2z358/",
    "8z1565/2001z792/8z613/8z541/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0454 : QuadLayer := (.node layer2_1_part_0452 layer2_1_part_0453)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0455 : QuadLayer := (.leaf (sunMask% [
    "2z41/1z128/8z36/9z151/2z570/8z367/2z114/5000008z270/8z1638/c0004z36/2z68/2z506/4z63/4",
    "000001z119/800000000201z10/40000000100000002z21/28002z52/4z317/2z77/1000001z21/8z910/",
    "8z207/104z25/2z441/2z803/8z57/2z1008/4z24/4z30/1z382/4008001z442/2z1040/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0456 : QuadLayer := (.leaf (sunMask% [
    "2z202/20002z597/1z316/800000004z336/8z1315/1z22/2z77/40000001z29/9z21/12000002z147/84",
    "z26/1z17/1z50/1z171/4z245/8z551/8z198/102z24/8000001z139/2z151/8z228/2z24/cz11/2z31/1",
    "z804/1z25/21z14/8z194/404z18/8z150/2z30/8108000002z12/8z773/8000400001z46/4z74/4001z8",
    "2/8z54/4z376/8z593/2000008008z54/1z486/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0457 : QuadLayer := (.node layer2_1_part_0455 layer2_1_part_0456)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0458 : QuadLayer := (.node layer2_1_part_0454 layer2_1_part_0457)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0459 : QuadLayer := (.node layer2_1_part_0451 layer2_1_part_0458)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0460 : QuadLayer := (.leaf (sunMask%
      ["4z31/1000000002z186/8z7992/1z1465/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0461 : QuadLayer := (.leaf (sunMask% [
    "2z369/2z48/2z899/1z761/4z13/4z192/2z19/2z117/4z10/40000001z1612/8z2333/8z965/8z283/2z",
    "98/8002z11/1z12/2z1631/1000008z46/1z700/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0462 : QuadLayer := (.node layer2_1_part_0460 layer2_1_part_0461)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0463 : QuadLayer := (.leaf (sunMask% [
    "11z18/8z440/1z346/4z141/8z759/4z326/1z1456/1z72/4z202/1z341/2z109/1z61/20000001008z12",
    "/3z133/8z49/2z144/8z508/4z759/9z826/1z1008/1z172/4z48/8z636/1z150/2z56/2z176/8z267/8z",
    "613/800000004z414/1z14/2z14/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0464 : QuadLayer := (.leaf (sunMask% [
    "4z380/2z33/20000001z57/4z108/8z39/1z64/4z31/2z33/4z275/1024z12/8z88/4z24/40002z506/2z",
    "102/400008z1798/1000004z54/8z14/1000002z57/29z209/4z12/10000004z496/4z344/4z30/4z454/",
    "4z57/4z1186/8z67/1z11/100000004000002z22/4z68/40008z108/100040404z18/8z156/8z139/4z19",
    "/200000003z27/4z170/200000002z42/1z408/2001z16/4006z391/4002z916/4z187/1z264/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0465 : QuadLayer := (.node layer2_1_part_0463 layer2_1_part_0464)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0466 : QuadLayer := (.node layer2_1_part_0462 layer2_1_part_0465)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0467 : QuadLayer := (.leaf (sunMask% [
    "1z36/4z203/8z137/1z835/1z49/2z1797/8z1118/40000000001z524/200000002z755/2z1366/1z1395",
    "/2z125/4z216/8z750/2z325/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0468 : QuadLayer := (.leaf (sunMask% [
    "1z15/4z883/4z12/4z181/2z24/4z887/4000000004z1066/20008z33/18z798/8z75/4z12/800000001z",
    "32/12z33/4z81/8008z223/210001z29/2z12/42z73/1z50/4z30/2004z34/4z169/2z19/8z48/2042000",
    "000100002040000000080000000002d100000000010400804400804z61/4z274/2z211/1z232/2z21/4z2",
    "37/4z48/2z208/8z221/2z20/82z21/6z12/84z270/4z1384/4z188/8z219/4z262/2z16/2z742/4z256/",
    "2z18/48z16/2z373/1z24/2z15/400000"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0469 : QuadLayer := (.node layer2_1_part_0467 layer2_1_part_0468)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0470 : QuadLayer := (.leaf (sunMask% [
    "8z413/8z201/1z758/1z1448/1z551/1z42/2z25/1z17/8z101/4z61/2z159/1z42/1z162/40000002z81",
    "/2z298/8z481/4z622/1z344/1z14/1z13/1z183/2z53/8z26/2z109/2z33/4000000008z26/8z41/1z34",
    "5/8z232/8z344/8z40/4z323/2z57/1z1025/8z689/2z80/2z20/800001z123/2z249/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0471 : QuadLayer := (.leaf (sunMask% [
    "4z277/1z603/1z485/1z565/4z485/2z136/8z59/2z187/8z27/8z1014/8z44/2z175/4z1560/2z75/4z9",
    "81/4z1458/4z2240/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0472 : QuadLayer := (.node layer2_1_part_0470 layer2_1_part_0471)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0473 : QuadLayer := (.node layer2_1_part_0469 layer2_1_part_0472)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0474 : QuadLayer := (.node layer2_1_part_0466 layer2_1_part_0473)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0475 : QuadLayer := (.node layer2_1_part_0459 layer2_1_part_0474)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0476 : QuadLayer := (.leaf (sunMask% [
    "1z12/2z75/8z513/8z783/10000004z57/4z206/400100008z276/1z266/4z1229/8z482/8z1435/4z68/",
    "10008z974/8z1883/1z992/1z1248/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0477 : QuadLayer := (.leaf (sunMask% [
    "1z228/400008z30/4z175/8z11/1z121/1z141/8z356/1z760/2z558/1z1271/4z776/8z2552/8z11/1z1",
    "39/4z204/1z49/2z1880/8z131/1000001z340/4z649/4z119/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0478 : QuadLayer := (.node layer2_1_part_0476 layer2_1_part_0477)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0479 : QuadLayer := (.leaf (sunMask% [
    "1z67/148z486/4z268/4008000001z1538/4z34/4z137/d0008010004z610/40008z761/8z628/2z1410/",
    "1z22/4z144/8z1786/40008z2513/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0480 : QuadLayer := (.leaf (sunMask% [
    "6008z35/241000000004z261/200841z66/a41100000004z108/8z29/4z164/2z202/4z92/4z1100/1z13",
    "04/2z624/4z1246/8z824/1z496/51z67/41000000004z2015/2z42/841z116/4z366/1z259/1z14/8z18",
    "3/4z77/1z373/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0481 : QuadLayer := (.node layer2_1_part_0479 layer2_1_part_0480)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0482 : QuadLayer := (.node layer2_1_part_0478 layer2_1_part_0481)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0483 : QuadLayer := (.leaf (sunMask% [
    "4000000008z13/2z651/1z61/8000400001000000000280000002z15/8z32/1z19/2z72/8z273/8001z17",
    "/200002z312/2z36/18z232/1z64/2z125/4z28/81z128/1z905/1z85/8z2443/2z823/4z642/2z175/2z",
    "99/2z23/4z28/4z891/4z53/8z1270/2z125/1000000100008z805/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0484 : QuadLayer := (.leaf (sunMask% [
    "1z207/810000108z1106/1z344/1z1600/2z168/8z1249/2z318/8z156/2z655/4z195/2z566/4z32/1z1",
    "47/1z78/1z135/200004z1080/1z19/28z12/2z890/2z1317/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0485 : QuadLayer := (.node layer2_1_part_0483 layer2_1_part_0484)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0486 : QuadLayer := (.leaf (sunMask% [
    "4008000003z135/4z64/2000002001z16/2z52/4z15/1z325/8z16/c01z66/1z39/85008z67/824z230/8",
    "z377/1002z31/2z374/4z1463/20000002z18/22z18/8z343/6008z27/8z54/4z31/1z43/1z23/6z1335/",
    "8z654/8z28/8z17/2z114/4z90/4z78/2z100/2000048z26/40000000002z280/1z16/4z348/2z28/1z13",
    "5/8z504/4z990/4z163/1z553/8z68/100000008z19/41z18/4z162/2z444/8z271/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0487 : QuadLayer := (.leaf (sunMask% [
    "8z1193/4z464/1z291/2z13/1z792/2z640/1z148/1z165/2z357/2z651/8z425/1z551/14z255/8z566/",
    "2z194/2z472/1z282/8z553/8z129/1z2120/2z133/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0488 : QuadLayer := (.node layer2_1_part_0486 layer2_1_part_0487)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0489 : QuadLayer := (.node layer2_1_part_0485 layer2_1_part_0488)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0490 : QuadLayer := (.node layer2_1_part_0482 layer2_1_part_0489)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0491 : QuadLayer := (.leaf (sunMask% [
    "4z20/20000000004z58/2z1923/1z1664/2z195/4z175/4z853/4z21/4z1773/8z553/8z275/8z137/820",
    "0000004z197/8z249/104000002z17/8z520/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0492 : QuadLayer := (.leaf (sunMask% [
    "8z669/8z2094/4z1179/8z284/8z59/1z284/8z823/2z812/4z419/2z392/4z525/8z473/8z838/1z230/",
    "4z443/2z672/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0493 : QuadLayer := (.node layer2_1_part_0491 layer2_1_part_0492)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0494 : QuadLayer := (.leaf (sunMask% [
    "8z27/2z148/8z463/2z1139/1z1113/8z612/4z2117/20001z133/2000040000000008z206/8z25/40000",
    "2z329/8z1189/2z306/100008z358/8z823/4z19/4z28/1z346/1z13/4z726/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0495 : QuadLayer := (.leaf (sunMask% [
    "2z300/4z323/4z123/40000008002z81/4z23/8z78/2z1895/8z57/8z916/2z383/4z100/8z307/2z10/8",
    "z131/4000000004z107/48z21/1z504/1z276/4z329/8z126/4z31/44z50/4z86/4z128/4z546/1108z47",
    "/42000000008z10/8z2367/1z24/2108z83/8z210/1z73/4z270/8z137/1z63/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0496 : QuadLayer := (.node layer2_1_part_0494 layer2_1_part_0495)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0497 : QuadLayer := (.node layer2_1_part_0493 layer2_1_part_0496)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0498 : QuadLayer := (.leaf (sunMask% [
    "8z519/2z276/2z294/4z86/2z227/8z62/100000az10/2z36/2z31/2z74/8z186/2008z674/8z94/2z16/",
    "4z556/10002z234/8z12/1z381/4z653/22z67/2z485/1z600/2z403/808z93/2z271/8z194/1z35/4z23",
    "8/2z66/1z263/204z20/4z66/2z70/4z54/2z560/2z765/4z43/2z22/4z63/4z324/4z160/8z68/8z65/6",
    "00000000c00024z94/2z526/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0499 : QuadLayer := (.leaf (sunMask%
      ["1z1634/1z367/8z515/8z345/8z105/1z1263/4z1284/1z1456/80001z23/2z586/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0500 : QuadLayer := (.node layer2_1_part_0498 layer2_1_part_0499)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0501 : QuadLayer := (.leaf (sunMask% [
    "1z35/4z137/4z85/1108z1729/2z205/4z169/4z105/4z1312/1z991/1z88/1800004z398/1z82/4z10/2",
    "z283/1z40/4z614/28z544/2z866/1z781/4z325/180000000004z27/48008z433/4z396/2z84/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0502 : QuadLayer := (.leaf (sunMask% [
    "1z1088/1000002z160/4z2211/4z376/1z1689/40040000002z198/1z1408/1z39/1z27/4000000000800",
    "02z82/1z18/8z374/2z754/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0503 : QuadLayer := (.node layer2_1_part_0501 layer2_1_part_0502)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0504 : QuadLayer := (.node layer2_1_part_0500 layer2_1_part_0503)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0505 : QuadLayer := (.node layer2_1_part_0497 layer2_1_part_0504)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0506 : QuadLayer := (.node layer2_1_part_0490 layer2_1_part_0505)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0507 : QuadLayer := (.node layer2_1_part_0475 layer2_1_part_0506)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0508 : QuadLayer := (.node layer2_1_part_0444 layer2_1_part_0507)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0509 : QuadLayer := (.node layer2_1_part_0381 layer2_1_part_0508)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0510 : QuadLayer := (.node layer2_1_part_0254 layer2_1_part_0509)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0511 : QuadLayer := (.leaf (sunMask% [
    "9z20/8z1034/4z1657/8z411/4z471/8z168/8z98/4z59/2z647/8z150/8z762/1z304/4z320/4z1538/4",
    "0008z2867/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0512 : QuadLayer := (.leaf (sunMask%
      ["2z3165/1z888/1z756/1z673/2z927/1z612/4z908/2z776/4z1116/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0513 : QuadLayer := (.node layer2_1_part_0511 layer2_1_part_0512)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0514 : QuadLayer := (.leaf (sunMask% [
    "42z67/4z68/4z68/4z358/4z121/8z148/1z413/18z31/2z137/1z733/2z129/1z58/8z289/1z3022/42z",
    "617/cz12/8z221/2z264/8z474/8z285/1z62/8z896/11z13/4z557/4z586/8z201/4z18/1z308/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0515 : QuadLayer := (.leaf (sunMask%
    ["1z1337/4z137/4z3027/az40/1z1467/1z957/4z434/8z1626/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0516 : QuadLayer := (.node layer2_1_part_0514 layer2_1_part_0515)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0517 : QuadLayer := (.node layer2_1_part_0513 layer2_1_part_0516)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0518 : QuadLayer := (.leaf (sunMask% [
    "1z272/4001z617/c0010000000008z560/8z209/8z206/8z890/2z1216/2z14/8z68/8z753/8z201/3400",
    "180001z12/4z759/8z557/4z304/8z35/1z119/2008z82/2z177/2z10/4004z15/1z26/8z299/4z273/8z",
    "208/802z39/1z279/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0519 : QuadLayer := (.leaf (sunMask% [
    "4z630/4z35/8z192/8z47/10001z909/142z28/84z37/54z236/4z175/4z61/2z23/4z101/4z11/200011",
    "00010002z10/cz189/5z42/1z195/4z172/204z758/4z3535/4z44/20000000001z13/4z590/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0520 : QuadLayer := (.node layer2_1_part_0518 layer2_1_part_0519)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0521 : QuadLayer := (.leaf (sunMask% [
    "11z204/48z11/2z441/1z1034/520001z432/40800000048z586/1z33/8z178/202z65/12z137/2z228/2",
    "z115/2z408/2z28/4z177/2z979/8z404/2z137/2z241/4z101/2z207/2z137/2z68/az13/8z263/2z120",
    "/1z28/80a00000014z842/1z374/2z21/2z405/8z607/408000408z60/8z27/4z108/212z20/1z661/2z5",
    "6/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0522 : QuadLayer := (.leaf (sunMask% [
    "2z482/300002z309/1z29/2z590/30000802z160/2z344/2z299/10004z1209/24z15/82z411/1z18/2z1",
    "18/18z65/1z459/1z411/101z36/1z737/2z110/1z174/2z67/9z11/1z243/8z43/4z1148/1z34/2z102/",
    "1z56/2z31/2z644/1z300/1z137/1z68/1z687/101z68/1z395/4z86/1z202/4z37/8z50/8z93/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0523 : QuadLayer := (.node layer2_1_part_0521 layer2_1_part_0522)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0524 : QuadLayer := (.node layer2_1_part_0520 layer2_1_part_0523)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0525 : QuadLayer := (.node layer2_1_part_0517 layer2_1_part_0524)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0526 : QuadLayer := (.leaf (sunMask%
    ["1z94/8z6244/2z1108/2z1777/14z32/4z464/2z231/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0527 : QuadLayer := (.leaf (sunMask% [
    "10000006z199/10000004z62/4z112/2z69/1z90/2z68/2z273/2z186/1z386/4z672/2z53/1z432/4z13",
    "7/8z42/2z55/84z49/1z16/1z208/2000001z19/1z178/4z998/2z2098/8z66/8z116/4z275/4z56/19z3",
    "74/8z889/2z958/4z52/1z483/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0528 : QuadLayer := (.node layer2_1_part_0526 layer2_1_part_0527)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0529 : QuadLayer := (.leaf (sunMask% [
    "8z155/4z34/1z107/4z15/2z39/2z111/2z40/2z64/1z269/8z157/2z42/4z27/1z40/1z499/8z165/1z9",
    "43/8z133/1z519/2z196/1z50/1z53/4z638/402z10/4z554/4z2195/8z769/1z2675/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0530 : QuadLayer := (.leaf (sunMask% [
    "1z2365/8z21/4z283/1z374/2z527/1z22/42z31/20040000000041z12/4z82/4z28/20040000000001z1",
    "98/2z204/8z260/8z1367/1z865/4z91/20080000000003z142/2z924/4z999/1z815/4z32/4000000100",
    "0001z111/8z24/49z24/2z90/24008000020040000000001z89/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0531 : QuadLayer := (.node layer2_1_part_0529 layer2_1_part_0530)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0532 : QuadLayer := (.node layer2_1_part_0528 layer2_1_part_0531)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0533 : QuadLayer := (.leaf (sunMask%
      ["8z345/1z3999/1z2242/8z1283/201000000008z946/1z188/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0534 : QuadLayer := (.leaf (sunMask% [
    "2z269/4z490/4z438/8z75/8z86/2z49/4z56/4z46/2z50/4z12/2z371/8z28/2z152/8z53/80004z118/",
    "28z12/2z775/4z1325/8z352/4z374/800002z551/2z278/4z65/4z2222/1z2256/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0535 : QuadLayer := (.node layer2_1_part_0533 layer2_1_part_0534)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0536 : QuadLayer := (.leaf (sunMask% [
    "2z85/1z112/1z145/2z181/2z16/1z1300/1000044z206/8z67/44z1239/8z82/2z778/4z464/2z43/2z2",
    "90/2z12/4z86/1z391/28000000001z11/1z330/400008z210/2z20/8z160/400000002004z308/4z316/",
    "2z1320/1z238/8z409/4z1057/az471/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0537 : QuadLayer := (.leaf (sunMask% [
    "2z1062/2z61/2z365/1z767/2z837/1z63/8z124/4z1228/8z303/1044z35/408z15/24z12/4z68/44z53",
    "/2000000008z429/8z1172/8z96/8z19/809z136/4z1061/4z533/4z51/44004z12/54z53/a0004z16/2z",
    "61/4z32/20004z25/8z140/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0538 : QuadLayer := (.node layer2_1_part_0536 layer2_1_part_0537)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0539 : QuadLayer := (.node layer2_1_part_0535 layer2_1_part_0538)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0540 : QuadLayer := (.node layer2_1_part_0532 layer2_1_part_0539)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0541 : QuadLayer := (.node layer2_1_part_0525 layer2_1_part_0540)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0542 : QuadLayer := (.leaf (sunMask%
      ["1z201/8z4526/8z3683/1z1693/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0543 : QuadLayer := (.leaf (sunMask%
      ["1z730/8z58/1z841/2z2346/4z233/108z477/8z471/1z412/4z1173/1z2128/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0544 : QuadLayer := (.node layer2_1_part_0542 layer2_1_part_0543)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0545 : QuadLayer := (.leaf (sunMask% [
    "21z353/4z68/4z599/1z527/4z1446/1z373/2z108/1z724/2z327/1z1425/1z1298/10800000004z630/",
    "8z20/401z232/100400000002z121/2z782/4z335/22z328/4z23/4z141/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0546 : QuadLayer := (.leaf (sunMask% [
    "4z1126/2z412/4z1727/2z1149/800000008z1543/4z850/8z454/8z267/1z51/8z219/4z392/20000000",
    "8z83/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0547 : QuadLayer := (.node layer2_1_part_0545 layer2_1_part_0546)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0548 : QuadLayer := (.node layer2_1_part_0544 layer2_1_part_0547)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0549 : QuadLayer := (.leaf (sunMask%
    ["4z88/8z1821/1z5346/4z1601/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0550 : QuadLayer := (.leaf (sunMask% [
    "8z692/8z654/1z17/8z252/1z206/1z731/4z668/2z363/1z1182/4z569/420000001z732/4z96/1z717/",
    "8z48/2z37/8z1369/108z28/1z34/8z411/8z827/200001z201/8z28/1z239/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0551 : QuadLayer := (.node layer2_1_part_0549 layer2_1_part_0550)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0552 : QuadLayer := (.leaf (sunMask%
      ["8z1958/8z1441/2z667/1z579/1z1788/8z344/8z400/4z417/8z21/2z335/2z2178/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0553 : QuadLayer := (.leaf (sunMask%
      ["1z3192/4z18/2z1870/2z288/2z564/8z688/2z1333/2z183/8z204/8z42/1z643/1z140/8z41/8z294/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0554 : QuadLayer := (.node layer2_1_part_0552 layer2_1_part_0553)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0555 : QuadLayer := (.node layer2_1_part_0551 layer2_1_part_0554)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0556 : QuadLayer := (.node layer2_1_part_0548 layer2_1_part_0555)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0557 : QuadLayer := (.leaf (sunMask%
    ["4z2469/2z1528/8z1833/18z41/1z690/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0558 : QuadLayer := (.leaf (sunMask%
    ["1z669/2z389/1z1267/8z573/8z702/2z2860/2z1947/2z828/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0559 : QuadLayer := (.node layer2_1_part_0557 layer2_1_part_0558)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0560 : QuadLayer := (.leaf (sunMask% [
    "1z206/1z147/1z187/1000000001z83/100022z206/2z501/1z68/1z137/1z137/108z139/1z40/a00002",
    "z201/1z344/108z273/108z137/4z2445/2z1868/8z83/1z154/1004z48/1z14/1z1226/1z188/8z17/1z",
    "269/8z42/1z70/108z234/1z473/1z23/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0561 : QuadLayer := (.leaf (sunMask% [
    "1z1199/2z5748/8z12/2z190/200802z382/8z856/1z115/2z288/8000000008z108/8z1223/4z137/4z1",
    "77/4z89/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0562 : QuadLayer := (.node layer2_1_part_0560 layer2_1_part_0561)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0563 : QuadLayer := (.node layer2_1_part_0559 layer2_1_part_0562)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0564 : QuadLayer := (.leaf (sunMask%
      ["2z1965/8z496/2z2955/200008000000001z1147/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0565 : QuadLayer := (.leaf (sunMask% [
    "200001z52/4z222/1z229/2z137/2z68/2z115/8z21/2z329/8z482/8z61/2z282/az142/1z1971/4z153",
    "/1z48/201z335/8z10/4z195/8z10/4z469/2z105/8z251/4z23/802z25/1z145/4z1703/8z1446/2z117",
    "/8z21/2z89/2z32/8z275/8z27/8z247/8z413/2z45/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0566 : QuadLayer := (.node layer2_1_part_0564 layer2_1_part_0565)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0567 : QuadLayer := (.leaf (sunMask%
      ["8z771/8z1502/1z763/4z2044/8z517/8z987/4z2556/4z1310/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0568 : QuadLayer := (.leaf (sunMask%
["2z178/8z5221/8z1804/8z148/8z651/4z12/4z205/14z29/8z452/5z71/8z1345/4z25/1z180/4z155/"]))
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0569 : QuadLayer := (.node layer2_1_part_0567 layer2_1_part_0568)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0570 : QuadLayer := (.node layer2_1_part_0566 layer2_1_part_0569)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0571 : QuadLayer := (.node layer2_1_part_0563 layer2_1_part_0570)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0572 : QuadLayer := (.node layer2_1_part_0556 layer2_1_part_0571)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0573 : QuadLayer := (.node layer2_1_part_0541 layer2_1_part_0572)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0575 : QuadLayer := (.node layer2_1_part_0573 layer2_1_part_0574)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0577 : QuadLayer := (.node layer2_1_part_0575 layer2_1_part_0576)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0579 : QuadLayer := (.node layer2_1_part_0577 layer2_1_part_0578)
/-- Generated certificate helper. -/
noncomputable def layer2_1_part_0580 : QuadLayer := (.node layer2_1_part_0510 layer2_1_part_0579)

/-- Generated certificate root. -/
noncomputable def L1 : QuadLayer := layer2_1_part_0580

end Sun273568.Quad.Prune2
