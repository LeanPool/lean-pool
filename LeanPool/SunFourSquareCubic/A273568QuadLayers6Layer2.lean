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


/-- Four-prime pruning layer `L2` for the quad layers6layer2 case. -/
noncomputable def layer6_2_part_0000 : QuadLayer := (.leaf (sunMask%
    ["4z483/8z433/8z6752/1z5966/3z11/8z326/8z4194/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0001 : QuadLayer := (.leaf (sunMask% [
    "1z69/1z159/2z784/4z410/8z2635/2z2612/8z187/1z1539/2z48/4z121/10001z688/2z108/1z181/4z",
    "349/4z57/4z238/8z28/2z517/11z543/1z3883/40000000008z346/4z3178/1z239/1z592/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0002 : QuadLayer := (.node layer6_2_part_0000 layer6_2_part_0001)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0003 : QuadLayer := (.leaf (sunMask% [
    "8z53/8z1495/4z1940/1z108/2z750/2z30/4z49/2z788/2z52/8z159/1z190/1z434/100008z35/9z176",
    "/4z39/2z177/8z148/4z104/4z71/8z215/11z19/4z440/8z190/28z24/2002z10/1z503/1z25/4z521/1",
    "z36/2z1836/808z59/808z561/1z217/4z324/2z432/a1008z21/840200000000201z23/2z156/2z214/1",
    "z36/2z70/42z23/1z12/4004z797/2z503/8z98/2z57/1z23/8z35/1z70/2z25/8z11/4z999/2z94/2z29",
    "/4z92/8z157/2z149/8z47/1z78/8z179/8z87/48z35/8z95/800002000004z42/8000000000220000008",
    "z437/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0004 : QuadLayer := (.leaf (sunMask%
    ["4018z20/2z414/8z5820/8z3153/8z805/1z2328/2z5577/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0005 : QuadLayer := (.node layer6_2_part_0003 layer6_2_part_0004)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0006 : QuadLayer := (.node layer6_2_part_0002 layer6_2_part_0005)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0007 : QuadLayer := (.leaf (sunMask% [
    "4z356/1z106/40az108/4z104/4z109/2z975/4z368/4z172/20000004z41/4z66/8z102/2z6307/8z118",
    "6/8z75/4z2369/4z877/1z822/8z1368/2z512/8z333/8z470/4z1213/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0008 : QuadLayer := (.leaf (sunMask%
      ["8z2758/4z1414/2z9925/2000000002z94/2z2192/2z2246/1z21/8z11/2z71/2z21/8z464/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0009 : QuadLayer := (.node layer6_2_part_0007 layer6_2_part_0008)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0010 : QuadLayer := (.leaf (sunMask% [
    "2z3213/22z15/4z123/2z249/1z10/2z316/8z2435/1z3021/4z1092/200000040000000001z19/4z3099",
    "/2z3405/8z454/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0011 : QuadLayer := (.leaf (sunMask% [
    "41004020000001000001z123/8z417/8z245/8z293/1001z16/1z37/1z82/8z1685/1z21/2z549/8z1211",
    "/1z5853/8z4886/4z3135/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0012 : QuadLayer := (.node layer6_2_part_0010 layer6_2_part_0011)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0013 : QuadLayer := (.node layer6_2_part_0009 layer6_2_part_0012)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0014 : QuadLayer := (.node layer6_2_part_0006 layer6_2_part_0013)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0015 : QuadLayer := (.leaf (sunMask% [
    "1z1850/4z78/8200024z31/40000000004z703/2z600/8z521/1z238/8z619/8z869/8z119/21z19/4z21",
    "/1z3348/2z4680/1z6791/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0016 : QuadLayer := (.leaf (sunMask% [
    "1z276/808z28/4z483/8z311/8z11/4z3823/2z2210/1z3240/4z3326/8z258/4002z11/2z25/2z3658/1",
    "z2105/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0017 : QuadLayer := (.node layer6_2_part_0015 layer6_2_part_0016)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0018 : QuadLayer := (.leaf (sunMask%
      ["1z763/2z3901/4z8757/4z110/2z30/4z2304/1z53/2z493/2z57/4z27/1z1412/4z111/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0019 : QuadLayer := (.leaf (sunMask% [
    "2z327/40002z12/1z214/1z853/4z113/1z378/4z272/25z108/8z868/4z105/2z111/2z2268/1z1169/1",
    "z1339/1z4029/4z1152/1z816/1z1629/4z584/4z776/4z273/4z840/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0020 : QuadLayer := (.node layer6_2_part_0018 layer6_2_part_0019)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0021 : QuadLayer := (.node layer6_2_part_0017 layer6_2_part_0020)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0022 : QuadLayer := (.leaf (sunMask%
    ["100008z23/3z433/2z4354/1z1137/2z2937/1z3459/8z4052/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0023 : QuadLayer := (.leaf (sunMask% [
    "8z107/1z2235/4z1473/2z21/2z2664/2z19/8z1172/8z345/4z523/8z19/8z522/14z18/100004z11/8z",
    "289/8001z19/48z301/88z12/4z202/1z121/1z118/1z84/1z217/2z23/2z306/1z140/2z43/4z170/4z2",
    "19/2z20/8z1199/8z916/2004z16/2011z88/8z18/2z199/4z212/50081z15/40204000000000408z39/2",
    "z360/4z328/2z217/8z465/88z57/82z811/2z69/2z460/100000800001z22/1z27/1100000004z448/24",
    "z18/1z166/4z108/8z136/2z19/2008z108/2z64/4z37/1z47/8z154/4z18/1z166/4z173/8z57/8z144/",
    "1z187/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0024 : QuadLayer := (.node layer6_2_part_0022 layer6_2_part_0023)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0025 : QuadLayer := (.leaf (sunMask% [
    "2z1747/8z387/2z2075/1z44/4z1031/2z620/2z1372/8z290/4z58/1z343/88z538/1z35/8z289/80008",
    "z229/2z69/1z27/2z234/4z108/2z881/4z2360/2z486/4z35/8z3205/8z411/2z1610/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0026 : QuadLayer := (.leaf (sunMask%
      ["4z272/2z870/2z6295/4z3260/8z316/a000001z5192/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0027 : QuadLayer := (.node layer6_2_part_0025 layer6_2_part_0026)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0028 : QuadLayer := (.node layer6_2_part_0024 layer6_2_part_0027)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0029 : QuadLayer := (.node layer6_2_part_0021 layer6_2_part_0028)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0030 : QuadLayer := (.node layer6_2_part_0014 layer6_2_part_0029)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0031 : QuadLayer := (.leaf (sunMask%
      ["4z672/2z1691/1z832/8z2744/4z75/1z108/2z1671/4z3765/8008z1489/1z4798/2z24/4z543/8z240/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0032 : QuadLayer := (.leaf (sunMask% [
    "4z325/1004z5778/1z22/4z216/1z2099/4z836/8z2773/8z1610/2z871/4z84/1z629/8z227/2z1732/8",
    "z1296/2z481/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0033 : QuadLayer := (.node layer6_2_part_0031 layer6_2_part_0032)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0034 : QuadLayer := (.leaf (sunMask% [
    "41z297/4z2290/2z39/8z434/8z2003/4z713/1z1156/8z600/2z216/4z792/2z61/1z809/4z2350/2z34",
    "3/8z1759/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0035 : QuadLayer := (.leaf (sunMask% [
    "8z1478/2z266/8z2636/1z1151/4z2945/2z1575/8z107/1z3262/4z18/1z709/4z1892/2z163/4z53/8z",
    "1991/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0036 : QuadLayer := (.node layer6_2_part_0034 layer6_2_part_0035)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0037 : QuadLayer := (.node layer6_2_part_0033 layer6_2_part_0036)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0038 : QuadLayer := (.leaf (sunMask% [
    "8z1595/8z972/8z261/4z625/4z21/10002z625/1z26/8z39/2z37/400020000000004z1134/8z1810/1z",
    "112/4z1573/4z141/2z32/2z75/4z163/8z31/a00002z14/8z44/2z731/2z3379/8z363/42z12/1z366/1",
    "z47/20208z46/2z276/1z275/2z134/4z81/1z15/2z173/1z313/1z359/2z50/2z110/2000008z1251/2z",
    "455/1z571/808z48/8z13/4z14/1z332/4z641/1z356/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0039 : QuadLayer := (.leaf (sunMask% [
    "1z638/8001z51/8z1956/2z204/4z1520/4z109/4z1508/8z208/2z99/1z16/4z14/4z1290/1z83/2z155",
    "/1z604/1z875/2002z616/4z32/2008004z12/2z41/8z231/1z352/1000004z110/1000002z67/40008z3",
    "1/2z533/2000002z293/40008z30/2200004z202/4000000008z94/81z38/4z216/1z712/1z312/2z80/4",
    "z89/8z191/2z206/1z177/1z121/1004z25/1z11/2z44/1z113/8z16/2z35/41z53/1z79/200008z367/1",
    "z142/2z183/8001z32/4z1657/2z627/4z323/10000004z1172/1z223/40000008z979/104z162/8z16/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0040 : QuadLayer := (.node layer6_2_part_0038 layer6_2_part_0039)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0041 : QuadLayer := (.leaf (sunMask% [
    "2z543/4z17/4z32/2z70/2z1093/8z154/4z762/4z1630/4z207/8z1709/2001z26/8z924/8z21/8z194/",
    "2z251/1z205/1020000000004z308/2z737/2z304/20001z38/8z99/800001z107/22z177/20001z29/40",
    "00008008z321/40000000002z744/2z10/8z282/8z325/2z19/300002z17/2z61/2z607/1z618/4z1148/",
    "2z407/6z108/4z916/2z76/2z248/100008z37/4z215/8z67/8z325/1z38/1004z21/4z108/8z43/208z3",
    "1/2z10/1z21/1z254/1z42/2z220/2z130/4z83/2008z303/2z17/1z1190/2z219/20000008z979/8z172",
    "/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0042 : QuadLayer := (.leaf (sunMask% [
    "4z2198/1z51/8001z162/4z50/2z1131/40000000001002z64/4z380/2z1018/4z182/2z1125/8z3159/2",
    "z1025/2z42/2z60/4z847/1z20/10000800000008z10/8z58/2z139/1z360/1z108/1z984/8z801/20000",
    "4z239/8z66/2z21/42z12/1z434/1z325/2z274/18z212/2z144/8z323/40401z17/2z148/4z562/8z749",
    "/8z1095/4z246/101z20/8z42/44z328/4z220/2z796/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0043 : QuadLayer := (.node layer6_2_part_0041 layer6_2_part_0042)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0044 : QuadLayer := (.node layer6_2_part_0040 layer6_2_part_0043)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0045 : QuadLayer := (.node layer6_2_part_0037 layer6_2_part_0044)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0046 : QuadLayer := (.leaf (sunMask%
      ["1z2330/4z15/2z1218/8z19/1z1760/1z3899/4z1972/4z2270/8z530/2z633/8z1441/2z1187/1z1265/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0047 : QuadLayer := (.leaf (sunMask% [
    "2z35/4z11/4z943/2z34/802z31/8z170/2z11/208z30/2z3837/4z1310/1z1488/2z217/8z1149/1z544",
    "/2z38/4z176/41z255/1z1156/8z73/8z912/108z215/4z467/1z70/4z33/8z446/1z62/8z37/4z103/20",
    "2008z765/1z783/4z650/4100402z39/1z1302/az98/902z16/4008z21/800008z113/1z634/2z995/8z1",
    "77/2z250/28z10/8z217/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0048 : QuadLayer := (.node layer6_2_part_0046 layer6_2_part_0047)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0049 : QuadLayer := (.leaf (sunMask%
    ["2z1711/1z402/1z3467/4z7441/8z5898/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0050 : QuadLayer := (.leaf (sunMask% [
    "4z23/8z2268/4z321/4z107/8z1087/1z23/4z302/9008z322/48z13/400000002z305/4z359/2z529/1z",
    "626/1z1524/24z13/2z248/2z68/1z584/28004z168/8z104/13z22/4z3824/2z415/4z733/4z294/8z57",
    "5/41z215/1z597/2z1887/4z103/4z16/2001z10/8z608/20001z25/2z1513/4z723/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0051 : QuadLayer := (.node layer6_2_part_0049 layer6_2_part_0050)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0052 : QuadLayer := (.node layer6_2_part_0048 layer6_2_part_0051)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0053 : QuadLayer := (.leaf (sunMask%
      ["8z882/8z21/8z710/8z838/1z3851/2z1253/402z1988/4z1309/2z731/2z860/1z1231/4z1573/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0054 : QuadLayer := (.leaf (sunMask%
    ["1z317/4z1353/2z2010/2z2626/1z5911/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0055 : QuadLayer := (.node layer6_2_part_0053 layer6_2_part_0054)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0056 : QuadLayer := (.leaf (sunMask% [
    "4z324/2008z216/4z59/4z1634/1z217/4z358/400000008z36/2z284/2z584/6z217/8z1003/1z916/1z",
    "2698/8z55/41z28/2z149/4z36/18z27/1z1680/1z1184/4z614/2z214/2z57/4z48/8z107/110002z381",
    "/8z52/2z251/4z1698/4z366/6000408z16/4z1543/1z529/482z18/101z15/200001z211/4z167/81z48",
    "8/500004z92/2z329/2z230/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0057 : QuadLayer := (.leaf (sunMask% [
    "48z37/2z181/2z322/902z228/2z152/8z485/bz46/8z346/61z41/2z213/1z326/12z38/az567/2z301/",
    "2z2265/100002z324/8z735/1z46/8z2151/8z1390/1z690/8z111/8z740/2z730/1z1334/2z217/802z3",
    "62/8z1222/8z29/20080000000004z188/8001z23/2z1159/4z1229/2z271/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0058 : QuadLayer := (.node layer6_2_part_0056 layer6_2_part_0057)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0059 : QuadLayer := (.node layer6_2_part_0055 layer6_2_part_0058)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0060 : QuadLayer := (.node layer6_2_part_0052 layer6_2_part_0059)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0061 : QuadLayer := (.node layer6_2_part_0045 layer6_2_part_0060)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0062 : QuadLayer := (.node layer6_2_part_0030 layer6_2_part_0061)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0063 : QuadLayer := (.leaf (sunMask% [
    "24z32/2z183/9z24/1000000008z292/1z1002/1z363/2z153/1208z327/8z270/4z40/2z229/8z157/c0",
    "1z271/1az24/8z2695/4z581/8z92/1z930/2z976/8z50/8z1692/8z563/4z24/2z2105/8z239/28z216/",
    "8z1114/1z732/2z875/8z1339/2z173/2z29/2001z508/800008000000008001z185/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0064 : QuadLayer := (.leaf (sunMask% [
    "1z265/4z1082/202z41/2z508/2z578/8z216/3z1315/1z217/4z1362/1z59/4z156/28z323/1z1311/4z",
    "1401/1z1743/4z41/cz13/8z176/2z25/104z15/8z1739/2z578/2000042z14/42z700/4z1560/4z111/2",
    "z69/2z433/82001z35/4z67/1z106/4z546/50000002z29/402z392/2z618/1z257/1z674/49z56/22z21",
    "/22z91/8z459/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0065 : QuadLayer := (.node layer6_2_part_0063 layer6_2_part_0064)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0066 : QuadLayer := (.leaf (sunMask%
    ["2z2151/8z997/1z394/1z1305/4z5892/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0067 : QuadLayer := (.leaf (sunMask%
      ["2z33/2z1322/8z1915/8z4211/1z957/2z17/8z1553/2z3989/8z949/8z1307/1z3363/8z215/2z419/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0068 : QuadLayer := (.node layer6_2_part_0066 layer6_2_part_0067)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0069 : QuadLayer := (.node layer6_2_part_0065 layer6_2_part_0068)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0070 : QuadLayer := (.leaf (sunMask% [
    "1z1188/9z42/14z281/488z216/1z476/2z546/2z177/8z48/8z52/1z328/1z441/8z207/4z37/1z2679/",
    "48z42/2z651/2z474/2z3283/4z182/4z254/19z38/4z70/2z285/a00004z2830/8z473/4z216/104z350",
    "/8z300/4z662/1z2379/8z26/2004z62/90004z12/8z126/2z58/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0071 : QuadLayer := (.leaf (sunMask%
      ["1z3688/4z478/1z1553/8z7581/2z5903/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0072 : QuadLayer := (.node layer6_2_part_0070 layer6_2_part_0071)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0073 : QuadLayer := (.leaf (sunMask% [
    "1z1527/4z2681/404z65/1z912/8z64/82004z171/8z42/az13/2z1149/8z248/1z216/84z1102/1z27/8",
    "z1412/104z216/2z79/4z461/4z1046/2z217/8z446/1z779/100004z30/8000000012z824/1z946/1z55",
    "5/122z21/8z85/4z94/2z361/1z85/4z422/8z197/1z135/4z112/281z91/1z375/25z55/cz16/cz453/1",
    "0004z1176/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0074 : QuadLayer := (.leaf (sunMask%
      ["4z708/1z352/4z42/8z795/5z5275/1z2112/1z3945/8z853/8z533/8z2712/8z217/1z1711/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0075 : QuadLayer := (.node layer6_2_part_0073 layer6_2_part_0074)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0076 : QuadLayer := (.node layer6_2_part_0072 layer6_2_part_0075)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0077 : QuadLayer := (.node layer6_2_part_0069 layer6_2_part_0076)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0078 : QuadLayer := (.leaf (sunMask% [
    "1z93/2z232/2z207/4z477/2000048z276/2z207/1z62/2z251/29z19/4z2419/1z761/8z848/8z106/20",
    "0004z48/20000000108z484/8z66/2z207/2z148/1z172/8z46/8z112/1002z58/48z18/4z606/1z602/8",
    "z533/200008z475/4z501/1z866/84000000001z116/2z321/8z442/4z159/2z222/48z72/4z127/9z176",
    "/1z15/80002z35/400008z135/4000004z102/2z75/2z100/1z120/12z62/2z692/8z2530/1z785/2z166",
    "8/8z346/1z40/8z98/2z279/4z45/1z665/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0079 : QuadLayer := (.leaf (sunMask% [
    "8z57/1z12/2z13/1z131/2z202/4z3109/4z1676/1z126/1z134/8z290/80012z84/2z118/8z1320/4z44",
    "/8z19/2z26/9000000008z381/4z215/1z214/2z375/8z278/1z261/4z558/2z423/4z209/4z215/40000",
    "8z52/8z760/24z48/1z548/1z361/14z321/20008z542/9z965/1z150/2z819/4z1537/1z96/8z16/az67",
    "/8z475/7z1332/4z623/1z921/2z249/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0080 : QuadLayer := (.node layer6_2_part_0078 layer6_2_part_0079)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0081 : QuadLayer := (.leaf (sunMask% [
    "4z59/904z256/20000006001z58/2z594/8z16/2z60/8z18/12002z1999/2z77/8z299/4z1562/1z833/1",
    "z12/1z1554/1z345/5z431/2001z523/4z19/2z369/4z651/1z483/48z62/1z865/28z224/4z203/4z238",
    "/4z236/1z216/4z217/1z393/2z257/8z463/1cz497/4z45/az48/4z65/4z1680/2z675/8z94/2z1129/2",
    "z351/2z376/1z1826/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0082 : QuadLayer := (.leaf (sunMask% [
    "2z99/800000001008z10/2z71/408z19/4z760/20001z67/4z16/9z146/8z86/1z205/1z103/2z131/4z7",
    "8/8z295/4z1413/8z2216/4z17/1z826/812z22/4z153/8z170/4z218/8z146/1z11/9z449/4z74/9z221",
    "/8z174/24z38/1z106/2z188/8z100/2z10/80000000002z14/1z34/8000008z30/8z163/48z133/8z28/",
    "8z295/204z36/1z225/2z640/8z117/8z269/1z910/4z470/2z832/1z674/1z1143/1z867/4z1370/8z77",
    "3/4z64/4z104/800004z1520/2z49/1z941/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0083 : QuadLayer := (.node layer6_2_part_0081 layer6_2_part_0082)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0084 : QuadLayer := (.node layer6_2_part_0080 layer6_2_part_0083)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0085 : QuadLayer := (.leaf (sunMask% [
    "2z14/8z814/1z815/4z901/4z1050/8z441/1z17/40004z32/8z25/81z77/4z103/8z120/cz209/8z76/4",
    "z21/800000000080000004z23/8z128/1z40/6z116/1z255/18z126/9z65/2z180/4z105/2z399/48z19/",
    "4z326/2z110/2z336/1z1958/4z81/1z658/1z107/4z30/20000cz388/20c000000002z176/2z665/2z15",
    "6/1z51/2z271/401z60/6z16/1z117/1z58/8z56/8z478/2z968/4z885/2z1013/1z1777/4z336/1z484/",
    "8z26/8z759/8z1480/1z40/2z226/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0086 : QuadLayer := (.leaf (sunMask% [
    "4z258/1z230/8z95/8z869/8z502/22z40/1z703/3z649/8004z538/100008z873/4z108/4z268/1z273/",
    "1z107/2z401/42001z60/4z44/4z746/4z102/8z102/14z244/1z1076/1z201/8z253/8z421/8z55/4000",
    "0401z809/1z28/2z48/4z14/184z2436/2z1406/43z120/2z385/8z36/az64/1z884/2z1191/1z473/8z7",
    "85/4z1491/4z110/2z1046/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0087 : QuadLayer := (.node layer6_2_part_0085 layer6_2_part_0086)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0088 : QuadLayer := (.leaf (sunMask% [
    "1z134/8z105/8012z71/4z797/2z408/400008z105/8z111/4z699/4z108/4z540/8z110/1z391/4z137/",
    "8z887/18z86/2z20/2z542/24z485/2z109/8z582/88z71/4z538/2z1791/2z81/1z60/4z10/14z2540/8",
    "z20/8z27/4z30/3z13/4z1031/2z376/2000000002z794/8z401/2z1419/4z751/4z40/28z48/2z375/8z",
    "117/61z759/2z1515/2z376/4z674/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0089 : QuadLayer := (.leaf (sunMask% [
    "8z24/8z127/1z113/8z492/402z22/4z346/2z316/2z311/2z269/4z80/2002z16/8z53/84z125/1z152/",
    "2z211/18z117/2z98/2z173/200001z90/cz172/1z122/3z156/4z17/2z19/100002z12/8z34/8z823/2z",
    "384/4z1134/4z603/1z2223/2z82/2z93/1z579/8z74/4z102/1z14/200008z50/1z19/3z254/8z77/8z2",
    "10/2z587/8z260/86z37/8z237/1z39/18z151/1z111/1z1868/8z797/8z1325/4z720/8z1509/4z80/8z",
    "434/8z637/4z16/1z1039/8z53/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0090 : QuadLayer := (.node layer6_2_part_0088 layer6_2_part_0089)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0091 : QuadLayer := (.node layer6_2_part_0087 layer6_2_part_0090)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0092 : QuadLayer := (.node layer6_2_part_0084 layer6_2_part_0091)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0093 : QuadLayer := (.node layer6_2_part_0077 layer6_2_part_0092)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0094 : QuadLayer := (.leaf (sunMask% [
    "2z420/8z105/9z152/4z124/8z318/1z470/1z62/480000000002z25/2z71/8z129/8z242/8z69/4z294/",
    "8z63/8z34/2z542/4z837/30008z13/1z308/1z17/1z216/2400001z196/21z322/8z425/100000004004",
    "04z12/4z117/1z2080/8z192/1z362/4z597/2z992/14400008z43/100000080004z315/8z153/4z120/4",
    "z1289/1z368/2z869/21z33/2z272/2z17/1z11/4z28/8z828/1z23/8z16/8z20/1z29/1z165/2z179/8z",
    "188/810001000004z446/4005z83/20000000108z96/2z10/1z127/4z216/1z428/8000200008z2336/60",
    "1z22/8050000042z105/2004z835/4z360/2z380/8z49/61082z11/100004z19/1z21/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0095 : QuadLayer := (.leaf (sunMask% [
    "20008z50/2z431/8z95/8z177/1z219/41z51/cz15/4z152/2z38/4z56/8z226/2z38/8z28/8z147/208z",
    "80/4z815/4z108/8z70/8z34/4z229/8z19/8z107/1z1572/208z50/2z22/40000004z134/81z16/8z55/",
    "2081z434/1z19/1z12/6z80/2z5813/4z105/1z326/81z83/4z22/1z882/2z537/2z1088/2z944/200002",
    "z23/8z104/2z838/1z29/1z233/4z398/1z81/8z133/104z73/2z178/41z19/1z157/4z712/4z221/4z60",
    "8/1z108/2z295/4z142/8z187/20000008z22/2z104/20006z23/4z33/8z263/84022z58/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0096 : QuadLayer := (.node layer6_2_part_0094 layer6_2_part_0095)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0097 : QuadLayer := (.leaf (sunMask% [
    "8z651/az64/2001z37/201cz23/2z518/3z628/2z1329/18z72/1z3121/4z2111/2z2213/8z54/2z487/1",
    "z459/1002z833/84z336/8z325/4z723/2z249/4202z23/101z19/11z62/1z63/208z39/808az45/4z18/",
    "1z38/2z417/908z64/88z56/40002z54/1z939/1z90/4z25/2z82/801z587/810008z56/204z84/1z21/4",
    "00az49/8z13/41z419/2z163/1042z62/4z200/2z257/2z67/2z56/100008cz68/8z250/8z1162/1z194/",
    "20000004z15/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0098 : QuadLayer := (.leaf (sunMask% [
    "1z22/cz977/1z2632/8z716/8z237/2z218/4z139/41z36/8z38/1z466/8z1729/1z1859/4z211/200001",
    "z23/4z475/1z578/2z44/2z284/400002z23/8z466/4z590/1z368/2z712/1z218/cz171/2z76/2z298/2",
    "z244/4z543/4z421/8z555/1z2040/1z58/1z583/1020000048z654/1z1714/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0099 : QuadLayer := (.node layer6_2_part_0097 layer6_2_part_0098)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0100 : QuadLayer := (.node layer6_2_part_0096 layer6_2_part_0099)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0101 : QuadLayer := (.leaf (sunMask% [
    "1z413/2z243/2z2553/2z1273/1z88/1z21/2z44/1z63/4z1349/2z1672/4z4851/2z280/2z652/8z24/4",
    "z601/8z776/10000000002z83/2z41/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0102 : QuadLayer := (.leaf (sunMask% [
    "101z708/2z34/8z204/2z1615/2z1021/2z270/1z277/4z1069/1z542/2z87/108z18/444z305/2z1884/",
    "400004000201z15/2z38/1z42/8z135/8z298/1z26/4z81/2z134/1z1138/8z1501/18z26/8z626/2z165",
    "/1z622/8z685/4z624/8z55/2z19/2z373/801z115/8z318/1z12/8z107/1z109/8z21/2z18/8z64/1z12",
    "3/8z256/2z260/2008z108/18z43/1z855/8z1903/8z14/2z103/5z19/408z106/8z308/1z125/8z325/4",
    "z199/20008z55/4z21/8z338/4000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0103 : QuadLayer := (.node layer6_2_part_0101 layer6_2_part_0102)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0104 : QuadLayer := (.leaf (sunMask% [
    "8z2304/1z763/1z1018/4z21/8z43/2z42/8z215/4z432/2z565/2z3461/4z7390/4z503/2z367/20001z",
    "579/1z630/2z307/1z217/4z364/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0105 : QuadLayer := (.leaf (sunMask% [
    "2z325/1z86/1z217/4z21/800801008z12/2z282/2z216/88z106/1z803/1z101/1z659/8z660/24z16/2",
    "z1746/2z202/102z725/8z578/2z454/202z606/4z1654/8z91/404z13/102008z649/8z645/4z132/1z2",
    "027/4z95/8z98/9z543/208z109/14z32/4z402/4z633/1z634/8z63/8z348/1z247/8z204/8z23/2z29/",
    "4z65/8z121/20000000001z98/4z376/4z671/4002z62/1z21/2z546/8z41/2z81/5z26/4z13/4z72/8z3",
    "47/4z108/8z301/1z648/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0106 : QuadLayer := (.node layer6_2_part_0104 layer6_2_part_0105)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0107 : QuadLayer := (.node layer6_2_part_0103 layer6_2_part_0106)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0108 : QuadLayer := (.node layer6_2_part_0100 layer6_2_part_0107)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0109 : QuadLayer := (.leaf (sunMask% [
    "2z278/2z364/1z322/8z181/8z325/2000004z393/10040001z27/5z217/4z108/8z280/8z229/4z66/1z",
    "911/8z31/2z1718/4z20/2z1174/2z20/202z42/4z368/2z20/1z87/4z436/1z1769/4z18/1z589/2z139",
    "7/1z1540/1z32/4z30/8z280/8z57/2z82/1z160/800480400000040008008z15/201z46/8z1185/4z612",
    "/a002z760/1z912/2z245/8z12/10008z108/4z1085/2z91/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0110 : QuadLayer := (.leaf (sunMask% [
    "201z543/4z330/2z908/2z64/2z411/2z55/22z12/1z101/2800000az11/501z19/400000000200000001",
    "21080000084z18/4z147/1004z36/4z152/4z24/1z38/1z56/1z51/20020000001z59/4006z45/3z22/4z",
    "144/4z40/1z115/1z210/8z40/14z24/5001z35/10258000012cz21/1z1057/1z2406/2z389/8z1498/8z",
    "59/8z1230/1z372/2z196/8z20/8z17/8z99/200000001000cz65/6z49/8z38/880cz57/8z66/2z41/8z2",
    "89/2z34/1z67/28z38/81020000001z107/8z780/1z597/1z193/1z19/10004z310/1z434/10004z45/2z",
    "290/1z725/2000008z17/1z46/8z276/8z626/8z24/2002z45/4z207/40000000004002z207/8z306/2z1",
    "7/8z101/800020028000001z547/8z212/18z21/8z1102/1z24/8z1173/2002z88/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0111 : QuadLayer := (.node layer6_2_part_0109 layer6_2_part_0110)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0112 : QuadLayer := (.leaf (sunMask% [
    "4z759/42z107/8z325/4404z23/8z790/2z80/1z587/4z677/1z46/2z1056/4z1902/2z1601/1z947/1z3",
    "98/8z63/1z43/1z36/2z869/2z217/2z244/2z35/800000082z36/5z416/1z17/8z868/84z2283/a002z6",
    "64/8z1139/20108012z35/2408002z22/8z161/1z362/2z17/8z44/8z35/1z41/8z177/8z281/1z36/100",
    "00000008z212/8z438/8z1432/2z578/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0113 : QuadLayer := (.leaf (sunMask% [
    "8z582/2z1503/1z19/1z218/1z162/8z22/282001400014z16/144080000244z15/8z139/8z22/8z27/4z",
    "108/a000000000az46/2z240/az27/40080000104z99/2z170/2z53/1z71/2z36/8z179/6z31/8z51/2z3",
    "0/848z28/8z353/22z52/2z598/8z2271/1z520/9z534/4z94/1z22/4z1202/2z1222/2z43/4z27/2z90/",
    "1z17/40040000002z70/41z26/8z144/28z42/5001z24/230300001818z21/2z301/2z71/1z36/4z100/1",
    "z78/10006z27/cz29/8z973/4z768/1z43/20008z24/1z623/8z205/1001z21/4z86/2z144/4004800000",
    "6z265/8z57/2z110/4z194/8008z11/1z178/4z116/4004z27/8z403/4z432/20000400002z22/8z843/8",
    "002z315/100002z244/14z29/8z1152/2z1239/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0114 : QuadLayer := (.node layer6_2_part_0112 layer6_2_part_0113)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0115 : QuadLayer := (.node layer6_2_part_0111 layer6_2_part_0114)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0116 : QuadLayer := (.leaf (sunMask% [
    "1z1041/1z1190/1z326/8z22/4z573/8z2262/400000004z375/8z13/2z1313/24z651/50000000008000",
    "08z69/14z21/1az2176/6z43/1z1668/2z861/4z897/484z25/1082000000002z83/808z11/1z78/801z5",
    "40/1z16/4z91/20001z108/4z177/1z582/2z219/809z21/208z57/1z20/2z51/8z272/2z219/2z48/404",
    "z54/8086z27/4z22/8z71/2z33/4z605/2z25/2z147/1z363/40102z46/1z39/8z19/106z57/8z588/1z2",
    "41/4z660/1z75/140006z14/4z33/8080000000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0117 : QuadLayer := (.leaf (sunMask% [
    "2z843/400008z20/2z190/1z684/8z946/80001z21/4z211/8z32/8z633/8z328/4z666/4z72/18z128/4",
    "z88/2z671/4z26/cz434/8z1521/1z215/2z69/2z760/101z27/8z10/4z605/2z1304/2z3137/2z217/4z",
    "325/4z214/8z219/4z770/8z1291/1z16/40800008z109/8z1628/4000000002z42/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0118 : QuadLayer := (.node layer6_2_part_0116 layer6_2_part_0117)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0119 : QuadLayer := (.leaf (sunMask% [
    "4z157/88000008z23/1z109/4z41/2z468/2z115/4z702/8z370/2z882/1z1870/4z97/1z126/8z511/2z",
    "13/4011z13/1z29/100008z41/3z107/8z26/2z137/1z543/4z434/408z13/4z467/4z579/2z137/4z49/",
    "2z29/4z152/8z165/80000006z35/4z332/2z496/82z183/2004000004z99/40000004z15/10000000014",
    "z84/4z346/2z721/2z35/2z943/4z1483/1z648/804004z433/4z198/8z942/2z47/1004z13/2z41/1z16",
    "/4z158/8z179/8z22/4z13/2z469/200000000024z107/4z10/2z254/54z374/10001000001z11/8z93/1",
    "06088z22/31z83/1z321/4z210/94001010009z12/1z267/4z368/102z1702/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0120 : QuadLayer := (.leaf (sunMask% [
    "4z833/2004z105/4z20/1z306/1z106/4z2210/4z1366/4z358/2002z24/2z408/22z24/6z19/2z169/8z",
    "109/11z47/4z169/4z27/4z16/4z163/1z314/1z48/2z404/88z24/8z17/10002z268/10000000006z46/",
    "1z317/4z367/8z26/21z37/8400002z130/4z34/2z183/4z108/8z818/80000000002z97/1z1699/4z15/",
    "1z1093/11z43/2z173/4z46/1z402/8z160/2z218/8z774/200008z20/2z83/8z746/4z13/40208z107/1",
    "z16/400004z177/2z121/4z327/8006z42/4z25/4z130/8z124/8z1223/4z425/1z128/8z106/20400000",
    "00001z21/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0121 : QuadLayer := (.node layer6_2_part_0119 layer6_2_part_0120)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0122 : QuadLayer := (.node layer6_2_part_0118 layer6_2_part_0121)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0123 : QuadLayer := (.node layer6_2_part_0115 layer6_2_part_0122)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0124 : QuadLayer := (.node layer6_2_part_0108 layer6_2_part_0123)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0125 : QuadLayer := (.node layer6_2_part_0093 layer6_2_part_0124)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0126 : QuadLayer := (.node layer6_2_part_0062 layer6_2_part_0125)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0127 : QuadLayer := (.leaf (sunMask% [
    "2z1470/4z341/4z325/2z2584/8z600/1000002z57/2z50/4z108/8z107/1z171/8z583/4z547/4z3002/",
    "8z42/1z108/2z1304/2z178/1z976/2z134/2z2422/4z162/2z539/1z2863/4z59/4z662/8z433/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0128 : QuadLayer := (.leaf (sunMask% [
    "2z271/4z262/400001z650/8z389/1z39/8z54/2z15/2z22/4z69/4z15/4z3354/2z448/4z541/1z2266/",
    "1z612/4z55/1z3382/4z1992/4z3659/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0129 : QuadLayer := (.node layer6_2_part_0127 layer6_2_part_0128)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0130 : QuadLayer := (.leaf (sunMask% [
    "101z70/4z92/2z14/2z200/4z48/10060080010048z44/2008002z11/80000000002z190/8z16/4z467/8",
    "z11/4z317/404z71/2z141/4z71/8z361/2z106/2z436/2z194/2z128/10001z346/4z192/104z14/8z70",
    "/1z154/8z10/1z30/1z244/8z31/2z96/2000004z26/1z96/2z47/1z724/1z93/1z504/2z110/200408z4",
    "6/100810000001z855/8z58/2z37/8z87/2z422/2z742/2z353/102z54/2z19/4z161/1z94/2z533/4z12",
    "0/1z184/8z19/2z217/802z18/4z1301/2z16/8z13/4z38/1z208/1z108/2z360/1z217/48000004z25/2",
    "z177/2z296/100000008z352/8z1051/2z807/2z1134/1z1246/2z157/8z76/1z523/2z28/4z489/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0131 : QuadLayer := (.leaf (sunMask% [
    "2z89/8z127/8z283/4008z19/4z216/2z1468/1z270/1z38/4z12/800004041z15/2z194/80000004z157",
    "/24z215/4z758/4z438/8z430/40048z10/2z201/100104z10/8z2029/2z74/1z272/1z43/1z261/8408z",
    "16/4z53/2z194/2z22/8z359/2004z60/2z1805/1z160/4z325/4z54/4z330/1z64/2z205/4z288/1z196",
    "/8z1055/4z250/8z27/1z26/8z161/2z54/1z29/1z130/8z216/2000002z11/1z314/c040000004000008",
    "z88/1z547/200001000001z1062/1z774/40000008z423/8z75/8z334/140880104008z12/4z40/2z16/8",
    "z1887/1z23/104z505/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0132 : QuadLayer := (.node layer6_2_part_0130 layer6_2_part_0131)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0133 : QuadLayer := (.node layer6_2_part_0129 layer6_2_part_0132)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0134 : QuadLayer := (.leaf (sunMask% [
    "4z443/2z13/4z28/2z264/8108z71/40800000108z186/1z180/1z87/8z34/4z648/1z224/4z108/88201",
    "z11/304z11/410001z20/9z382/8z201/4z10/2z16/8z168/1z31/8z204/4z337/1z343/1z123/2z368/4",
    "z266/1002z13/8z26/8z435/8z673/8z35/1z513/8z29/8z40/4z25/4z2442/208z40/8z172/8z422/200",
    "0800000001z59/2z132/8z410/4z139/4z18/4z123/8z31/2z292/2z32/1z167/4z46/4z172/41z42/8z4",
    "80/80001z308/8z11/1000008z100/1z68/2z246/8z117/8z719/1z108/4004z535/1z1036/8z489/1z49",
    "/1z186/2000000400002z12/4z216/1z888/2z504/8z39/4z197/8z695/1z601/8z587/1z792/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0135 : QuadLayer := (.leaf (sunMask% [
    "1z76/4z1060/8z16/2z40/800001z75/8z364/1z64/1z140/2001020008z67/4z1060/4z125/2z99/4z20",
    "9/4000000002z437/1z77/1z1949/4z556/2z203/2z1547/4z82/1z568/1z168/12z46/2z641/8z216/28",
    "000000000401z204/a0000000001002z434/2z663/4z94/4z216/2004z234/40000002z189/1z14/c1040",
    "1z26/8z1795/1z955/40001000000042000000008z399/1z24/4z606/2z50/1000080000000004z202/4z",
    "228/2z27/8z21/2z126/1z40/8z27/8z497/800002000008z331/4z273/1z41/802z385/1012000001224",
    "z44/2z14/1z14/4z1927/1z45/4z440/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0136 : QuadLayer := (.node layer6_2_part_0134 layer6_2_part_0135)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0137 : QuadLayer := (.leaf (sunMask% [
    "1z2151/4z24/1z434/1z17/8z47/1z260/8z3133/4z127/2z88/1z236/1z305/8z1324/4z1993/8z680/1",
    "z24/4z1399/8z141/4z108/8z342/2z1046/2z329/8z289/4z1262/2z2573/1z258/1z52/4z1963/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0138 : QuadLayer := (.leaf (sunMask% [
    "8z304/1z20/4z28/4z663/2z538/1z802/4z479/4z606/4z65/4z605/8z11/2z28/2z5122/8z1554/4z21",
    "/1z164/1z486/2z3695/1z2137/8z3142/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0139 : QuadLayer := (.node layer6_2_part_0137 layer6_2_part_0138)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0140 : QuadLayer := (.node layer6_2_part_0136 layer6_2_part_0139)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0141 : QuadLayer := (.node layer6_2_part_0133 layer6_2_part_0140)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0142 : QuadLayer := (.leaf (sunMask% [
    "2z1133/1z108/4z1246/8z67/8z33/2z83/2z29/4z194/4z12/2z17/2z154/8z30/1002z77/8z139/8z54",
    "0/8z129/1z208/2z630/110100801z93/1z115/4z142/6z733/100000028000002002z329/4z1830/8z10",
    "8/1z107/2z12/1z93/104z30/2z1194/20000004z71/4z36/8z71/8002z38/8z21/8z1143/4z749/2z542",
    "/4z10/2z2609/1z650/8z130/2z368/8z3395/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0143 : QuadLayer := (.leaf (sunMask%
      ["4z5563/2z1006/1z188/1z2500/4z675/4z86/4z5320/1z286/8z3946/4z433/2z126/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0144 : QuadLayer := (.node layer6_2_part_0142 layer6_2_part_0143)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0145 : QuadLayer := (.leaf (sunMask%
    ["8z3081/2z463/2z3707/4z1304/2z590/1z259/2z168/8z1077/2z2254/4z2293/4z3943/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0146 : QuadLayer := (.leaf (sunMask% [
    "1z122/1z94/5z2794/8z192/8z1842/2z12/2z773/8z635/11z1617/8z827/2z521/2z502/20003z36/2z",
    "393/20002z36/4z176/8z40/8z1586/1z87/1z31/4z223/2z20/8z801/8z115/4z350/20002z430/28002",
    "z36/400000002z167/1z1119/1z1176/202z1833/2000200000001z208/1z321/4z1385/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0147 : QuadLayer := (.node layer6_2_part_0145 layer6_2_part_0146)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0148 : QuadLayer := (.node layer6_2_part_0144 layer6_2_part_0147)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0149 : QuadLayer := (.leaf (sunMask%
      ["800008z25/2z2295/4z759/8z1295/2z2825/2z5867/2z1122/8z346/4z500/2z3074/4z543/8z145/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0150 : QuadLayer := (.leaf (sunMask% [
    "2z869/8z3187/2z132/2z12/1z70/1z17/8z1505/1z855/4z1082/2z51/8z1470/4z1520/1z34/1z3251/",
    "1z546/4z316/2z129/108z15/2z69/8z21/1z170/88z105/1z29/4z83/2z259/4z882/8z73/4002z18/8z",
    "198/8z453/22z39/8z156/22z956/2z1064/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0151 : QuadLayer := (.node layer6_2_part_0149 layer6_2_part_0150)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0152 : QuadLayer := (.leaf (sunMask% [
    "48z19/1z305/4z2232/2z640/8z28/8z298/2z543/4z245/2z200/2z349/8z23/9z1163/41z18/4z1956/",
    "1z2018/2z2600/4z943/2z199/4z689/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0153 : QuadLayer := (.leaf (sunMask% [
    "4z427/4z125/4z205/220000000001z4750/100008z46/4z165/4z3206/2z2169/1z1883/2z804/2z2639",
    "/4004z1121/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0154 : QuadLayer := (.node layer6_2_part_0152 layer6_2_part_0153)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0155 : QuadLayer := (.node layer6_2_part_0151 layer6_2_part_0154)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0156 : QuadLayer := (.node layer6_2_part_0148 layer6_2_part_0155)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0157 : QuadLayer := (.node layer6_2_part_0141 layer6_2_part_0156)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0158 : QuadLayer := (.leaf (sunMask%
      ["4z537/4z1725/4z4871/a000000001z3909/2z7116/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0159 : QuadLayer := (.leaf (sunMask% [
    "8z312/1z325/68z11/a008z146/800002cz54/3000002002z92/1z257/8z83/2z2625/102z1779/2z534/",
    "2z14/2z285/4z71/4z46/4z210/4z86/1z543/2z358/8z55/1z318/1z167/1z456/4040000000012z13/8",
    "z16/2z1505/1z807/100000400000008z99/4z52/4z43/50100001z67/68z11/a010000004z140/41z99/",
    "8z61/3z118/4008z183/8000000008z105/2z47/4z237/8z1538/4002z34/6z14/802z103/1z88/1z719/",
    "2z389/18z55/4z609/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0160 : QuadLayer := (.node layer6_2_part_0158 layer6_2_part_0159)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0161 : QuadLayer := (.leaf (sunMask% [
    "1z82/4z95/2z15/4004z19/2z2134/4z874/4z286/1z1599/8z216/8z105/2z4855/1008z4670/4z3010/",
    "2z376/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0162 : QuadLayer := (.leaf (sunMask%
      ["2z2934/2z1307/8z3011/2z307/802z48/1z23/2z636/2z3270/2z3925/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0163 : QuadLayer := (.node layer6_2_part_0161 layer6_2_part_0162)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0164 : QuadLayer := (.node layer6_2_part_0160 layer6_2_part_0163)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0165 : QuadLayer := (.leaf (sunMask% [
    "4z742/1z983/8z5331/4z888/8z4300/2z720/8z366/8z1877/88z41/808z171/4z30/2z156/1z1436/1z",
    "58/2z1435/4z141/1z1457/1z382/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0166 : QuadLayer := (.leaf (sunMask%
      ["2z675/2z203/8z4665/4z8375/4z490/15z48/801z890/8z957/2z3023/1z349/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0167 : QuadLayer := (.node layer6_2_part_0165 layer6_2_part_0166)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0168 : QuadLayer := (.leaf (sunMask% ["8z179/8z1277/8z5770/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0169 : QuadLayer := (.leaf (sunMask% [
    "8z218/1z2254/4z3207/4z42/2z965/4z286/1z2066/8z389/8z1675/4z110/114z104/4z655/az36/4z7",
    "1/4z475/2z43/4z395/2040001z36/800000000040000000028z47/20002z55/1z710/4z108/1z1459/4z",
    "59/4z2171/8z55/4z28/2z553/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0170 : QuadLayer := (.node layer6_2_part_0168 layer6_2_part_0169)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0171 : QuadLayer := (.node layer6_2_part_0167 layer6_2_part_0170)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0172 : QuadLayer := (.node layer6_2_part_0164 layer6_2_part_0171)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0173 : QuadLayer := (.leaf (sunMask% [
    "4z1769/8z1524/1z34/8z1526/1z333/2z489/1z326/8z453/2z197/4z39/2z1735/4z118/1z39/100000",
    "4z216/1z485/2z1424/8z392/8z41/8z760/42z606/8z3106/4z2296/1z350/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0174 : QuadLayer := (.leaf (sunMask% [
    "4z1739/4z979/8z942/8z759/2z982/4z104/1z416/8z126/2z77/2z13/404z202/1z139/200004z34/20",
    "000000004z216/8z19/98z185/2z109/4z209/2z35/1z21/1z194/1z48/4z1383/4z1370/8z310/80008z",
    "104/1z64/1028z48/8z28/1z27/2z146/208z279/8z167/1z49/1z217/4z1021/2z45/4z200/1z201/8z3",
    "12/2z10/4z14/4002z10/82z18/30000008z172/2z18/8z22/202z154/4z55/2z114/1z106/2z596/6z17",
    "6/8z43/208z283/4z404/1z77/8z248/8z420/1z57/8z32/1z109/2z16/4000001z371/100001z29/4000",
    "2z99/1z53/1z152/2z39/2z175/41z10/2z111/2z51/4z129/1z35/8z361/1z774/4z73/1001z10/4z20/",
    "44z709/1z217/8z161/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0175 : QuadLayer := (.node layer6_2_part_0173 layer6_2_part_0174)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0176 : QuadLayer := (.leaf (sunMask% [
    "8z4942/2z649/8008z17/2z295/1z57/4z373/2z1099/2z719/4z683/2z106/2z573/4z11/2z1255/1z23",
    "/2z845/1z23/202z22/4z518/4z301/1z23/2z33/1z60/8z3000/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0177 : QuadLayer := (.leaf (sunMask% [
    "1z25/18z111/4z101/8z149/8010002z213/20000104z35/4z25/2208z144/49004z52/48z13/2z36/100",
    "08z67/4z259/4z61/1z50/1z2433/400000001z385/4z44/4z153/20004z53/400008z498/2z1716/8z19",
    "2/2z14/2000000004z198/80000000004z442/1z670/4z329/8z428/12z91/2z80/1z293/21z31/8z135/",
    "4z320/2000002z190/1z60/28z71/2z198/4z578/2z483/4z19/8z1200/8z790/1000004z23/100000000",
    "04z407/8z1256/2z83/2z285/2z1218/1z129/4z44/4z298/8z791/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0178 : QuadLayer := (.node layer6_2_part_0176 layer6_2_part_0177)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0179 : QuadLayer := (.node layer6_2_part_0175 layer6_2_part_0178)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0180 : QuadLayer := (.leaf (sunMask%
      ["2z3034/1z125/4z970/1z3246/8z2526/2z97/4z7303/8z303/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0181 : QuadLayer := (.leaf (sunMask% [
    "4z325/2z55/8400000002z3740/1z910/1z5002/1z57/200cz17/8z525/2z870/8z321/2010404z13/104",
    "z39/101z15/2z32/8z57/202z15/4z575/8z46/4z169/2z324/2z284/2z296/8z107/1040001z1111/8z1",
    "664/8z677/1z158/4z77/4z1159/2z108/4z69/4000002z423/8z107/1z259/104z108/8z651/2z54/2z2",
    "8/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0182 : QuadLayer := (.node layer6_2_part_0180 layer6_2_part_0181)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0183 : QuadLayer := (.leaf (sunMask%
    ["8z1838/4z5442/1z43/1z5438/802z3173/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0184 : QuadLayer := (.leaf (sunMask%
      ["8z11131/4z207/24z713/8z56/8z2925/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0185 : QuadLayer := (.node layer6_2_part_0183 layer6_2_part_0184)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0186 : QuadLayer := (.node layer6_2_part_0182 layer6_2_part_0185)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0187 : QuadLayer := (.node layer6_2_part_0179 layer6_2_part_0186)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0188 : QuadLayer := (.node layer6_2_part_0172 layer6_2_part_0187)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0189 : QuadLayer := (.node layer6_2_part_0157 layer6_2_part_0188)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0190 : QuadLayer := (.leaf (sunMask% [
    "8z35/4z330/2z36/44002000000002001z217/4z556/2z275/8z398/4z19/2z215/8z202/4z108/8z135/",
    "8z74/1z21/2z335/4z408/10002z382/8z370/8z1618/1z66/4z36/810az32/1z10/4z91/24z13/808z30",
    "8/11z148/4z81/1082z283/4z71/1z28/2z22/2z241/4z1806/4z16/10000002z19/8z279/1z24/21z165",
    "/8z177/2004z407/4z241/801z58/2z118/az10/8z27/2z171/211z43/2z81/2z185/4z57/1z175/401z2",
    "30/8z25/1z477/8z95/2z51/20000000004z178/21z393/1z37/4z498/4z162/1z1199/1z478/2z488/84",
    "z220/1z47/18z155/400041z247/4z1380/88000008z52/28002z185/3z24/2z2185/1z213/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0191 : QuadLayer := (.leaf (sunMask% [
    "4z566/8z846/81z279/4z10/4z110/8z68/4z869/2z827/1z855/1z543/2z811/4z89/az19/8z17/94z14",
    "/29008z177/2z18/1z14/8z357/1z64/6z10/1z202/14z13/2z153/4z48/2z220/8z10/4z96/2z1160/8z",
    "1644/2z216/18z20/1z304/2z384/1z12/2z427/2z17/2z44/8z384/4z650/1z65/8z40/2z503/1z19/44",
    "002z15/8z23/1z122/8z188/2z57/2z133/4z48/108z32/8z39/1z440/1z393/2z178/2z152/1z787/4z1",
    "1/8z214/8z28/202z188/8z245/4z1008/2000008z108/140001z29/1004z251/8z26/1z584/4z166/41z",
    "832/2z305/84000008008z24/8z30/4z48/1z177/1z216/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0192 : QuadLayer := (.node layer6_2_part_0190 layer6_2_part_0191)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0193 : QuadLayer := (.leaf (sunMask% [
    "2z11/2z55/8z11/10000004z32/8008z52/1z361/2008005z10/2008z53/4z90/18z13/10001z144/4z10",
    "/1z16/4z31/2z645/1z108/8000001z29/2z29/1z289/4z95/4z353/1z68/402z1116/8z334/4z352/4z3",
    "20/8z11/4z1489/8z650/1z3914/1z227/9z31/2z374/2z680/4z1411/18z31/6z1304/4z529/10012z37",
    "/4z66/21z17/2z177/8008008z33/808z633/2z3694/88z265/8z186/8z176/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0194 : QuadLayer := (.leaf (sunMask% [
    "1z57/2z163/8z284/8z21/4z50/1z34/1z38/1008z105/30100000000010400001z13/804z241/2z484/8",
    "08z56/4z60/10000001z196/2z24/4z861/4z216/18z940/8z540/42002z141/82z661/1z75/8z31/2z90",
    "/1z86/1z123/1z331/1z99/1z150/1z10/4z216/5z426/2z24/2008z186/1z834/4z2785/2z148/8z427/",
    "2z217/8z114/2z64/8z459/2z10/8z41/8z281/1z56/8z37/4z15/42z199/1z69/1z324/1z171/6z156/2",
    "z542/8z270/200002z547/2z275/8z48/200004z102/8z16/8z457/4001z33/az27/2z241/8z23/4z101/",
    "1z10/1z27/2z593/8z52/1z205/2z525/1z43/2z174/2z1937/82z324/4z20/2z388/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0195 : QuadLayer := (.node layer6_2_part_0193 layer6_2_part_0194)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0196 : QuadLayer := (.node layer6_2_part_0192 layer6_2_part_0195)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0197 : QuadLayer := (.leaf (sunMask% [
    "2z1744/8z465/8z1598/2z61/2z258/4z889/8z48/4z51/10200001z1190/4z3299/1z213/4z1024/1z27",
    "9/4z129/1z461/8z190/4z215/2z2541/8z66/2z40/1z395/1z472/210042z107/8z11/1z93/4z689/8z7",
    "0/2z25/1z1405/8z1427/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0198 : QuadLayer := (.leaf (sunMask% [
    "1z11813/1z434/1z2507/2z94/2z14/1z33/8z238/4254z807/801z19/4z26/2z493/2z919/4z924/1z12",
    "68/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0199 : QuadLayer := (.node layer6_2_part_0197 layer6_2_part_0198)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0200 : QuadLayer := (.leaf (sunMask%
      ["14z1506/4z3674/4z1181/1z343/4z5723/2z259/8z500/1000002z149/1z2963/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0201 : QuadLayer := (.leaf (sunMask%
      ["2z20/82z351/4z123/8z748/402z1296/4z7895/24z4566/1z622/8z4423/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0202 : QuadLayer := (.node layer6_2_part_0200 layer6_2_part_0201)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0203 : QuadLayer := (.node layer6_2_part_0199 layer6_2_part_0202)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0204 : QuadLayer := (.node layer6_2_part_0196 layer6_2_part_0203)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0205 : QuadLayer := (.leaf (sunMask% [
    "8z1009/2z278/8z749/8z431/2z19/1z367/4z14/8204z48/1z879/4z187/8z19/4z35/100003z2092/8z",
    "136/2z10/108z1066/400000008000001000002z88/8z19/8z10/21z242/1z1398/100144z27/2082z27/",
    "4z25/1z347/104z84/1z341/1z220/4z32/8z172/8z1536/4z108/8z229/1z451/4002z18/418z28/8z78",
    "/3z40/8z316/4z729/8z1040/8z1844/1z318/4z12/8z380/4z919/8001z212/1z106/40040408z42/41c",
    "00000001z31/4000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0206 : QuadLayer := (.leaf (sunMask% [
    "4z1624/4z109/2z2386/10000420000008z129/1z14/1z281/4z944/4z79/8z2064/8z109/8z467/2z509",
    "/2z108/2z78/4001z24/80cz1910/1z1132/8z1659/4z515/4z80/81z26/8z28/8z48/10106z24/83z28/",
    "1z11/8z2654/4z727/4z1781/4z181/1z113/8z107/1z371/8z43/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0207 : QuadLayer := (.node layer6_2_part_0205 layer6_2_part_0206)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0208 : QuadLayer := (.leaf (sunMask% [
    "1z555/2z463/8z73/100000004z1624/8z869/8z431/2z216/8z429/1z158/8z2622/2z456/41888z14/2",
    "z12/80013z144/8z54/84z15/4002z32/109z687/8001z94/800010000000052z65/80001z37/cz2846/2",
    "z375/8z243/4z543/8z407/6z54/4z16/1z685/8z39/2z108/44008z26/1z78/81z28/1z394/2z639/8z9",
    "2/2z54/2z1567/22z104/20000800001242z65/80000002z2337/8z239/1z210/1004z65/880021z13/8z",
    "23/8z62/1z44/14z43/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0209 : QuadLayer := (.leaf (sunMask% [
    "8z1460/22z24/11z296/8001z26/az40/1z48/8001z14/1z310/8z434/8z93/1001200000008001z14/9z",
    "37/4z39/12000400000010002z14/2z89/20004z14/4z89/40008z13/88z34/1z1951/4z29/2z48/4z41/",
    "4z66/9z41/8z778/4z21/12z25/9z41/8z47/80012z13/12z40/1z66/2z93/4z13/44z19/4z18/4z2037/",
    "4z515/2z14/2z53/1000008z35/1z339/844z32/8z783/20420004z14/4010800000020004z13/84z33/8",
    "z43/28001000000040008200040000000008z56/8z25/8z24/14z32/200000002z17/10002z42/8268z38",
    "/104z775/1z49/14240008z23/20000400000002z10/10002z32/20004z14/4z52/20004z51/8z107/1z2",
    "869/8z2537/40008z25/48z40/4z66/az59/8001z44/1000000002z42/108001z51/2z89/20004z14/4z1",
    "08/az40/100"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0210 : QuadLayer := (.node layer6_2_part_0208 layer6_2_part_0209)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0211 : QuadLayer := (.node layer6_2_part_0207 layer6_2_part_0210)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0212 : QuadLayer := (.leaf (sunMask% [
    "4z653/8z1104/2z392/8z43/4z31/1z38/4z288/4z815/2z106/1z84/21z44/804z29/611z14/84z12/42",
    "0001z1016/2040042z24/108z292/1z137/801z40/1z104/2z41/1z65/2z1956/8z1367/8z330/8z17/8z",
    "78/2z28/1z719/21z61/1z2109/48z19/4z306/108z417/4z668/az32/8z34/8z10/4z2242/2z320/8z28",
    "9/6001z215/1z108/2z543/4z570/8z188/9008z31/2z356/2z41/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0213 : QuadLayer := (.leaf (sunMask% [
    "4z3811/8z648/11z62/1z372/8z11/4z174/808z137/1z977/1z338/4z95/1z188/8z132/400009z78/2z",
    "893/4z459/1z110/2z234/2z655/2z21/4z195/8z4088/4z86/8z813/8z293/8z60/1z157/4z302/8z63/",
    "1z952/4z868/2z836/8z215/2z2060/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0214 : QuadLayer := (.node layer6_2_part_0212 layer6_2_part_0213)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0215 : QuadLayer := (.leaf (sunMask% [
    "4z357/2z543/4z510/1z28/4z2059/8z653/102z70/210002z684/1z369/8z115/8z645/8z760/401z168",
    "/8z41/48z1368/2z1166/4z590/1z33/8z146/2z105/4z543/8z386/2z157/2z62/1z2219/1z107/4z245",
    "/4z437/1z275/1z241/8z95/4z332/2z1452/2z1187/2z624/1z108/204z25/1z729/810802z28/c2008z",
    "34/8z16/2z240/1z102/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0216 : QuadLayer := (.leaf (sunMask%
      ["8z50/2z2336/4z1285/8z1341/2z6914/4z1885/2z1052/4z2717/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0217 : QuadLayer := (.node layer6_2_part_0215 layer6_2_part_0216)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0218 : QuadLayer := (.node layer6_2_part_0214 layer6_2_part_0217)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0219 : QuadLayer := (.node layer6_2_part_0211 layer6_2_part_0218)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0220 : QuadLayer := (.node layer6_2_part_0204 layer6_2_part_0219)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0221 : QuadLayer := (.leaf (sunMask% [
    "1z1089/8z37/1z2579/4z61/1002z43/8z1304/8z279/8z45/4z2017/1z330/8z106/8z370/1z3494/8z2",
    "41/8z1018/4z851/101z541/2z1472/1z1652/1z43/8z51/4z694/2z91/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0222 : QuadLayer := (.leaf (sunMask% [
    "4z2730/2z1268/1z1110/2z1546/4z158/8z351/1z33/8z12/2z37/8z1313/4z3603/4z1846/4z434/8z3",
    "25/44z1727/4z839/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0223 : QuadLayer := (.node layer6_2_part_0221 layer6_2_part_0222)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0224 : QuadLayer := (.leaf (sunMask%
    ["4z4423/8z2416/4z6749/1008z3229/1z572/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0225 : QuadLayer := (.leaf (sunMask% [
    "8z1042/4z868/11z2786/4z825/8z435/2z761/1z11/2z1263/1z473/14z108/8z2787/8z1586/4z486/1",
    "z1988/4z440/8z1010/8z1804/4z615/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0226 : QuadLayer := (.node layer6_2_part_0224 layer6_2_part_0225)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0227 : QuadLayer := (.node layer6_2_part_0223 layer6_2_part_0226)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0228 : QuadLayer := (.leaf (sunMask% [
    "4z19/2z53/4z434/4z36/1z22/2z316/8z61/8z41/14z33/1z358/8z1568/8z220/2z22/2z348/2z171/6",
    "z28/8z61/1z107/22z45/2z348/4z29/40000000002z267/2z56/12z41/1z65/44z16/1z22/1z640/8z43",
    "4/8z672/2000081z20/8z48/2z28/1z131/8z410/2z824/1z46/4z24/4z36/2000001011000000008z22/",
    "8z1312/1z132/8z1517/8z257/4z501/81z49/4z26/4z532/1z561/1z24/8z137/8z127/4z168/8z165/2",
    "z10/8z312/4z12/cz17/4z307/8z227/4z76/200010000008000000000az326/8z16/8z171/2z41/4z111",
    "/4z714/22z61/1z53/2z158/2z49/1z72/8002z822/2z325/21z16/8z836/1z312/4z661/1z61/20003z4",
    "6/1z20/8z11/200"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0229 : QuadLayer := (.leaf (sunMask% [
    "8z72/4z148/4z349/1z51/8z141/8z21/2z3550/4z88/2z29/4z34/1z47/4z25/a1z26/21100002000004",
    "0000001z414/211000000000440000001z88/4z10/20000084z49/8z12/8z425/8z693/8z65/4z27/8z12",
    "90/1z215/404z382/1008z48/2z16/804z15/22z20/2z383/8z133/10004z463/8z79/4z2682/2z22/210",
    "0002z934/4z198/1008z24/100002z22/102z1092/1z429/8z105/12z80/4z365/2z97/2z2717/8z377/8",
    "z67/1z1750/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0230 : QuadLayer := (.node layer6_2_part_0228 layer6_2_part_0229)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0231 : QuadLayer := (.leaf (sunMask% [
    "8z221/201z71/cz33/8z291/41008z356/1z73/40008z32/1z450/8z382/1008z39/100008z508/4z609/",
    "1z1016/1z315/2z301/8z132/2z10/8z26/2z375/4z50/8z88/1z27/4z291/2z46/1z418/4z79/2z157/8",
    "z27/8z171/2z217/8z213/4z111/4z332/8z505/8z200/100000002000008000004z632/8z116/500004z",
    "103/340011z32/2z45/12z1438/8z1457/8z392/1z425/2z39/1z400/12z993/8z200/1z327/2z207/4z2",
    "80/8z270/2z54/8z1503/848z168/1z12/28z22/8z54/1z25/80005z758/4z240/2z118/8001z234/1z90",
    "1/az32/8z521/1z22/4z13/4z34/2z108/4z46/4005z46/1z11/8z19/4000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0232 : QuadLayer := (.leaf (sunMask% [
    "801z28/2z252/8z45/8z222/2z21/2z47/1z39/8z217/bz19/1z83/1z63/4084000081022z28/40000004",
    "008z203/18z10/8z15/2004z307/1z109/4z122/4z51/1z1085/2z32/1z214/2z29/2z591/2z2636/4z12",
    "78/8z639/4z69/4z485/4z38/1z1530/1z209/8z389/2z44/8z12/4z347/2z339/4z555/8108000042z38",
    "/8z154/1z545/4z13/8040002z40/6z1426/1z27/1z68/2z444/2z99/8z214/4z1294/1z337/8z34/1z25",
    "0/2z1353/4000004z1768/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0233 : QuadLayer := (.node layer6_2_part_0231 layer6_2_part_0232)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0234 : QuadLayer := (.node layer6_2_part_0230 layer6_2_part_0233)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0235 : QuadLayer := (.node layer6_2_part_0227 layer6_2_part_0234)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0236 : QuadLayer := (.leaf (sunMask%
      ["8z2253/4z803/8z1417/1z1430/8z521/8z984/1z458/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0237 : QuadLayer := (.leaf (sunMask% [
    "4z50/2z650/400008z12/20004z1782/2z203/4z85/2z2799/1z292/1z360/2z65/800000001z1188/2z3",
    "378/4z3525/4z2732/2z3205/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0238 : QuadLayer := (.node layer6_2_part_0236 layer6_2_part_0237)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0239 : QuadLayer := (.leaf (sunMask% [
    "8z99/8z791/2z1957/8z5124/1z13/4z875/8z256/4z2459/2z295/8z1220/8z325/4z152/8z63/1z3887",
    "/8z183/40004z44/4z11/4z189/82z25/1z259/1z51/8z1446/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0240 : QuadLayer := (.leaf (sunMask% [
    "8z630/2z129/4z173/4z1461/200000008z312/1z157/1z65/4z1700/8002z94/200000000010004z20/2",
    "z507/8z325/420000000001z3395/2z650/8z1528/4z839/22z364/2z2265/2z112/8001z419/4z420/4z",
    "520/4z12/40000000002z302/200200000000020000000001z1827/2z257/8z556/5z174/1z421/8z10/1",
    "080000000004z812/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0241 : QuadLayer := (.node layer6_2_part_0239 layer6_2_part_0240)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0242 : QuadLayer := (.node layer6_2_part_0238 layer6_2_part_0241)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0243 : QuadLayer := (.leaf (sunMask%
      ["4z9344/1z1507/8z581/2z758/1z873/8z116/8z1965/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0244 : QuadLayer := (.leaf (sunMask% [
    "1z685/4z1699/2001z1427/2z732/4z3694/2z382/1z111/8z1027/8z3274/4z176/4z39/1z108/2z3327",
    "/1z40/2z314/4z598/4004z63/20002z960/2008z10/4z1002/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0245 : QuadLayer := (.node layer6_2_part_0243 layer6_2_part_0244)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0246 : QuadLayer := (.leaf (sunMask% [
    "1z141/4z108/8z3672/2z325/1z1519/1z78/8z196/8z1006/4z265/40001z36/10008z1371/4z81/408z",
    "3618/1z2414/1z3541/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0247 : QuadLayer := (.leaf (sunMask% [
    "408z514/8z2610/8z772/2z455/2z1931/8z620/12z363/1z326/8z42/8z82/1z1395/2z80/8z2707/200",
    "00800001z13/2z84/40001z538/280000000004z314/1z1435/8z521/100002001008z315/80001000004",
    "z235/12z621/1z123/1z1109/cz191/8z102/4z686/8z1154/140000800002z813/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0248 : QuadLayer := (.node layer6_2_part_0246 layer6_2_part_0247)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0249 : QuadLayer := (.node layer6_2_part_0245 layer6_2_part_0248)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0250 : QuadLayer := (.node layer6_2_part_0242 layer6_2_part_0249)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0251 : QuadLayer := (.node layer6_2_part_0235 layer6_2_part_0250)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0252 : QuadLayer := (.node layer6_2_part_0220 layer6_2_part_0251)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0253 : QuadLayer := (.node layer6_2_part_0189 layer6_2_part_0252)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0254 : QuadLayer := (.node layer6_2_part_0126 layer6_2_part_0253)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0255 : QuadLayer := (.leaf (sunMask% [
    "1z482/208z91/4z77/2z29/1z312/8z13/4z858/2z2936/2z794/4z85/8z205/4z73/1z250/1200000000",
    "02z206/4z217/8z292/8z1239/9001z431/8z240/2z2054/4z2226/4z279/2z1288/8z325/4z398/4z325",
    "/2z1946/2z44/1z11/2z304/8z227/1z106/24004z432/2z1416/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0256 : QuadLayer := (.leaf (sunMask% [
    "4z747/8z652/4z281/8z2628/2z32/2z4570/8z422/1z107/2z325/1z1084/2z3484/1z103/48z979/1z6",
    "53/4z542/8z2388/1z346/2z867/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0257 : QuadLayer := (.node layer6_2_part_0255 layer6_2_part_0256)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0258 : QuadLayer := (.leaf (sunMask% [
    "4z106/208z23/1008z194/2z99/41z16/8z107/1z322/4z202/9z123/4z80/4z27/8z406/4z41/8z79/8z",
    "224/8z317/1z1659/4z760/2z434/2z412/4z1968/2z108/4z1481/208z11/1z25/1z1496/4z1052/2z10",
    "1/1z67/4z2745/4z84/1z161/4z406/4z10/8z18/8z53/420000008z649/2z1104/2z85/8z85/4z203/1z",
    "27/2z85/8z951/8z1804/4z111/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0259 : QuadLayer := (.leaf (sunMask% [
    "1z72/2z604/4z25/8z20/4z86/1z348/82z432/402z142/1z829/4z89/1z219/4z1012/4z650/2z350/1z",
    "193/2z673/1004z59/4z445/4z406/20cz25/4z35/2z288/4z62/2z51/10000000001z153/2z599/4z216",
    "/1z435/8z407/808z439/102z832/2z61/4z683/1z328/1z543/2z40/2z1348/4z566/2z689/4z68/1z40",
    "/4z47/8z191/8z13/8z32/1z64/4z81/1z129/8z62/84z53/20000108z1231/4z1413/8z276/2z10/4z26",
    "2/81z20/4z28/2z13/2z151/2z369/2z55/8z710/4z385/8z176/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0260 : QuadLayer := (.node layer6_2_part_0258 layer6_2_part_0259)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0261 : QuadLayer := (.node layer6_2_part_0257 layer6_2_part_0260)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0262 : QuadLayer := (.leaf (sunMask% [
    "2z324/1z69/4z1811/8z1237/184z324/8z426/2z2510/1z859/1z1815/4z40/200001004z100/8z629/2",
    "z21/2z485/4z157/140000001z317/8z217/2z495/8z1026/1z493/8z392/4z835/1z108/2z1106/8z325",
    "/4z1304/4z323/2z654/8z333/8z483/2z56/2z760/308z326/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0263 : QuadLayer := (.leaf (sunMask% [
    "8z156/6z42/8z16/2z97/2z108/6z10/8z1739/8z209/2z1620/4z1974/4z1033/1z54/8z356/8z155/2z",
    "238/1z1500/2z20/8z14/1008z301/4z111/9z324/8z109/1z92/1z13/2z312/8z35/8z107/4z1521/1z3",
    "26/8z288/4z1993/1z768/4z87/8z473/1z327/2008z13/1z50/810000002z420/8z352/4z87/8z202/2z",
    "1405/2z13/4z1025/8z295/8z115/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0264 : QuadLayer := (.node layer6_2_part_0262 layer6_2_part_0263)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0265 : QuadLayer := (.leaf (sunMask% [
    "2z650/8z214/2z108/4z1206/4z4216/8z1171/1z1996/8z869/4z1721/2z14/2z2286/2z106/8z871/8z",
    "92/84z990/2z1073/4z1883/4z859/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0266 : QuadLayer := (.leaf (sunMask% [
    "401z36/4z433/82z935/4z75/2z969/2z108/4z621/404z137/8z2750/4z109/4z543/8z44/8z663/4z22",
    "2/4z109/8z926/4z54/8z320/4z53/1z54/8004z653/24z52/2z270/802z129/4z303/1z163/1z160/1z3",
    "13/2088z10/4z47/8z219/8z72/208z320/2z227/8z358/2z512/2z234/1z931/2z1023/4z64/1z46/8z7",
    "5/2z95/1z26/2z301/2z15/4z196/4z52/204z66/10000002000008z239/4z867/2z187/100000001z310",
    "/2z644/8z45/2z980/2z217/9z47/8z13/2z15/4z138/2z194/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0267 : QuadLayer := (.node layer6_2_part_0265 layer6_2_part_0266)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0268 : QuadLayer := (.node layer6_2_part_0264 layer6_2_part_0267)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0269 : QuadLayer := (.node layer6_2_part_0261 layer6_2_part_0268)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0270 : QuadLayer := (.leaf (sunMask%
    ["4z1298/8z21/1z4875/2z6329/4z218/4z3562/1z2055/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0271 : QuadLayer := (.leaf (sunMask% [
    "1z543/2z965/2z777/4z761/8z4159/2z478/8z32/8z1745/102z3621/2z434/2z1411/8z388/8z1898/8",
    "00002z24/8z940/88z18/2z2038/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0272 : QuadLayer := (.node layer6_2_part_0270 layer6_2_part_0271)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0273 : QuadLayer := (.leaf (sunMask% [
    "8008z2816/4z214/2z758/2z441/1008z479/4z4457/1z406/2z885/1z12/8z2905/41z324/2z314/2z25",
    "/1z195/200000041z586/8z1260/8z1726/4z25/2z203/2z765/8z10/4z343/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0274 : QuadLayer := (.leaf (sunMask% [
    "1z311/1z326/8z1559/8z5027/2z288/2z334/4z1165/4z1833/1z683/1z2477/800004z323/2z112/1z5",
    "82/2z4459/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0275 : QuadLayer := (.node layer6_2_part_0273 layer6_2_part_0274)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0276 : QuadLayer := (.node layer6_2_part_0272 layer6_2_part_0275)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0277 : QuadLayer := (.leaf (sunMask%
      ["8z1303/4z4887/4z16/4z7320/8z543/8z2234/4z2062/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0278 : QuadLayer := (.leaf (sunMask% [
    "1z931/1z2872/2z1695/8z419/2z988/10001z2361/10008z2677/2z340/41z2019/2z844/cz107/1z537",
    "/8000003z202/1z11/8z654/2z760/1z202/1z11/8z418/8z16/1z1872/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0279 : QuadLayer := (.node layer6_2_part_0277 layer6_2_part_0278)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0280 : QuadLayer := (.leaf (sunMask% [
    "2z1151/101z1294/2z532/4z10/4z1218/1z4241/4z1280/1z554/1z3297/1z652/4z1736/1z496/8z211",
    "0/6z13/8z549/20000010000008z1488/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0281 : QuadLayer := (.leaf (sunMask% [
    "4z1960/4z165/2z604/4z1302/1z1794/8z1807/2z961/2z91/2z760/1z4277/8z936/20001z335/2z426",
    "/1z3951/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0282 : QuadLayer := (.node layer6_2_part_0280 layer6_2_part_0281)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0283 : QuadLayer := (.node layer6_2_part_0279 layer6_2_part_0282)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0284 : QuadLayer := (.node layer6_2_part_0276 layer6_2_part_0283)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0285 : QuadLayer := (.node layer6_2_part_0269 layer6_2_part_0284)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0286 : QuadLayer := (.leaf (sunMask% [
    "8z333/1z209/4z96/az14/48z1392/4018z70/4z267/104z34/1z55/4009z17/8z24/2010002z11/4z11/",
    "601z34/2004000000004040400000002z17/402z12/4z122/1z35/4z40/4z337/az141/1z22/9z17/8z22",
    "/8z85/2z33/1z98/10000008z710/1z288/2z36/18z70/4z361/4z109/3z48/4z153/8z12/2z49/1z3771",
    "/2000080000010000000008z86/101z990/4z424/18z24/20104z102/2z62/12z361/1z118/80000008z5",
    "9/8z12/40004z149/4z98/4z483/8z23/8z10/8z425/8z106/2z83/2z110/1z23/41000000002z294/2z7",
    "3/1z80/1z599/4z432/1z444/80004z105/8018z40/8z2795/2008z421/2z201/1z13/4z48/8z544/4z69",
    "4/8000008z740/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0287 : QuadLayer := (.leaf (sunMask% [
    "44z827/8z1083/2z365/102z13/8z266/8z868/81z58/4z443/2z5368/2z4476/8z253/1z269/4z149/2z",
    "14/1z288/4z580/1z368/4z2188/1z944/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0288 : QuadLayer := (.node layer6_2_part_0286 layer6_2_part_0287)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0289 : QuadLayer := (.leaf (sunMask% [
    "2z45/1z437/4z140/4z184/2z140/2z27/48z47/8z721/1z30/800001z606/8z104/2001008z133/4z98/",
    "4z313/2z38/4z69/41z45/4z77/2z294/4z150/1z213/2z96/2z288/2z1600/4z799/2z306/2z125/8z55",
    "4/80008z56/8z375/2z39/4z760/2z276/40000002z110/8z374/8z100/4z862/1z73/1z326/8z104/2z1",
    "5/4z552/4z83/8z92/2z164/8z260/4z246/4z418/200008z3420/4z39/1z174/1z73/8008000000001z3",
    "02/2z16/1z851/4z570/4z1170/1z33/8z216/1z269/4z16/88008z35/80000000004z349/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0290 : QuadLayer := (.leaf (sunMask% [
    "1z43/1z1571/10001z6574/1z1046/2z107/208z22/1z977/1z2681/2z325/1z795/4z384/1z777/44z88",
    "/2z236/2z1466/4z709/4z216/1z2173/8z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0291 : QuadLayer := (.node layer6_2_part_0289 layer6_2_part_0290)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0292 : QuadLayer := (.node layer6_2_part_0288 layer6_2_part_0291)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0293 : QuadLayer := (.leaf (sunMask%
      ["4z2126/4z979/1z763/2z3056/4z3358/1z448/8z1441/1z5513/1z2397/8z43/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0294 : QuadLayer := (.leaf (sunMask% [
    "2z826/2z62/4z88/4z27/4z1017/2z294/2z3048/4z325/2z1274/8z541/84z1165/8z1033/8z1636/2z2",
    "16/18z119/8z595/2z23/1z13/8z1898/2z330/2z81/2z51/22z11/44z26/11z1172/41020000000004z3",
    "09/8z216/208z14/8z315/2z216/1z227/4z1024/20008z107/1z117/8z17/1z316/2z24/8z283/8z614/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0295 : QuadLayer := (.node layer6_2_part_0293 layer6_2_part_0294)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0296 : QuadLayer := (.leaf (sunMask%
      ["8z216/2z483/8z1312/8z1881/1z1388/2z4061/1z1135/8z5005/2z481/2z2476/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0297 : QuadLayer := (.leaf (sunMask%
      [
    "8z1627/204z3001/2z156/8z1199/4z106/808z216/2z464/8z51/2z29/1z233/2z883/4z108/8z37/2z3",
    "14/4z21/8z2155/8z1128/4z220/2z3016/208z21/1z194/2z99/2z10/104z18/8z1103/4z78/40820400",
    "000802z279/4z105/2z749/2z49/1z1050/8z92/2z14/1z434/1z80/8z51/1z131/4z511/4z217/8z43/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0298 : QuadLayer := (.node layer6_2_part_0296 layer6_2_part_0297)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0299 : QuadLayer := (.node layer6_2_part_0295 layer6_2_part_0298)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0300 : QuadLayer := (.node layer6_2_part_0292 layer6_2_part_0299)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0301 : QuadLayer := (.leaf (sunMask% [
    "2z14/51z432/24z307/1z838/8z542/4001z44/1z604/2z700/1z63/4z15/4z204/4z10/21z195/1z58/4",
    "z562/4z30/4040011040000000008z306/2000000002z191/4z364/1z201/4z651/1z1823/48z41/8z556",
    "/4z106/1z630/1000004z820/1z1895/20008z303/8z333/20008z17/8z33/2z1897/8z658/4z1057/8z8",
    "04/8z545/4z176/40021z12/200004z53/8z216/2z108/4z277/2z21/8z11/1z42/1z52/4z353/2z488/2",
    "z398/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0302 : QuadLayer := (.leaf (sunMask% [
    "4z2734/2z652/8z377/4z1159/1z619/2z208/4z225/2z823/1z575/2000002z132/2z1613/2410000002",
    "z2914/2z233/2z1097/2z1684/4z10/2z371/1z2224/104z54/2008z167/1z2236/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0303 : QuadLayer := (.node layer6_2_part_0301 layer6_2_part_0302)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0304 : QuadLayer := (.leaf (sunMask% [
    "10002z13/4z396/1z127/2z1827/1z93/8az15/8z56/1040000000008z206/1z1294/4000004z203/4z42",
    "/8z84/20002z40/8z56/4z640/1z23/40004z18/1z78/4z539/14z785/8z11/8z758/8z185/1z102/8000",
    "02z506/8z254/8000002z485/2z32/2z12/80200010000041z779/4z626/2z1297/1z1210/4z821/4z156",
    "4/2z937/2z85/4z305/2z86/2z565/8z514/100100080000402z13/1z69/2z54/10008z90/2z491/4z106",
    "/2z309/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0305 : QuadLayer := (.leaf (sunMask% [
    "404z775/2z3130/2z84/1z240/1z422/1020000000041z1306/8z217/4z1088/1z2541/2z1282/1z652/4",
    "z520/4z394/1z1588/1z2061/2z158/8z10/4z1413/82z45/18z2003/1z400/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0306 : QuadLayer := (.node layer6_2_part_0304 layer6_2_part_0305)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0307 : QuadLayer := (.node layer6_2_part_0303 layer6_2_part_0306)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0308 : QuadLayer := (.leaf (sunMask% [
    "802z68/1z652/4z37/1z27/8z760/4z514/4z13/8z95/1z221/4z98/1000009z216/2z96/10000008z334",
    "/8z144/8z121/4z49/2z548/2z176/2z148/1z285/2z70/1z432/8z749/2z246/8z187/2z630/2z13/1z4",
    "23/2z327/8z66/4z149/6z16/1z50/1z217/4z462/2z38/1z40/8z628/1z1567/2z83/1z84/4z331/2z73",
    "/4z131/1z271/44z83/4z82/2z729/1z333/4z102/4z549/4z117/4z217/4z1260/804z99/800008z67/4",
    "z2786/880200004z19/4004z322/2z627/4z304/2z41/4z772/4z134/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0309 : QuadLayer := (.leaf (sunMask% [
    "8z1276/4z1957/802z42/4z1189/4z1589/1z108/2z764/4z62/8z802/1z14/2z6867/8z532/4z470/4z3",
    "90/2z108/44z112/2z1299/8z1414/2z543/4z277/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0310 : QuadLayer := (.node layer6_2_part_0308 layer6_2_part_0309)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0311 : QuadLayer := (.leaf (sunMask% [
    "8z1743/8z12/402z36/4z71/28z32/1z11/9z59/2z114/2z104/1002402z28/1z10/4800000004cz12/1z",
    "408/2z48/8z19/8z357/1z179/1004000008z132/1z127/4z90/2002z55/2z13/4z311/1z14/8z29/1z82",
    "8/1z648/1z12/800202z198/104z10/2202z12/8z17/8z16/9z479/201z10/1z243/4z43/8z26/4z11/20",
    "08z18/8z195/1z107/4z217/4z196/2z1549/92z49/8z434/8z57/24z48/1z274/8z10/8z19/1z187/48z",
    "28/4z293/1z488/4z56/4z36/4z312/100000008z146/8z34/2000804z34/8z42/2z63/4z106/808z3806",
    "/1z192/4z435/4z746/224z35/2z280/800000001z1204/200008z451/8z173/80008z115/2z10/2z13/1",
    "z737/2z392/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0312 : QuadLayer := (.leaf (sunMask% [
    "1z326/8z3374/1z2634/88z644/12z15/8z559/1z375/204z24/4z1284/8z1865/4z298/1z437/1z129/2",
    "004z643/8z442/1z1277/2z2920/8z956/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0313 : QuadLayer := (.node layer6_2_part_0311 layer6_2_part_0312)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0314 : QuadLayer := (.node layer6_2_part_0310 layer6_2_part_0313)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0315 : QuadLayer := (.node layer6_2_part_0307 layer6_2_part_0314)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0316 : QuadLayer := (.node layer6_2_part_0300 layer6_2_part_0315)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0317 : QuadLayer := (.node layer6_2_part_0285 layer6_2_part_0316)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0318 : QuadLayer := (.leaf (sunMask% [
    "8z1191/2z58/8z164/1z754/4z434/40000008z46/4z10/2z2139/4008z1222/4z157/4z58/10001z3277",
    "/2z1066/1z14/1z143/6z928/1z217/44z1354/100002z4344/1z818/4z12/1z748/8z140/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0319 : QuadLayer := (.leaf (sunMask%
      ["4z1956/1z322/2z10285/1z1278/2z947/cz55/2z54/8z28/8z26/4z1848/1z287/2z1000/1z2557/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0320 : QuadLayer := (.node layer6_2_part_0318 layer6_2_part_0319)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0321 : QuadLayer := (.leaf (sunMask%
      ["2z887/2z4655/9z35/2z13/8z2779/8z542/1z705/2z1134/2z3951/4z188/8z4433/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0322 : QuadLayer := (.leaf (sunMask%
      ["1z3394/4z54/8z3210/4z143/104z158/4z434/4z5000/1z856/1z1207/4z434/4z924/4z3503/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0323 : QuadLayer := (.node layer6_2_part_0321 layer6_2_part_0322)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0324 : QuadLayer := (.node layer6_2_part_0320 layer6_2_part_0323)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0325 : QuadLayer := (.leaf (sunMask%
      ["8z292/2z1312/8z977/1z3587/1z1603/2z2600/8004z31/8z22/4z957/2z176/1z6070/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0326 : QuadLayer := (.leaf (sunMask%
      ["1z82/2z157/204z626/1z7409/1z631/4z54/1z3643/1z869/1z327/1z796/2z519/4z4621/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0327 : QuadLayer := (.node layer6_2_part_0325 layer6_2_part_0326)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0328 : QuadLayer := (.leaf (sunMask% [
    "8z277/40000000008z81/24z667/6z231/41z3604/88z216/2z1819/4z1957/1z321/100008z13/8002z4",
    "12/1z869/8z19/2z11/2z217/8z3014/402z2528/4z404/2z775/2z15/8z893/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0329 : QuadLayer := (.leaf (sunMask%
      ["8z5924/2z1255/2z760/1z6296/12z74/1z613/2z157/1z919/8z843/1z25/8z58/1z2318/8z853/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0330 : QuadLayer := (.node layer6_2_part_0328 layer6_2_part_0329)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0331 : QuadLayer := (.node layer6_2_part_0327 layer6_2_part_0330)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0332 : QuadLayer := (.node layer6_2_part_0324 layer6_2_part_0331)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0333 : QuadLayer := (.leaf (sunMask%
      ["4z8233/4z431/8z426/2z4316/8z168/21z49/1z2554/2z217/8z263/2z931/4z279/2z1191/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0334 : QuadLayer := (.leaf (sunMask%
    ["4z7381/8z243/8z1320/4z1826/22z32/2z524/2z8942/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0335 : QuadLayer := (.node layer6_2_part_0333 layer6_2_part_0334)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0336 : QuadLayer := (.leaf (sunMask% [
    "8z1547/4z2231/2z2936/84z29/2z59/8z13/4z34/4z108/8z77/8z217/8z846/2z21/2z356/2z1413/4z",
    "241/2z49/8z324/1z37/1z698/8z542/1z1274/4z1128/1z3822/4z196/8z1470/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0337 : QuadLayer := (.leaf (sunMask% [
    "40002z1111/2z359/1z112/8z1973/20001z21/80004z4159/4z428/4z74/2z1055/1z326/8z109/8z36/",
    "20044z19/11z38/4z205/4z30/4z24/1002z22/8z37/2z264/11z59/1z223/2z325/1z86/8z1000/4z138",
    "7/8z476/204z1721/8z1234/801z22/4z37/1z266/8z1118/2z28/1z806/12z60/2z21/1z105/2z319/4z",
    "848/2z18/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0338 : QuadLayer := (.node layer6_2_part_0336 layer6_2_part_0337)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0339 : QuadLayer := (.node layer6_2_part_0335 layer6_2_part_0338)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0340 : QuadLayer := (.leaf (sunMask% [
    "2z1413/4z161/2z35/8z580/4z77/2z49/4z15/2z24/4z21/2001z151/8z56/2z652/4z66/2z760/1z978",
    "/2z342/2z274/8z558/2z1544/81z3411/8z1114/4z435/1z666/1z80/8z291/2z15/4z282/8z58/2z11/",
    "1z38/208z432/8z522/1z903/2z1346/2z799/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0341 : QuadLayer := (.leaf (sunMask%
      ["1z1104/4z972/2z8699/1z3355/208z117/2z941/2z1221/8z1775/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0342 : QuadLayer := (.node layer6_2_part_0340 layer6_2_part_0341)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0343 : QuadLayer := (.leaf (sunMask% [
    "4z1848/1z820/2z1003/40000000010004z15/3z25/1z280/8002z15/18z25/8z170/20008z15/6z25/2z",
    "835/2z406/1z22/1z88/1z148/8z1121/2z200/4z252/84000008z99/1z74/2z354/2000001z876/8z110",
    "/208z16/1000cz15/3001z22/1z171/4003z16/cz25/4z288/20402000000002z173/800080000000001z",
    "344/8z105/200008z714/2z11/4z26/100008z625/8z74/1z74/1z19/4z30/2008z54/2z129/2z26/1z95",
    "/8z121/804008z51/4z51/4z119/1z98/1z11/2z40/8z362/401z74/1z59/8z22/4003z16/cz25/4z251/",
    "4z50/2z37/4z179/2z546/2z1844/1z268/1z747/2z16/4z1193/24z40/4z53/4z883/8z54/4z238/2z20",
    "6/8z338/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0344 : QuadLayer := (.leaf (sunMask%
      ["1z2704/2z648/12z17/8z3928/4z3618/8z222/4z1519/4z912/4z1100/1z184/4z4420/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0345 : QuadLayer := (.node layer6_2_part_0343 layer6_2_part_0344)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0346 : QuadLayer := (.node layer6_2_part_0342 layer6_2_part_0345)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0347 : QuadLayer := (.node layer6_2_part_0339 layer6_2_part_0346)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0348 : QuadLayer := (.node layer6_2_part_0332 layer6_2_part_0347)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0349 : QuadLayer := (.leaf (sunMask% [
    "4z54/4z195/9z367/1z467/1z54/1z53/2z10/4z21/12z20/2z64/8z43/4z566/4z651/1z978/2z357/8z",
    "14/1z126/8z367/882z76/1z353/4001z31/9z54/8z51/912z31/81000000000240000000001z97/4z10/",
    "2z1014/1z224/4z70/2z156/1z108/2z85/200004000002z769/45z19/1z16/1z70/88000000001100100",
    "00002z18/8z50/2z245/802z175/8z172/48z55/1z137/4z96/1z39/2z67/2z40/4z147/1z1466/1z192/",
    "4z37/8z1048/1z37/2z1266/12z36/2z366/4z402/8z46/8z941/4z63/1z44/8z107/1z1043/8z1402/8z",
    "162/1z608/8z43/4z1577/1z36/1z570/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0350 : QuadLayer := (.leaf (sunMask% [
    "4z36/1z784/4z90/4z102/1z108/2z1649/22z30/1z1816/4z29/8z1897/4z124/1z1613/2z1153/8z783",
    "/4z965/1z3479/2z937/1z867/2z653/8z24/2000004z107/1z59/2z262/1z492/600001z1702/20002z1",
    "5/8z457/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0351 : QuadLayer := (.node layer6_2_part_0349 layer6_2_part_0350)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0352 : QuadLayer := (.leaf (sunMask%
    ["3z2075/8z1584/1z2526/3z651/1z2026/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0353 : QuadLayer := (.leaf (sunMask%
    ["2z17/2z128/1z194/4z1820/4z2324/8z202/1z554/1z1471/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0354 : QuadLayer := (.node layer6_2_part_0352 layer6_2_part_0353)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0355 : QuadLayer := (.node layer6_2_part_0351 layer6_2_part_0354)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0356 : QuadLayer := (.leaf (sunMask% [
    "1z61/2z27/8001z15/2z17/8z199/8z16/2z288/100020000002000000004z16/1z163/1z23/4z213/2z3",
    "32/1z1494/2z54/1z106/2z171/2z633/1z1786/1z217/4z291/1z33/2z462/2z77/14z20/2z738/1002z",
    "17/8z269/244008z13/44008z12/801z17/4z161/1z239/8z2144/2z145/10000000002z207/400804008",
    "z16/2z412/8z866/4z217/4z177/az157/8z276/8z1668/2z33/8z176/8z332/4z521/28z85/2080008z1",
    "5/40028z258/4z600/1z140/10400008z194/8z10/8z404/804000002001z44/1z169/az651/208z198/4",
    "z14/1z131/2z711/4z48/2z1036/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0357 : QuadLayer := (.leaf (sunMask% [
    "4z108/8001z104/10002z757/8001z92/1z120/20004z2151/4z562/4z48/4z59/8z760/4z216/1z761/8",
    "001z45/41z217/4z107/8z38/20000002z134/8001z31/1068z29/2z12/408z124/8z46/8z44/2z15/1z1",
    "54/22z38/8z285/4z148/8z383/8z11/2z120/1z204/1z166/20004z46/4z61/8z104/8z806/8z296/2z2",
    "8/4z216/1z217/4z325/2z648/40008000080001z207/2z217/800008z91/4z115/1z108/20004z744/2z",
    "16/2z62/8z180/cz11/200024000001z272/10004z25/8z690/44z559/8z136/9z13/4z313/24z39/1z17",
    "6/3z106/214z40/8z167/40008z1354/4z125/2z108/4z20/c008z20/2z29/4z179/8001z1155/8z257/2",
    "000002z689/1z1315/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0358 : QuadLayer := (.node layer6_2_part_0356 layer6_2_part_0357)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0359 : QuadLayer := (.leaf (sunMask% [
    "2z174/12z67/2z103/800004z12/8z459/104z33/8z400/4z45/1z277/802z4269/8z388/8z86/1084z16",
    "/84z15/802z215/8z216/202z27/2z295/401z1735/8z105/2z722/4z876/9z1588/1z75/az49/2z398/5",
    "4z34/201z165/8z104/8004z13/2z1731/4z215/11z44/1z140/80004z17/2000100001z88/6100000000",
    "04200802008z1353/2z165/2002z27/2z43/2z135/4z1422/4z107/2z2006/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0360 : QuadLayer := (.leaf (sunMask% [
    "2z313/1z326/8z417/1z28/8z2118/4z272/2z278/808z18/4z87/4z30/4z296/8z32/1z183/2z19/4z36",
    "5/2z373/4z34/28z358/8z40/1z263/8z62/8z214/902z217/8z198/1012z43/4z16/4z203/1z635/2z29",
    "0/406z15/41z30/1z135/2z33/1z182/4z33/4z45/1z140/84z82/28z2442/8z201/2z41/2z12/4z312/8",
    "z28/8z504/8z13/4z748/2z1733/2z187/2000080000001400004800088000000001z217/4z93/4z10/40",
    "2088z37/5z1479/8z325/8z1416/2z477/4101z207/10000000004z279/1z107/4z45/14z877/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0361 : QuadLayer := (.node layer6_2_part_0359 layer6_2_part_0360)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0362 : QuadLayer := (.node layer6_2_part_0358 layer6_2_part_0361)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0363 : QuadLayer := (.node layer6_2_part_0355 layer6_2_part_0362)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0364 : QuadLayer := (.leaf (sunMask% [
    "8z431/2z220/2z37/1z395/2z3861/1z1487/1z102/2z413/2z428/4z114/4z691/4z81/88z32/2z10/1z",
    "535/4z297/2z107/1z28/4z99/4z10/4z99/1z974/8z560/8z101/8z26/8z407/8z142/1z279/8z314/4z",
    "523/8z2543/4z626/4z217/1z217/4z172/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0365 : QuadLayer := (.leaf (sunMask% [
    "1000002z30/1z43/2z991/1z123/800001z31/8z42/1z77/202z30/2z153/4z37/1z1146/4z108/8z317/",
    "2000004z30/2z423/8z1405/4z138/8z2723/8z169/400000000804z37/1z36/2z251/2z2109/8z977/1z",
    "217/4z683/1z160/4z949/208z44/8z23/8z40/4z1086/21z80/2z243/18z79/1z95/4z2433/1z82/4z12",
    "8/2z654/4z432/4z660/80001z477/4z33/1z26/88z22/2z497/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0366 : QuadLayer := (.node layer6_2_part_0364 layer6_2_part_0365)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0367 : QuadLayer := (.leaf (sunMask% [
    "8z265/4z40/2z13/2z1200/2008z42/1z1435/2z195/2z279/8z45/2z235/8z220/4z1659/1z1193/8z34",
    "/80008z188/a1z725/8z65/21z52/8z260/8z2633/4z29/8z16/a4048z539/4z1082/4z16/1z204/4z525",
    "/204z76/2z1077/8z383/8z295/8z1640/8z179/4z947/8z45/2z1831/28z28/200200008z28/1z753/8z",
    "126/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0368 : QuadLayer := (.leaf (sunMask% [
    "1z840/100104z546/1z103/214z106/420001z43/1z370/104z37/1z3180/4z81/2z325/1z108/2z300/1",
    "z272/1z376/1z165/2z652/8z603/4z57/4z44/4z102/800000800001z3167/1z1630/2z1182/8z214/2z",
    "647/84z57/8z1814/2z2003/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0369 : QuadLayer := (.node layer6_2_part_0367 layer6_2_part_0368)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0370 : QuadLayer := (.node layer6_2_part_0366 layer6_2_part_0369)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0371 : QuadLayer := (.leaf (sunMask%
      ["8z712/8z1436/18z82/4z304/1z1761/1z1246/1z2032/2z2710/2z2289/8z5869/8z325/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0372 : QuadLayer := (.leaf (sunMask%
      ["2z438/4z1278/8z319/1z327/2z1815/4z1736/8z520/1z19/2z1092/2z5872/8z5865/4z939/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0373 : QuadLayer := (.node layer6_2_part_0371 layer6_2_part_0372)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0374 : QuadLayer := (.leaf (sunMask% [
    "801z6695/1z543/2z51/104z421/80804z109/1z319/102z11/4z54/4z44/c0000002z5049/4000000004",
    "z342/1002z34/2z433/28z47/4z57/1z811/8000004z2001/1z161/4z959/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0375 : QuadLayer := (.leaf (sunMask%
      ["4z1298/2z138/4z5735/1z1032/4z9321/3z44/101z280/8z325/1z923/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0376 : QuadLayer := (.node layer6_2_part_0374 layer6_2_part_0375)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0377 : QuadLayer := (.node layer6_2_part_0373 layer6_2_part_0376)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0378 : QuadLayer := (.node layer6_2_part_0370 layer6_2_part_0377)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0379 : QuadLayer := (.node layer6_2_part_0363 layer6_2_part_0378)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0380 : QuadLayer := (.node layer6_2_part_0348 layer6_2_part_0379)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0381 : QuadLayer := (.node layer6_2_part_0317 layer6_2_part_0380)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0382 : QuadLayer := (.leaf (sunMask% [
    "8z761/2z3121/4z25/20801z104/40004z866/1z624/2z27/2004z212/4z258/2z223/2z36/8z223/81z1",
    "5/244088000001z101/20000004z199/4000001z150/4z37/2z29/8z10/8z178/2z29/410000002z98/1z",
    "2164/4z649/2z2661/1z492/2z61/2z2065/2z604/1z297/8z440/8z501/1z291/1z423/2z1195/1z45/4",
    "1z50/208000004z1105/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0383 : QuadLayer := (.leaf (sunMask%
    ["804z306/4z238/1z9789/1z88/2z828/1z6576/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0384 : QuadLayer := (.node layer6_2_part_0382 layer6_2_part_0383)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0385 : QuadLayer := (.leaf (sunMask% [
    "4z19/2z209/8z294/1z63/1z83/8z477/1z41/8402z110/8z17/3z350/24z445/2z812/2z2543/4z220/4",
    "z452/1z436/1z225/2z15/4z206/8z1720/1z204/8z618/8z1114/4002z21/8z107/1z192/2z1848/4z56",
    "5/1z59/2z1550/40008z314/1z26/401z522/4z641/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0386 : QuadLayer := (.leaf (sunMask% [
    "2z2782/4004z274/4z427/1z32/4z254/8z21/2z847/8z325/4z543/8z110/8z128/8z433/28z103/2z36",
    "/4z53/8z110/2z26/2z187/408z106/804z18/8z304/488z18/4z34/8z52/914z18/c2000001420001z96",
    "/4z353/2z949/1z224/2z413/820000104000009z153/1z40/1z21/2z857/1z12/4z4009/9z19/8z101/8",
    "0001z1823/8z419/2z447/1z1850/2z106/204z108/2z171/2z42/1z437/8z213/4z110/1z19/80000001",
    "00000000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0387 : QuadLayer := (.node layer6_2_part_0385 layer6_2_part_0386)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0388 : QuadLayer := (.node layer6_2_part_0384 layer6_2_part_0387)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0389 : QuadLayer := (.leaf (sunMask% [
    "2z2988/2z349/10020000000002z12/14z94/4z77/2z100/200002z131/2z20/300000002z61/2z14/2z2",
    "17/8z11/1z12/14z404/8z233/4z12/4z170/2z46/8z159/208z67/8z38/41z32/8z32/101z145/84044z",
    "28/2002z19/2z51/104008z22/410004220608z18/103z19/8z63/2z36/1z36/41z27/400048z11/1z95/",
    "1z79/8z27/402z75/8z34/8z20/1z13/1z66/400008z400/1002z31/1z23/8z465/8z216/2z760/8z1079",
    "/4z877/4z223/2z531/1z566/40003z31/18z41/2z137/10001z32/az1138/8208008z14/82z31/5081z2",
    "1/448z76/100002z107/844z109/5z89/4z16/1z16/4z384/2z31/1z110/2z53/8z1078/40004z31/1z20",
    "/84001z24/4z57/4z25/2z108/8z47/11z42/2z65/4z333/4z24/1z112/1z3983/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0390 : QuadLayer := (.leaf (sunMask% [
    "4z51/2z43/9z51/1z286/4z51/2z59/2z179/800001z16/40000004z2712/8z28/4z24/4z56/2z256/8z6",
    "4/808z41/910000004004400082z309/1z124/2z162/8z146/1z216/2z520/4z142/2z54/8z91/1z32/2z",
    "3025/801z20/4z21/2z278/1z1429/8z51/4z1238/8az42/1z109/4z171/408z434/8z261/4z190/1z24/",
    "8z404/1z960/1z980/10108z62/8z804/2z3762/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0391 : QuadLayer := (.node layer6_2_part_0389 layer6_2_part_0390)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0392 : QuadLayer := (.leaf (sunMask% [
    "1z198/11z59/40000008z216/2z544/2z894/1z20/1z327/2z168/8z769/2z564/1z228/88z42/1z14/82",
    "z1210/2z203/1z67/6z23/4z16/4z152/24208z29/20040000000001z62/8004z42/18z169/2006z43/cz",
    "18/2z2781/600cz22/2z82/c006z186/8z26/1z183/2z36/8z213/20008z177/8z1326/8z517/8z17/82z",
    "19/18z19/8z87/1z68/208z15/20801z17/3086z20/843z19/8z87/4z16/8z44/80004z19/1z23/8z371/",
    "8z60/1z174/1z41/84z61/4z23/8z23/4z15/8z12/800080000000008004z22/1z13/81z45/2208008z32",
    "/104z19/1221000002z15/108z22/1z107/8z42/1z92/1z305/22z25/8z82/8z143/4z15/1z121/4z55/4",
    "z39/4z1173/2z21/2z132/8z275/4z35/1z14/4z192/8z22/21z107/101z3935/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0393 : QuadLayer := (.leaf (sunMask% [
    "4z1833/4z86/2z65/1z255/4z25/4z86/2z1226/80004z30/8z23/1z432/2z52/4z1305/3z68/2z40/5z3",
    "0/308z32/1210az147/4z103/1005z32/8z107/2z436/8z182/1z432/801z423/4z86/2z26/4z1090/800",
    "80000004z20/1z190/8z47/1z20/1z71/2z143/2z506/8z218/2z297/2z1744/8z36/8z1178/104z942/1",
    "0101z74/4z1011/8z643/4z1199/1z3126/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0394 : QuadLayer := (.node layer6_2_part_0392 layer6_2_part_0393)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0395 : QuadLayer := (.node layer6_2_part_0391 layer6_2_part_0394)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0396 : QuadLayer := (.node layer6_2_part_0388 layer6_2_part_0395)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0397 : QuadLayer := (.leaf (sunMask% [
    "1z652/4z223/6z216/18z542/11z33/2z292/8z867/1z236/4z160/2z145/1z327/4z173/1z217/4z47/2",
    "z120/20000000001z146/20801z424/4z1897/2z2057/2z1316/1z1037/4000008z109/8z186/82100000",
    "000080000000800000000021z11/8z1153/1z227/2008101400001z18/8z81/402z16/1z1983/4z282/4z",
    "16/2z751/1z159/8z801/4z471/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0398 : QuadLayer := (.leaf (sunMask%
      ["2z2669/4z6286/1z240/8z869/2z544/14z1348/4z545/8z2801/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0399 : QuadLayer := (.node layer6_2_part_0397 layer6_2_part_0398)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0400 : QuadLayer := (.leaf (sunMask% [
    "2z2112/1z1087/20000008z210/8z1236/2z516/8z540/1z2597/10000004z108/82z33/4z1195/2z610/",
    "8z651/2z223/1z288/2z141/8z11/4z145/104z23/1z84/8z80/1z135/2z313/2z137/1z745/42z20/1z2",
    "94/20040000009002000000008z10/1z1393/10080000000082800005z11/8z67/4z39/2z96/1z1510/8z",
    "179/2z188/4z1031/2z1089/1z21/8z341/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0401 : QuadLayer := (.leaf (sunMask%
      ["2z9441/8z4028/4008z751/4z672/1z227/4z846/8z3364/2z267/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0402 : QuadLayer := (.node layer6_2_part_0400 layer6_2_part_0401)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0403 : QuadLayer := (.node layer6_2_part_0399 layer6_2_part_0402)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0404 : QuadLayer := (.leaf (sunMask% [
    "2z198/4000004z1348/4z375/2z212/2z258/1z432/1z633/2z745/8z270/2z2195/1z23/2z240/1z90/2",
    "z102/2z114/cz364/4z36/2012z111/8z20/cz2585/4z526/1z1131/108z39/4z214/1z27/8z258/2z184",
    "8/4z258/4z1163/4z30/208z393/8z108/10008z1515/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0405 : QuadLayer := (.leaf (sunMask% [
    "1z519/1z359/2z314/1z209/8z2944/1z155/1z36/1z12/4z186/41000000082z19/1z11/1z185/1z31/4",
    "z2716/2z1499/8z23/2z192/2z434/2z325/1z594/11z309/8z13/4z413/2z502/4z94/8z25/4z231/100",
    "00000004z82/46z22/8z58/1z25/8c8z12/48820000121z300/42z108/48z20/1z86/2z22/8z401/108z1",
    "9/4z203/2z882/28z189/2z394/8z2227/1z15/100000002z302/8z49/2z59/8z326/8z96/1z117/21z65",
    "3/8z1331/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0406 : QuadLayer := (.node layer6_2_part_0404 layer6_2_part_0405)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0407 : QuadLayer := (.leaf (sunMask% [
    "2z30/1z186/8z3916/1z651/8z929/2z760/1z726/8z657/1z1052/208z17/1000002z517/2z19/200000",
    "001z623/1z1740/8cz10/84z14/c0000001z155/1z46/4z107/4z15/908z72/8z60/40001z41/1z35/4z1",
    "78/1002z241/6z277/4z260/2z560/4z586/1z351/1z441/8z1058/2z1138/4z216/1z379/2008z22/808",
    "00000004z1537/2z451/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0408 : QuadLayer := (.leaf (sunMask%
      ["4z88/4z3917/4z128/400002z543/1z4577/4z4326/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0409 : QuadLayer := (.node layer6_2_part_0407 layer6_2_part_0408)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0410 : QuadLayer := (.node layer6_2_part_0406 layer6_2_part_0409)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0411 : QuadLayer := (.node layer6_2_part_0403 layer6_2_part_0410)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0412 : QuadLayer := (.node layer6_2_part_0396 layer6_2_part_0411)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0413 : QuadLayer := (.leaf (sunMask% [
    "4z252/1z179/2z36/2z1047/4z110/1z1600/8z59/8z515/2z263/1z31/1z3342/8z57/4z1192/2002z10",
    "7/4z594/8z2389/8z653/2z51/1z382/24z27/2z29/1z1136/2z108/4z1027/1z427/1z1042/1z3481/2z",
    "78/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0414 : QuadLayer := (.leaf (sunMask%
      ["8z1649/2z1185/1z58/1z649/2z5737/10000000001z956/4z1393/2z4235/1z684/2z22/4z3972/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0415 : QuadLayer := (.node layer6_2_part_0413 layer6_2_part_0414)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0416 : QuadLayer := (.leaf (sunMask% [
    "5z40/8z20/4z481/3z68/8z256/48z11/2z48/2z807/18z67/4z178/400000000088z20/4z307/1z55/40",
    "008z35/1z75/41z40/20001z163/2z151/8z716/4000000004z541/41z12/2z204/cz39/2z80/3z27/4z8",
    "2/4z4661/8z34/5008z82/2z204/4z34/20040000000008z1141/4z862/4z487/1z177/811z32/4088000",
    "00001z27/8z796/3z44/3z23/8z269/1z477/4z2445/4z4114/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0417 : QuadLayer := (.leaf (sunMask%
      ["2z1375/1z1265/2z435/8z446/2z291/1z33/1z3732/4z4281/8z1783/2z6342/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0418 : QuadLayer := (.node layer6_2_part_0416 layer6_2_part_0417)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0419 : QuadLayer := (.node layer6_2_part_0415 layer6_2_part_0418)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0420 : QuadLayer := (.leaf (sunMask% [
    "10002z32/8z400/8z441/8z658/502z33/8z203/101z10/2z138/8z151/204z32/1z34/2z171/2z1096/6",
    "0000000004z68/101z28/2z77/24z28/2z22/1z158/4204z31/2102z12/81z172/2z244/6000000000420",
    "0008z824/2z28/50000000002z304/1z10/18z13/4z419/30000000002z831/4004000000008z37/2z382",
    "/1004z17/4z106/1z1064/8z308/1z435/2z50/1z1945/8z227/4z2529/4z4269/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0421 : QuadLayer := (.leaf (sunMask%
      ["8z364/2z5060/4z78/4z40/4z413/4z2089/2z3127/4z431/2z4068/1z4485/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0422 : QuadLayer := (.node layer6_2_part_0420 layer6_2_part_0421)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0423 : QuadLayer := (.leaf (sunMask% [
    "1z24/2z108/8z107/1z756/100004z105/8z3349/8z1202/2z78/400002z538/8z220/4z14/1002z24/2z",
    "406/1z25/4z977/4z94/4z117/2z112/2z3001/2z86/4z3015/4z810/2z453/2z108/4z792/1z837/2z30",
    "04/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0424 : QuadLayer := (.leaf (sunMask%
      ["4z675/1z12/2z1206/4z2548/1z880/8z2176/8z18/8z651/8z2379/12z629/8z6097/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0425 : QuadLayer := (.node layer6_2_part_0423 layer6_2_part_0424)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0426 : QuadLayer := (.node layer6_2_part_0422 layer6_2_part_0425)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0427 : QuadLayer := (.node layer6_2_part_0419 layer6_2_part_0426)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0428 : QuadLayer := (.leaf (sunMask%
    ["4z7139/8z601/21z54/84z500/2002z322/1z1471/1z889/4z854/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0429 : QuadLayer := (.leaf (sunMask% [
    "4z311/1z60/1z605/8z325/4z26/1z26/1z68/4002z1273/2z42/5z20/4z522/2z24/4z1204/8z543/8z1",
    "300/2z43/4z64/404z23/101z20/4z27/6z18/1z45/8z225/1z3737/az22/8z825/2z1896/4z84/2002z5",
    "40/401000008z1645/4041z73/208z20/8z225/27208z39/4z31/11040000002z13/4z84/2z14/4z214/8",
    "z128/4z91/4z233/2z42/8z15/4z278/1z30/4000100000004z383/4z324/8z1732/2z762/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0430 : QuadLayer := (.node layer6_2_part_0428 layer6_2_part_0429)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0431 : QuadLayer := (.leaf (sunMask%
    ["8z92/280001z105/80001z2378/2z2126/4z3261/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0432 : QuadLayer := (.leaf (sunMask% [
    "48z30/2z1089/1z42/4z40/1z130/2z239/2z2343/8008z2280/8z5190/4z244/2z760/1z1091/8z324/8",
    "z1089/4z997/20004z21/1z821/400004z30/4z1975/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0433 : QuadLayer := (.node layer6_2_part_0431 layer6_2_part_0432)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0434 : QuadLayer := (.node layer6_2_part_0430 layer6_2_part_0433)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0435 : QuadLayer := (.leaf (sunMask% [
    "4z7033/8z1665/4z3363/8z3479/8z304/200002z963/4z216/1z37/8z302/8z53/4z51/4z15/8z71/1z1",
    "9/8z216/2z28/2z15/2z826/4z312/80004000000002z369/8z64/2z40/801z172/4z97/200400000008z",
    "61/8z142/1z297/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0436 : QuadLayer := (.leaf (sunMask% [
    "404z48/2z276/8z13/4z434/4z58/1z34/4z337/1z286/41004z21/100010000000008z19/2008z72/12z",
    "81/401z58/2z72/8z327/4z435/4z61/8z35/1z12/1z69/4z569/4z73/200004z36/4z13/28z80/4z11/1",
    "z11/1z211/8z174/8z231/44z136/2z34/4z172/1z736/8z211/400002z139/2z1140/8z1153/1z142/8z",
    "100/1z79/1z396/401z241/8z12/2z286/1z75/8z329/1z1196/48z216/2z687/8z55/4z293/1001z28/2",
    "z16/4z13/1z129/101z71/2z466/2000000400080000008z202/8z557/1z77/4z1081/8z146/2z15/8z63",
    "/4z79/2z277/4z53/2z345/4z210/4z208/2z13/1z84/4z108/8z1483/2z74/4z345/1z58/4z1123/1z13",
    "/8z190/8z38/1z95/1z416/2z131/2z293/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0437 : QuadLayer := (.node layer6_2_part_0435 layer6_2_part_0436)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0438 : QuadLayer := (.leaf (sunMask% [
    "8z345/2z52/208z105/4z328/208z67/8z144/8z55/1z1141/8z542/108z215/4z10/8z760/4z5805/4z1",
    "342/4z18/1z213/1z13/402z3574/4z54/4z2201/2z217/804z143/8z25/8z14/2z2204/2z974/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0439 : QuadLayer := (.leaf (sunMask% [
    "4z37/8220008z11/1000001z30/2z15/8z88/10004z14/1z89/2z18/2z108/4z58/4001z46/8z38/44001",
    "z45/10004z14/1z37/2008z17/10004z45/2z52/2z55/4z108/8z38/40001z45/10004z14/104z106/2z1",
    "08/4z39/20008z64/8z36/1004001z15/8002z45/1z52/10004z51/2z108/4z108/8z58/8002z45/1z108",
    "/2z108/4z108/8z107/1z108/2z108/4z108/8z107/1z82/8z25/2z108/4z108/8z107/1z108/2z64/400",
    "1z40/4z108/8z107/1z21/9z86/2z108/4z13/8z94/8z107/1z108/2z62/8z45/4z38/220008z48/2z15/",
    "8z36/1004z21/2z45/1z108/2z108/4z108/8z107/1z108/2z39/10004z64/4z37/8020008z17/1z46/8z",
    "107/1z108/2z108/4z61/1z46/8z107/1z108/2z108/4z89/8002z15/8z107/1z108/2z108/4z89/8002z",
    "15/8z107/1z108/2z108/4z108/8z107/1z108/2z89/4z18/4z89/8002z15/8z107/1z108/2z108/4z108",
    "/8z107/1z108/2z108/4z108/8z107/1z108/2z108/4z97/4z10/8z107/1z108/2z108/4z108/8z39/4z6",
    "7/1z108/2z106/404z108/8z107/1z108/2z108/4z108/8z107/1z27/1z80/2z108/4z108/8z107/1z108",
    "/2z108/4z108/8z107/1z108/2z108/4z108/8z107/1z58/10004z45/2z108/4z108/8z107/1z58/10004",
    "z45/2z108/4z108/8z107/1z36/10080002z45/24008z14/2000000002z99/4z105/4008000000008z30/",
    "4001z64/1z108/2z33/8z74/4z108/8z88/12z15/801000000001z80/24008z11/1002000000002z99/4z",
    "108/8z107/1z108/2z105/2004z39/2z68/8z36/1004z18/900201z41/801z108/2z108/4z108/8z58/90",
    "02z43/801z108/2z108/4z108/8z107/1z108/2z33/8z74/4z108/8z107/1z108/2z108/4z108/8z83/8z",
    "23/1z11/4z96/2z108/4z108/8z107/1z108/2z108/4z61/1z46/8z107/1z63/8z44/2000000002z34/4z",
    "64/4z108/8z107/1z108/2z89/48z17/4000000004z80/9002z15/8000000008z98/1z108/2z108/4z108",
    "/8z48/2z58/1z108/2z106/804z13/8z94/8z29/8z75/801000000001z99/2z108/4z105/400800000000",
    "8z96/801000000001z31/8002z64/2z108/4z108/8z107/1z108/2z108/4z108/8000000008z49/1z46/8",
    "01000000001z49/12004z42/1002000000002z99/4z108/8z107/1z108/2z108/4z59/8z45/4008000000",
    "008z13/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0440 : QuadLayer := (.node layer6_2_part_0438 layer6_2_part_0439)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0441 : QuadLayer := (.node layer6_2_part_0437 layer6_2_part_0440)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0442 : QuadLayer := (.node layer6_2_part_0434 layer6_2_part_0441)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0443 : QuadLayer := (.node layer6_2_part_0427 layer6_2_part_0442)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0444 : QuadLayer := (.node layer6_2_part_0412 layer6_2_part_0443)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0445 : QuadLayer := (.leaf (sunMask% [
    "4z10/2z27/9z178/2z541/4004z215/1z2664/4z675/4z36/4z100/4z276/2z44/4z49/2z33/404z28/2z",
    "10/1z652/4z205/2z48/8z201/2z181/8z813/8z251/2z129/108z294/1z107/4z911/8z643/1z1414/8z",
    "823/2z2191/8z66/8z149/2z66/2z215/1z1361/4z50/1z110/200002z36/4z281/101z434/1z67/4z76/",
    "1z48/2z130/808z67/8z174/4z134/4z15/4z45/8z76/8z310/1z367/4z327/1z284/4z16/1z99/1z214/",
    "2z572/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0446 : QuadLayer := (.leaf (sunMask% [
    "2z79/2z84/8z6369/2z1325/4z3930/8z64/8z478/1z595/2z540/200001z851/4z650/8z353/1z297/2z",
    "995/4z1287/4z908/20008z28/1z784/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0447 : QuadLayer := (.node layer6_2_part_0445 layer6_2_part_0446)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0448 : QuadLayer := (.leaf (sunMask% [
    "1z1612/8z561/2z269/8z1578/2z652/8z871/4z216/4z220/8z1952/8z216/22z359/4z12/1z2496/8z3",
    "891/8z49/2z71/8z1777/4z216/1z92/4z522/4z20/4z1412/1z1424/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0449 : QuadLayer := (.leaf (sunMask% [
    "4004z123/200001z193/21002z19/4z24/2z68/4z19/81z295/11z433/2z23/4z193/80008z21/2z287/2",
    "z55/102z28/4z832/8z384/2001z372/4z307/8z313/8z35/8z83/8z1088/4z48/4z324/4z70/1008z37/",
    "2z283/8z14/4z10/3z11/4z181/2z229/401z176/4z14/8z40/4000001z367/8z179/8z296/11z11/8z60",
    "1/1z798/8z415/4z219/1z1543/1z279/8z42/8z390/88z21/1z20/8z11/8z160/20002z63/4z158/8z11",
    "0/1002z54/1z13/9z67/42z203/2z40/4z118/201z14/1008z21/4z12/4008z11/4z27/1z518/2z382/4z",
    "50/2z429/8z391/8z106/1z500/21z129/1z24/228z21/a1z17/c6z173/82z144/2z141/1z720/4z39/80",
    "0000002z899/2z26/8z488/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0450 : QuadLayer := (.node layer6_2_part_0448 layer6_2_part_0449)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0451 : QuadLayer := (.node layer6_2_part_0447 layer6_2_part_0450)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0452 : QuadLayer := (.leaf (sunMask% [
    "4000002z114/2z211/2004008z57/1z150/8z1123/1z345/1z120/2z17/1z63/8004z11/4001z461/6z10",
    "8/8z431/1z319/4z117/4z675/2z916/4z477/2z75/1z1153/1z32/4z18/4z13/8z510/8000000001z134",
    "/8z215/4002008z12/10001z54/101z47/2z420/1z290/8z223/4z108/8z352/102z317/4z66/1z1903/4",
    "z883/4z1956/4z55/2z359/1z58/2z175/1z55/8z536/1z150/2z240/1z13/2z36/2z168/2z408/2z1742",
    "/4z1031/2z402/4z513/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0453 : QuadLayer := (.leaf (sunMask%
      ["81z215/2z3289/48z2703/2z807/808z2212/8z141/2z2208/8z2003/2z6992/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0454 : QuadLayer := (.node layer6_2_part_0452 layer6_2_part_0453)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0455 : QuadLayer := (.leaf (sunMask% [
    "1z401/2z705/1z281/2z64/8z1737/8z1748/4z1148/8z593/4z434/4z1046/1z202/4002z51/1z64/1z1",
    "021/1z972/2008000001z2717/4z83/2z109/2z36/2z45/2z624/4z151/8z628/8z48/1z391/4z514/1z5",
    "27/1z1586/8z216/2z59/120001004z101/40002z367/104z16/4z403/8002z120/4008z46/1z42/4z509",
    "/90000802z100/1041000008z91/800000002000020000004z89/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0456 : QuadLayer := (.leaf (sunMask% [
    "4z1858/8z372/2z105/1804z1908/4z1739/2z580/8z941/1z44/80040000002z778/4z198/84z18/4z14",
    "2/cz108/8z704/1z869/1z3312/2z1066/1z622/4z3055/8z2080/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0457 : QuadLayer := (.node layer6_2_part_0455 layer6_2_part_0456)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0458 : QuadLayer := (.node layer6_2_part_0454 layer6_2_part_0457)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0459 : QuadLayer := (.node layer6_2_part_0451 layer6_2_part_0458)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0460 : QuadLayer := (.leaf (sunMask% [
    "4z2445/4z684/2z1315/4z6251/8z10/2z188/8z28/8z3333/2z217/8z1451/1z391/8z2700/104z1092/",
    "4z58/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0461 : QuadLayer := (.leaf (sunMask%
      ["2z926/8z691/1z1754/1z8373/2z560/8z223/2z12/8z6476/8z134/4z286/4z118/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0462 : QuadLayer := (.node layer6_2_part_0460 layer6_2_part_0461)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0463 : QuadLayer := (.leaf (sunMask% [
    "208z70/1z7294/4z324/1z349/9z385/2z214/1z217/402z33/4z27/4z2219/10000000002z207/400000",
    "02008z15/22z636/82z13/8z516/22000000004z26/4z180/82z449/2z307/8004z1302/24z33/8z426/2",
    "8z11/1z67/202z25/1z12/2z177/4z25/8000000040008z770/1002z78/4z425/25z20/1000008z286/11",
    "0000000001z29/1z1724/2z12/4z444/1z87/2z15/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0464 : QuadLayer := (.leaf (sunMask% [
    "2z443/8z1114/2z189/8z2384/8z446/8z760/4z48/404z654/2z781/4z891/1z768/2z367/8z1935/1z1",
    "887/1z16/4z160/8z434/8z148/808z473/2z99/81z11/8z312/2z36/4z38/1001z30/1z215/1z459/8z2",
    "898/8z470/8z103/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0465 : QuadLayer := (.node layer6_2_part_0463 layer6_2_part_0464)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0466 : QuadLayer := (.node layer6_2_part_0462 layer6_2_part_0465)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0467 : QuadLayer := (.leaf (sunMask% [
    "14z53/4z276/1z327/1z559/8z108/44z257/4z269/2z13/28z48/1z104/1000000000az18/2z142/2z43",
    "/4z390/2z12/80001z24/4z443/408z16/4z90/4z519/82z20/1z116/2z15/5z103/4z88/411z433/8z18",
    "/8z91/4z815/4z28/8z21/1z135/8z180/1003z32/4z368/8z29/10020000008z18/8z848/1z57/2z56/2",
    "z160/82z11/4z464/1z556/1z326/8z18/8z132/2z70/4z426/200000001z12/2z513/4z434/4z408/4z6",
    "88/1z1402/2z1093/5z411/208z20/5z490/10002000000000804z29/2z24/200000004z333/88z34/804",
    "000401z33/21z18/1z10/4z81/1z92/4z219/8z432/408z24/8z49/2z135/8z504/202000000000402z27",
    "/8290000005z17/8z76/1z1903/8z58/8z320/1z259/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0468 : QuadLayer := (.leaf (sunMask% [
    "5z17/cz615/2z45/8z597/4z11/8z472/48z16/4z88/108002z539/1z217/4001z15/2z89/b1cz14/182z",
    "415/a000001z10/1z89/210204z14/1z283/101z11/10000000008z521/2z19/21z217/4z98/100000000",
    "09z17/8z388/41z26/9z106/210004z734/41z19/108002z205/1000000420008z95/82000000a4008000",
    "0008z415/8200820004z98/18400000108002z5437/8z425/410002z80/208z11/1z13/4z372/1z21/410",
    "40000000020800008z15/820004z106/108002z11/8z424/1z543/8z316/40008z424/10401040008z98/",
    "208100000102z622/a0az16/8280000085z17/8z80/10400000009z17/8z1929/43000000460018z10/2z",
    "557/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0469 : QuadLayer := (.node layer6_2_part_0467 layer6_2_part_0468)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0470 : QuadLayer := (.leaf (sunMask% [
    "1z320/1z45/1z979/4z748/1z78/1z136/4004z11/8z93/804z11/8z530/18z354/81z19/428z16/4z611",
    "/204z18/102z125/8z39/1z28/81z19/408z16/4z474/2z476/80008z188/8z231/201z23/88z76/8204z",
    "18/102z14/8z61/44z55/2z33/1002z21/2081z13/800000408z16/4z81/8z394/2z16/1z38/8z18/8z32",
    "/8z922/2z13/4z90/1z99/4z562/1z897/4z434/40000008z1478/4z1201/8z105/4z970/8z673/4z65/3",
    "0408z13/41020204z667/4z856/11z21/8z354/100102z434/2z38/2z108/4z104/8z152/2z81/2z63/12",
    "z33/2z171/401z38/4z13/8z215/8z354/4z900/1z580/8z580/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0471 : QuadLayer := (.leaf (sunMask% [
    "8z645/4z413/804z22/4z104/az27/8z80/1z44/1z62/8z86/18z18/20148z42/1400080004z54/28z318",
    "/4002302z44/1z32/4z31/8z76/8z950/102z16/1z93/8z22/cz81/4z18/40000001z82/8z407/1z26/8z",
    "111/4z313/4z193/8z335/8z338/1z94/2z325/1z558/8z513/4z69/4z68/4z77/8z355/4z14/8z567/4z",
    "4348/2z1034/105z20/2z85/2z22/4z411/208z16/20004z14/4z44/4z48/8z351/1z75/2z11/1z100/1z",
    "321/2z119/2001z93/2z10/1z162/4z27/4z14/400000008z22/4z360/4z28/1z13/4z115/1z275/208z5",
    "1/4z269/202z22/a08z16/82110000042z228/8z154/4z220/80000001z1446/88z31/2z545/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0472 : QuadLayer := (.node layer6_2_part_0470 layer6_2_part_0471)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0473 : QuadLayer := (.node layer6_2_part_0469 layer6_2_part_0472)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0474 : QuadLayer := (.node layer6_2_part_0466 layer6_2_part_0473)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0475 : QuadLayer := (.node layer6_2_part_0459 layer6_2_part_0474)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0476 : QuadLayer := (.leaf (sunMask% [
    "8z539/8z636/2z19/8z122/4z1066/1z38/8z613/4z37/8z4008/2z523/2z4563/4z363/4z216/1z206/8",
    "z1860/2z2828/2z841/1z1428/2z560/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0477 : QuadLayer := (.leaf (sunMask% [
    "202z10/1z104/1z50/8z45/1z226/8z204/1z222/2z103/8z49/1z203/8z92/2z104/2z98/1z101/1z10/",
    "4000008z15/4z89/8z393/4z683/8z186/2z217/8z246/4z395/4z1679/4z966/8z105/801z30/108z22/",
    "2z52/1z71/4z334/8z214/4z82/2z4770/8z1950/2z513/1z16/4z1067/1z374/8z311/4z15/1z55/4z62",
    "5/4z59/2z151/2000010028z57/4z35/404z760/2008z437/8z113/4z367/1z934/2z541/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0478 : QuadLayer := (.node layer6_2_part_0476 layer6_2_part_0477)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0479 : QuadLayer := (.leaf (sunMask% [
    "10001000000004082z15/1z27/4z440/8z296/4z72/1z555/4z455/8z1138/8z107/1z1520/2z61/8z481",
    "/4z851/4z335/1z36/1z575/1z185/4z3415/1z200/2z43/4z437/2z1271/8z324/40002z760/1z102/2z",
    "13/1z326/8z635/8z32/a08z30/2z509/1z184/4z1455/4z60/1z774/cz24/8z107/1z228/4z219/1z75/",
    "8008z135/4z1262/40008z577/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0480 : QuadLayer := (.leaf (sunMask% [
    "1z131/1z1199/2z157/4z56/828z517/4z978/8z308/8z428/8z36/2z119/8z358/4z325/2z609/1z100/",
    "8z236/8z976/cz81/4z402/2z166/1z158/1z7104/1z2389/4z241/1z108/3z81/1z874/8z757/2z136/2",
    "z214/8z484/4z760/1z35/1z18/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0481 : QuadLayer := (.node layer6_2_part_0479 layer6_2_part_0480)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0482 : QuadLayer := (.node layer6_2_part_0478 layer6_2_part_0481)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0483 : QuadLayer := (.leaf (sunMask% [
    "2z241/1z192/2z800/8z637/8z325/4z46/1z303/1z217/4z777/1z2229/4z139/2z81/cz279/4z399/2z",
    "348/4z846/8z566/8z355/2z406/1z29/1z1098/8z47/1z102/8z824/1z50/2z183/4z308/44z15/2z43/",
    "2z1175/2020002z129/1z845/1z2015/224000002z48/4z771/8z223/1z2047/8z790/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0484 : QuadLayer := (.leaf (sunMask%
      ["2z542/2z344/4z64/8004z3060/8z3879/4z1595/8z216/2z2232/8z93/4z813/8z12/4z1172/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0485 : QuadLayer := (.node layer6_2_part_0483 layer6_2_part_0484)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0486 : QuadLayer := (.leaf (sunMask% [
    "4z1331/2z1463/4z358/1z91/1z326/8z724/1z709/4z1718/8z658/300008z1523/200000004z161/1z4",
    "5/840004z107/1z535/200000001z307/8z107/1z2467/2z141/1z654/4z668/1z269/8z495/2z47/2z85",
    "0/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0487 : QuadLayer := (.leaf (sunMask% [
    "4z21/1z508/8z325/4z700/44z20/1z306/1z328/8z868/1z2503/4z55/400004z320/2z354/4z142/4z3",
    "31/1z868/4z18/4z772/1z105/2z364/1z31/44z42/8z51/4z49/8z724/8z462/8z593/1z396/4z436/2z",
    "108/4z893/8z140/1z54/4z49/4000208z45/4z61/4z291/8z358/204110010002z536/4z97/2z1376/8z",
    "98/8z52/1z806/20000008z10/8z698/100000002z53/2z11/1z63/20000002z255/8z416/48z106/81z7",
    "61/8z488/4z142/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0488 : QuadLayer := (.node layer6_2_part_0486 layer6_2_part_0487)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0489 : QuadLayer := (.node layer6_2_part_0485 layer6_2_part_0488)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0490 : QuadLayer := (.node layer6_2_part_0482 layer6_2_part_0489)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0491 : QuadLayer := (.leaf (sunMask%
      ["1z716/2z905/2z4829/8z610/2z2482/1z18/8z3958/204z210/4z18/8z6267/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0492 : QuadLayer := (.leaf (sunMask% [
    "1z509/8z216/2z3049/1z298/1z21/2z3102/4z856/4z5378/8z215/2z28/2z2355/1z239/5z106/2z247",
    "4/8z1174/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0493 : QuadLayer := (.node layer6_2_part_0491 layer6_2_part_0492)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0494 : QuadLayer := (.leaf (sunMask% [
    "100002z321/80000009z71/2z50/804z14/1z402/1z139/8z2942/8z276/4408z36/8z216/2z182/8z34/",
    "8z760/4z888/4z515/9z2258/2z432/10200001z32/4z1041/20000001z142/8z183/4z684/1z1271/2z1",
    "212/3z878/8z626/2z254/1z1305/8z3285/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0495 : QuadLayer := (.leaf (sunMask% [
    "2z1459/2z922/2z2777/2z322/1z225/1z1594/2z4213/4z2314/1z361/8z5358/1z41/1001z16/4z39/1",
    "0000002z44/2z63/4z44/4z43/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0496 : QuadLayer := (.node layer6_2_part_0494 layer6_2_part_0495)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0497 : QuadLayer := (.node layer6_2_part_0493 layer6_2_part_0496)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0498 : QuadLayer := (.leaf (sunMask% [
    "8z1642/8z221/2z450/2z1804/2z25/1z345/2z48/18z116/2z50/4004z53/4z50/18z48/8z116/1z50/4",
    "z217/8z48/800001z220/2z50/1004z23/4z21/2z11/800002z21/4z185/4000802z31/1z339/2z48/18z",
    "58/20002z53/2z50/400044z102/1z166/1z50/4z217/801z53/1z218/200004z94/2z274/2z1037/8z35",
    "9/8z686/4000001z414/2z51/202z1536/1z173/8z2311/1z487/8z48/4z167/2z217/8z48/4z325/1z59",
    "/40004z53/4z50/8z14/2z150/1z268/8z274/2z135/4z12/4z10/8z165/1z49/1z217/4940008z48/140",
    "008z215/2z50/400404z51/4z159/2z217/cz48/4z878/4z267/4z1087/8z432/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0499 : QuadLayer := (.leaf (sunMask% [
    "2z55/1z211/2z216/8000001z922/44z547/8z39/1z89/8z29/910000000040018z152/88z48/204z128/",
    "8z212/2z19/8z89/1z106/1z422/8z31/2z197/2z112/4z268/4z427/1z97/1z125/1z489/1z47/8z327/",
    "8z2180/2z106/28z23/1z85/8z434/8z357/1z2131/8z1697/8z370/4z434/4z385/40004z104/8004z53",
    "/4z54/1z53/1z267/48004z15/24002z14/4002z15/4z158/820012z15/1z37/2z159/8z433/48z216/2z",
    "543/c002z45/400200002z159/10008z156/1z1796/4z146/8z13/4z380/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0500 : QuadLayer := (.node layer6_2_part_0498 layer6_2_part_0499)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0501 : QuadLayer := (.leaf (sunMask% [
    "1z1512/40000400004z210/8z109/2z108/2100002z593/1004z45/1z108/8z57/4z54/1z488/cz53/4z1",
    "74/2z49/2z50/14z57/28z41/2z818/1z542/4z221/1z5391/8008z23/2z1916/2z55/2z487/cz19/402z",
    "15/2z10/40400004z216/1z52/600008z48/8z822/8z154/1z490/8z21/4z17/4z15/8z73/2z141/8z182",
    "8/8z79/2004z36/8z389/8z324/2z25/1z22/2z58/1800008z48/8z378/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0502 : QuadLayer := (.leaf (sunMask% [
    "cz28/2z282/8z13/4z96/8z52/100001z32/44z100/8z513/8z459/4z626/2z130/801z35/1z48/11z63/",
    "8z81/1002z24/208z122/2z241/25z19/28z30/200002z161/801z889/2z85/4z110/2z92/8z2687/41z5",
    "61/4z4046/802z759/8000008z101/1z27/200002z294/8z19/400000201001z17/6z14/8z318/1z51/4z",
    "25/4z517/84z17/84200002z408/2z107/1z55/4z24/2z245/8z54/48z161/8z107/4z650/2000002z429",
    "/1z28/4z297/8z1194/8z108/100002z15/8z412/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0503 : QuadLayer := (.node layer6_2_part_0501 layer6_2_part_0502)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0504 : QuadLayer := (.node layer6_2_part_0500 layer6_2_part_0503)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0505 : QuadLayer := (.node layer6_2_part_0497 layer6_2_part_0504)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0506 : QuadLayer := (.node layer6_2_part_0490 layer6_2_part_0505)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0507 : QuadLayer := (.node layer6_2_part_0475 layer6_2_part_0506)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0508 : QuadLayer := (.node layer6_2_part_0444 layer6_2_part_0507)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0509 : QuadLayer := (.node layer6_2_part_0381 layer6_2_part_0508)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0510 : QuadLayer := (.node layer6_2_part_0254 layer6_2_part_0509)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0511 : QuadLayer := (.leaf (sunMask%
    ["1z1526/2z1029/4z1234/1z991/2z4767/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0512 : QuadLayer := (.leaf (sunMask%
    ["2z361/2z2511/2z6748/1z182/22z14/8z104/8z2378/1z650/2z19/2z6332/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0513 : QuadLayer := (.node layer6_2_part_0511 layer6_2_part_0512)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0514 : QuadLayer := (.leaf (sunMask% [
    "4z178/8z389/8z375/1z323/4z2097/8z677/4z538/2z216/2z379/2z1663/2z58/4z375/200040000000",
    "8z226/2z297/4z882/10002z325/8z323/8z106/21z53/7z42/100008z75/4z353/1z10/2z1182/2z1637",
    "/2z399/20088z37/c8z24/24z476/1z364/18z274/8z50/4z428/80008z572/4z84/1z22/42z1237/1z35",
    "8/3008100c0058z353/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0515 : QuadLayer := (.leaf (sunMask% [
    "4z77/80040000000002z108/4z217/1z590/1z308/1z374/884z43/84z20/4z410/2z717/4z45/2z14/1z",
    "13/5008z286/8z20/1z312/az24/4z82/14z12/108z13/8z265/80040000000002z1882/8z72/4z361/8z",
    "68/8z257/1z1303/4z345/1z306/4z1497/1z214/4z1187/8z1602/1z1123/801000000008z431/4z211/",
    "1z213/1z217/4z559/4z75/48z54/4z296/1z13/1z109/1z13/1z725/8z692/1z483/104z13/204z21/8z",
    "194/1000000008z107/1z13/4z346/8z62/20008z116/1z739/2z17/485z13/4z192/2z368/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0516 : QuadLayer := (.node layer6_2_part_0514 layer6_2_part_0515)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0517 : QuadLayer := (.node layer6_2_part_0513 layer6_2_part_0516)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0518 : QuadLayer := (.leaf (sunMask% [
    "10002z22/8z2823/80000800008z536/4z15/8z251/8z143/1z1758/1000004004z791/4z342/4z93/8z4",
    "34/8z292/804z37/1z7299/1z799/2z15/4z979/4z1336/4z323/4z218/2z1320/4z762/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0519 : QuadLayer := (.leaf (sunMask% [
    "44z45/4z92/18z678/4z352/1z137/8z731/1z1114/1z1129/2z1587/2z385/2z34/1z1963/204004z432",
    "/8z439/88z34/1z1369/4z1120/4z2302/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0520 : QuadLayer := (.node layer6_2_part_0518 layer6_2_part_0519)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0521 : QuadLayer := (.leaf (sunMask% [
    "2z128/4z621/8z41/1z733/1z27/8z469/2z51/2z13/8z454/4z87/1z95/8z12/200000004z11/1z722/4",
    "z14/800100000002z12/8z1288/8z534/1004000000004z628/2z89/8z139/4002z14/80000000002z24/",
    "240002z13/4z10/8z10/20021z13/4z30/1z15/4z36/80000000024z39/1z36/1z16/2z13/804z164/100",
    "000024z39/2z297/200402z22/101008z12/2z24/2z175/2z583/4z2399/1z792/4z1100/1z52/8z758/4",
    "04z410/410080000201z17/8z174/4004z21/4z483/1z42/14000a000400000008z482/1z34/10812z20/",
    "1z150/12z39/100008z315/400004a2004000000000800100000002z12/8z137/2z1346/cz296/2z28/40",
    "088z20/4z147/1z44/8z78/1z1115/28z1172/8z470/1004z158/8z202/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0522 : QuadLayer := (.leaf (sunMask% [
    "8z18/8z865/40008z46/81z1134/2z38/2000042z76/8z26/2z17/8z99/20000002z28/4z219/1z177/4z",
    "72/2z27/8z30/8z15/2z187/8z497/1z22/400084z44/4z125/4z260/c08z25/408008z617/23z13/8z42",
    "5/2z320/301z22/202041z408/8z26/48z17/1z61/8z264/8z110/1z55/b00bz21/8000009009z15/2cz5",
    "9/48z69/2z34/40004z16/1z487/400004z29/18188z25/108108z13/88z131/100002z29/2z97/8z504/",
    "8z407/4z433/84z16/4z334/1z460/2z1699/4z976/1z1243/8z673/2z18/1000000002z404/4z57/2z53",
    "/2z136/4z339/1z38/10000002z17/8404z27/4z11/1z172/1z756/40000001z832/4z37/88z25/1z151/",
    "1z600/4000000008z1164/1z942/42z521/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0523 : QuadLayer := (.node layer6_2_part_0521 layer6_2_part_0522)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0524 : QuadLayer := (.node layer6_2_part_0520 layer6_2_part_0523)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0525 : QuadLayer := (.node layer6_2_part_0517 layer6_2_part_0524)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0526 : QuadLayer := (.leaf (sunMask% [
    "8z69/4z159/8z1304/8z442/4z48/1z10/400002z90/102002z47/1z334/8z173/8z414/1z42/1z79/2z5",
    "36/2z1412/8z306/82z10/1z1618/41z11/8z215/2z320/8z239/2z569/508z64/8000004z210/4z41/10",
    "000004z63/8z254/10000004z61/2z60/2z96/8z322/2z53/2z48/6z18/4z45/2z110/4z13/8z23/1000c",
    "z67/2z461/8z66/2z598/4z67/1z148/1z68/4z1465/1z150/1z1146/2z524/4z12/1z49/3z166/4z50/4",
    "z905/2z864/4z360/4z1847/8000004z204/3z49/2z18/4z892/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0527 : QuadLayer := (.leaf (sunMask% [
    "8z30/cz12/8z45/4z28/1004z203/4z43/61000000000cz97/82z185/cz16/2z12/2z76/41z575/2z402/",
    "18z30/2z311/4z190/1z117/480048000002001z16/42z1248/2z119/4z664/4z16/1z13/2z77/8z115/2",
    "2z22/8z512/40004z1563/1z750/2z25/dz76/208z143/4z803/2z365/1z53/84z19/4z28/4z195/8z125",
    "/2z22/4z114/2z55/4z280/8z91/8000002z319/4z102/1000808z67/4z16/2z1519/1z1166/2z167/200",
    "000002z157/1z22/4z347/2z53/4z380/az56/8z160/8z52/1z728/2z1065/4z1094/8z339/4z851/cz84",
    "/2z129/8z52/1z707/20008z756/2z200/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0528 : QuadLayer := (.node layer6_2_part_0526 layer6_2_part_0527)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0529 : QuadLayer := (.leaf (sunMask% [
    "8z53/az216/44z41/208z62/158z41/41008008z23/1cz61/8z11/20004z283/4z10/1z201/8z542/100a",
    "z40/8z187/1z421/4108z40/4z64/814z53/4z287/4z716/1z136/88z378/1z117/8z584/8z217/2z1053",
    "/400008z29/1047z41/30a006z461/81z73/18000001z601/8001z13/4z94/1z259/8z139/44z60/8z372",
    "/458z73/800002z605/88z833/104z73/2z685/2z305/4z19/3z2474/4z141/1z69/2z1850/4z138/84z7",
    "3/2z250/4z78/8z148/2z2724/8z931/4z45/1z1039/200000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0530 : QuadLayer := (.leaf (sunMask% [
    "1z151/2z217/8z78/1z1007/4z346/1008008002z515/8z102/4z3073/1z82/4z243/1z2708/100000001",
    "08z70/4z477/18z432/8z429/44z107/2z221/4z1407/4z410/8z567/408z70/4z143/102z70/1z985/1z",
    "108/2z858/1z217/4004z1886/8z872/1z1480/2z333/2z28/8z525/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0531 : QuadLayer := (.node layer6_2_part_0529 layer6_2_part_0530)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0532 : QuadLayer := (.node layer6_2_part_0528 layer6_2_part_0531)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0533 : QuadLayer := (.leaf (sunMask% [
    "2z11/4z34/2z85/1z22/4z15/200000004z37/8z46/8z411/2z84/1z11/2z32/4z76/4z106/1z44/1z111",
    "/2004z479/11z21/4z22/1z60/1028z44/8z224/4z305/204z25/2z102/2z328/1z125/2z637/1z156/2a",
    "z51/10000008z143/1z109/2z1304/2z383/820000001z578/2z51/4z837/8z44/2z62/1z45/4z522/8z2",
    "63/8z146/1z61/1z541/1z1340/4z1458/81z26/8z1514/8z196/4z1065/4z384/2z1431/2z20/8z43/40",
    "004z59/8z48/8z230/2z1120/2z24/8z1086/4z1400/11z44/40008z29/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0534 : QuadLayer := (.leaf (sunMask% [
    "6z32/1z260/4z104/1z34/43z33/8z25/42z482/5z60/2z264/1z402/8z30/41z546/8028z107/74z45/1",
    "0000000402z41/20000082081az45/6000000000588z369/348z57/108z813/3z362/1z999/1z129/2z76",
    "/8z2199/8z35/5z105/2081z46/8z575/8z534/2z146/3z215/202z46/8000000001z172/4002z89/2z97",
    "8/40018z54/4z64/1z53/1z363/84z59/481z269/8z262/2z275/80008z14/8z189/2z109/2z2840/4z81",
    "5/8z45/88z59/1z373/8z61/1z1631/8z459/2z217/8z942/4z881/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0535 : QuadLayer := (.node layer6_2_part_0533 layer6_2_part_0534)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0536 : QuadLayer := (.leaf (sunMask% [
    "1z34/148z54/28z108/8z83/2z95/21z11/40000000001081z10/2000008z13/22z86/28z256/4z228/2z",
    "25/1z288/8z128/4z196/4z11/8z309/10202z44/2z23/8z26/8z270/1z85/1z50/a001z724/4z271/8z3",
    "4/102z17/4z156/4z599/22z19/2z15/4z181/8z19/8z20/2z999/8z23/8z238/8z1336/1z496/1z33/11",
    "z15/2z201/4z834/2z443/2z180/2z39/201z106/802z904/1z289/14z35/8z990/8z495/4z221/6z36/4",
    "z175/1z23/8z958/8z34/8z576/1z32/8z75/2z31/1z184/18z34/4z1051/4z350/1z1293/8z2076/2z62",
    "7/2z31/1z187/28z67/8z145/2z109/1002z75/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0537 : QuadLayer := (.leaf (sunMask% [
    "1z273/41z530/48z118/4z325/2z206/8z452/2z91/8z72/1z1309/1z27/22z51/1z234/2z103/8z44/8z",
    "389/8z368/104z51/2z163/41z52/8z1902/4z432/22004000000004z270/8z1492/2z1227/4z3259/4z6",
    "51/1z1939/2z108/40000002z382/1z1412/8z497/1z274/4z1345/2z25/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0538 : QuadLayer := (.node layer6_2_part_0536 layer6_2_part_0537)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0539 : QuadLayer := (.node layer6_2_part_0535 layer6_2_part_0538)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0540 : QuadLayer := (.node layer6_2_part_0532 layer6_2_part_0539)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0541 : QuadLayer := (.node layer6_2_part_0525 layer6_2_part_0540)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0542 : QuadLayer := (.leaf (sunMask%
    ["4z1645/8z6944/4z1044/8z6771/8z1135/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0543 : QuadLayer := (.leaf (sunMask%
      ["1z1569/1z2232/4z39/1z11664/8z2000/2z1598/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0544 : QuadLayer := (.node layer6_2_part_0542 layer6_2_part_0543)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0545 : QuadLayer := (.leaf (sunMask% [
    "8z585/1z312/100408z37/8z15/8z375/1z150/1z362/1z46/8z27/8z2772/2z435/1z473/8z65/10002z",
    "37/1z732/44z41/8z16/2z3135/1z2459/800000008z46/48z166/4004z33/408z10/3z26/1z312/2z135",
    "/1z53/100000010000004z278/2z182/204z513/41z20/az10/100000002z89/8z1986/84z149/8z14/10",
    "001z363/40000000004z43/2z24/4z15/8z754/8z890/2z24/8z70/1z898/4z86/a800008000000010000",
    "100000002z13/4z397/1z53/1z307/2002z17/40000002z258/20002z14/400001z18/1z58/200000"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0546 : QuadLayer := (.leaf (sunMask%
    ["4z439/2z1789/4z509/2z46/1z7891/8z6527/8z843/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0547 : QuadLayer := (.node layer6_2_part_0545 layer6_2_part_0546)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0548 : QuadLayer := (.node layer6_2_part_0544 layer6_2_part_0547)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0549 : QuadLayer := (.leaf (sunMask%
    ["2z2002/1z870/1z4145/8z5626/4z2559/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0550 : QuadLayer := (.leaf (sunMask% [
    "2z3336/8z339/1z14/8z19/22z83/200010000804z12/84z30/1z599/8z141/4z127/10000000002z15/4",
    "z36/8z11/2008z1989/2z1874/8z13/2001z13/2z16/1z277/4z408/2z138/2z30/8z104/4z416/402z18",
    "/4z37/2z1230/8z326/8z338/2z200/2001z13/8z636/2z85/1z400/6z33/4101z565/1z13/4z527/1000",
    "000008z26/4z40/20000008z57/1z18/4z22/2z1531/1z703/4z81/100001z78/8z18/700000240000008",
    "1z10/8z641/204z45/4000000004z905/10001z15/80000040000000008z53/4z567/2z36/4z276/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0551 : QuadLayer := (.node layer6_2_part_0549 layer6_2_part_0550)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0552 : QuadLayer := (.leaf (sunMask%
    ["2z2234/2z2715/8z63/1z3491/2z1340/8z2480/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0553 : QuadLayer := (.leaf (sunMask%
      ["8z1227/1z2909/4z4055/4z974/8z19/2z6505/4z826/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0554 : QuadLayer := (.node layer6_2_part_0552 layer6_2_part_0553)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0555 : QuadLayer := (.node layer6_2_part_0551 layer6_2_part_0554)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0556 : QuadLayer := (.node layer6_2_part_0548 layer6_2_part_0555)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0557 : QuadLayer := (.leaf (sunMask% [
    "2z288/10000000002z57/88z36/8z52/1z126/4z35/1z105/2z478/1z31/900002z44/4z56/11z433/12z",
    "32/80002z70/3z36/1z2144/8z306/1z634/8z2738/8z169/8z81/1z448/4z11/1z194/4z866/4z460/4z",
    "190/1z1369/2z947/2z269/2z181/8z12/4z225/2z105/2004000000001z38/2z512/2z326/4z752/1z24",
    "3/4z1082/1z246/2z323/2z42/4z929/82z13/4z92/104z13/8z325/4z51/3008z43/200002z1034/48z1",
    "49/8z538/a0020008000004z94/1z277/1z10/12z36/8z29/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0558 : QuadLayer := (.leaf (sunMask%
      ["8z10/4z6148/1z2790/8z362/8z47/1z1365/4z1304/8z42/8400000002z2339/8z4287/8z1452/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0559 : QuadLayer := (.node layer6_2_part_0557 layer6_2_part_0558)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0560 : QuadLayer := (.leaf (sunMask% [
    "8z60/1004z61/8z44/a084z22/2100000000042z25/1z58/404z202/4z61/1z69/26z298/14z25/2z519/",
    "4z217/1z324/10004z2016/2z325/902z12/8000001z2198/8z1673/2z1089/2z1152/2z539/20004z903",
    "/4z1075/4z651/1z211/2z357/2z1364/1z727/2z1078/8z1139/4z424/8z1177/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0561 : QuadLayer := (.leaf (sunMask%
      ["8z421/8z322/1z4518/408z3044/8z453/4z7756/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0562 : QuadLayer := (.node layer6_2_part_0560 layer6_2_part_0561)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0563 : QuadLayer := (.node layer6_2_part_0559 layer6_2_part_0562)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0564 : QuadLayer := (.leaf (sunMask% [
    "402z42/2z554/2z671/8z197/2z157/4z395/1000000004z177/4z147/2z198/8z641/4z28/2z200/4z37",
    "6/2z43/8z166/1z522/1z29/1z83/1z38/8z193/2z214/80080008z45/8z409/1z1412/8z1919/1z190/2",
    "z370/201z323/11z42/18z45/2z19/11z32/2z39/8z32/41z42/1z2547/4z922/1z326/2z773/8z231/8z",
    "1024/2z272/1z180/4z475/8z701/841z56/1z15/8z31/11z391/201002z80/14008z14/2000001z192/1",
    "z130/2z439/2z103/402004z248/20000088z42/2z911/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0565 : QuadLayer := (.leaf (sunMask% [
    "8z651/2z2706/4z405/102004041002001002z30/4z217/4z182/1z1190/80002z89/4z13/1z38/8z507/",
    "4z199/2z16/1z978/2z1725/404z117/2z38/2z171/188z98/4000001001z550/8z1519/8z365/442z28/",
    "10000004z1221/1z869/1z137/4z135/8z169/8z2131/8z1020/1z92/8z1270/8z1214/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0566 : QuadLayer := (.node layer6_2_part_0564 layer6_2_part_0565)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0567 : QuadLayer := (.leaf (sunMask%
    ["4z294/81z629/2z22/2z3784/4z36/440000008z1693/8z4566/2z4894/8z1561/1z2963/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0568 : QuadLayer := (.leaf (sunMask%
    ["4002z2464/4z1950/8z151/8z350/1z7328/4z8267/"]))
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0569 : QuadLayer := (.node layer6_2_part_0567 layer6_2_part_0568)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0570 : QuadLayer := (.node layer6_2_part_0566 layer6_2_part_0569)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0571 : QuadLayer := (.node layer6_2_part_0563 layer6_2_part_0570)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0572 : QuadLayer := (.node layer6_2_part_0556 layer6_2_part_0571)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0573 : QuadLayer := (.node layer6_2_part_0541 layer6_2_part_0572)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0574 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0575 : QuadLayer := (.node layer6_2_part_0573 layer6_2_part_0574)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0576 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0577 : QuadLayer := (.node layer6_2_part_0575 layer6_2_part_0576)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0578 : QuadLayer := (.leaf 0)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0579 : QuadLayer := (.node layer6_2_part_0577 layer6_2_part_0578)
/-- Generated certificate helper. -/
noncomputable def layer6_2_part_0580 : QuadLayer := (.node layer6_2_part_0510 layer6_2_part_0579)

/-- Generated certificate root. -/
noncomputable def L2 : QuadLayer := layer6_2_part_0580

end Sun273568.Quad.Prune6
