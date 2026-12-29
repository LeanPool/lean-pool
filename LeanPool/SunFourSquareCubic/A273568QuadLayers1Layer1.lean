/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568QuadLayers1Masks
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers1 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite

/-- Four-prime pruning layer `L1` for the quad layers1layer1 case. -/
noncomputable def L1 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf
    certificateQuadLayers1Mask288)) (.node (.leaf certificateQuadLayers1Mask289) (.leaf (sunMask%
    ["1z2447/1z540/8z2072/1z122/4z1297/8z123/1z222/"])))) (.node (.node (.leaf
    certificateQuadLayers1Mask290) (.leaf (sunMask%
    ["1z231/2z189/2z387/1z762/80001z145/1z3755/"]))) (.node (.leaf (sunMask%
    ["1z963/1z3757/8z936/8z36/1z1052/"])) (.leaf (sunMask% ["1z47/8z660/8z2953/8z2026/"])))))
    (.node (.node (.node (.leaf (sunMask% ["8z2000/2z43/8z426/4z2130/"])) (.leaf (sunMask%
    ["4z864/4z1232/8z4189/8z16/4z395/"]))) (.node (.leaf (sunMask%
    ["1z1610/20000000004z232/2z328/1z271/8z189/8z1447/"])) (.leaf
    certificateQuadLayers1Mask291))) (.node (.node (.leaf (sunMask%
    ["4z1439/8z819/1z2208/2z399/2z720/8z1006/1z93/"])) (.leaf certificateQuadLayers1Mask292))
    (.node (.leaf certificateQuadLayers1Mask293) (.leaf 0x0))))) (.node (.node (.node (.node
    (.leaf (sunMask% ["8z201/2z4400/"])) (.leaf (sunMask%
    ["4z217/1z2165/8z1747/1z2324/2z529/"]))) (.node (.leaf (sunMask%
    ["1z315/4z3293/1z1397/8z1218/4z807/"])) (.leaf (sunMask% ["8z176/2z1849/"])))) (.node (.node
    (.leaf certificateQuadLayers1Mask294) (.leaf certificateQuadLayers1Mask295)) (.node (.leaf
    certificateQuadLayers1Mask296) (.leaf certificateQuadLayers1Mask297)))) (.node (.node (.node
    (.leaf certificateQuadLayers1Mask298) (.leaf certificateQuadLayers1Mask299)) (.node (.leaf
    certificateQuadLayers1Mask300) (.leaf (sunMask%
    ["8z116/2z1201/2z858/4z1809/8z887/8z832/8z237/4z644/"])))) (.node (.node (.leaf
    certificateQuadLayers1Mask301) (.leaf certificateQuadLayers1Mask302)) (.node (.leaf
    certificateQuadLayers1Mask303) (.leaf (sunMask%
    ["8z99/2z1741/8z477/2z355/1z548/8z1788/2z237/1z609/"]))))))) (.node (.node (.node (.node
    (.node (.leaf (sunMask% ["8z74/2z199/2z2230/2z583/2z315/4z1601/1z238/8z556/"])) (.leaf
    certificateQuadLayers1Mask304)) (.node (.leaf certificateQuadLayers1Mask305) (.leaf
    certificateQuadLayers1Mask306))) (.node (.node (.leaf (sunMask%
    ["8z62/8z1571/2z507/4z2630/1z182/1z922/1z238/8z491/"])) (.leaf
    certificateQuadLayers1Mask307)) (.node (.leaf certificateQuadLayers1Mask308) (.leaf
    certificateQuadLayers1Mask309)))) (.node (.node (.node (.leaf certificateQuadLayers1Mask310)
    (.leaf certificateQuadLayers1Mask311)) (.node (.leaf certificateQuadLayers1Mask312) (.leaf
    certificateQuadLayers1Mask313))) (.node (.node (.leaf certificateQuadLayers1Mask314) (.leaf
    certificateQuadLayers1Mask315)) (.node (.leaf certificateQuadLayers1Mask316) (.leaf
    certificateQuadLayers1Mask317))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers1Mask318) (.leaf (sunMask% ["1z1956/2z1809/4z3454/"]))) (.node (.leaf
    certificateQuadLayers1Mask319) (.leaf certificateQuadLayers1Mask320))) (.node (.node (.leaf
    certificateQuadLayers1Mask321) (.leaf certificateQuadLayers1Mask322)) (.node (.leaf
    certificateQuadLayers1Mask323) (.leaf certificateQuadLayers1Mask324)))) (.node (.node (.node
    (.leaf certificateQuadLayers1Mask325) (.leaf certificateQuadLayers1Mask326)) (.node (.leaf
    certificateQuadLayers1Mask327) (.leaf certificateQuadLayers1Mask328))) (.node (.node (.leaf
    certificateQuadLayers1Mask329) (.leaf certificateQuadLayers1Mask330)) (.node (.leaf
    certificateQuadLayers1Mask331) (.leaf (sunMask% ["4z4874/2z288/4z2062/"])))))))) (.node
    (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["2z715/8z39/4z672/2z39/11z23/8z502/1z1807/1z44/1z2112/4z1066/"])) (.leaf
    certificateQuadLayers1Mask332)) (.node (.leaf certificateQuadLayers1Mask333) (.leaf
    certificateQuadLayers1Mask334))) (.node (.node (.leaf certificateQuadLayers1Mask335) (.leaf
    certificateQuadLayers1Mask336)) (.node (.leaf (sunMask%
    ["8z24/2z589/8z2175/4z1577/8z22/6z261/1z80/4z346/1z1315/2z563/"])) (.leaf
    certificateQuadLayers1Mask337)))) (.node (.node (.node (.leaf certificateQuadLayers1Mask338)
    (.leaf certificateQuadLayers1Mask339)) (.node (.leaf certificateQuadLayers1Mask340) (.leaf
    (sunMask% ["8z443/8z36/1z1376/4z526/1z691/4z660/2z1058/2z1510/4z654/"])))) (.node (.node
    (.leaf (sunMask% ["8z4310/4z1420/"])) (.leaf (sunMask% ["1z4806/4z1113/1z306/"]))) (.node
    (.leaf certificateQuadLayers1Mask341) (.leaf (sunMask% ["1z982/1z1534/1z29/1z3668/"]))))))
    (.node (.node (.node (.node (.leaf (sunMask% ["8z1164/1z401/2z1603/4z66/1z580/1z215/"]))
    (.leaf certificateQuadLayers1Mask342)) (.node (.leaf certificateQuadLayers1Mask343) (.leaf
    (sunMask% ["4z2296/2z1408/8z845/2z983/4z229/"])))) (.node (.node (.leaf (sunMask%
    ["4z3438/4z1420/"])) (.leaf (sunMask% ["8z1365/8z3435/4z1420/"]))) (.node (.leaf
    certificateQuadLayers1Mask344) (.leaf (sunMask% ["8z11/4z849/8z1513/8z520/2z1158/"])))))
    (.node (.node (.node (.leaf (sunMask% ["9z658/8z13/1z4134/1z94/14z1504/4z11/48z81/"])) (.leaf
    certificateQuadLayers1Mask345)) (.node (.leaf certificateQuadLayers1Mask346) (.leaf
    certificateQuadLayers1Mask347))) (.node (.node (.leaf (sunMask% ["2z6643/"])) (.leaf
    (sunMask% ["8z207/8z349/1z153/2z17/2z124/8z106/1z952/1z2447/1z2876/"]))) (.node (.leaf
    certificateQuadLayers1Mask348) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf
    certificateQuadLayers1Mask349) (.leaf certificateQuadLayers1Mask350)) (.node (.leaf (sunMask%
    ["8z906/4z1788/2z2484/2z174/"])) (.leaf certificateQuadLayers1Mask351))) (.node (.node (.leaf
    (sunMask% ["8z11/1z272/4z12/8z28/1z624/1z2323/1z1348/1z710/1z946/8z35/84z610/"])) (.leaf
    (sunMask% ["1z4652/az78/1z15/8z1661/2z627/"]))) (.node (.leaf (sunMask%
    ["1z244/2z5335/8z1456/"])) (.leaf (sunMask% ["2z681/2z201/2z2362/2z665/8z1574/"]))))) (.node
    (.node (.node (.leaf certificateQuadLayers1Mask352) (.leaf (sunMask%
    ["8z241/4z41/1z285/8z1817/2z306/8z581/8z709/8z111/"]))) (.node (.leaf
    certificateQuadLayers1Mask353) (.leaf certificateQuadLayers1Mask354))) (.node (.node (.leaf
    certificateQuadLayers1Mask355) (.leaf (sunMask% ["1z2821/2z2217/8z867/2z1129/"]))) (.node
    (.leaf (sunMask% ["1z88/8z2640/2z85/4z1426/4z36/801z1938/4z211/8z604/"])) (.leaf (sunMask%
    ["8z1639/5z284/1z1274/8z18/2z835/4000004z475/1z229/2z2340/"])))))) (.node (.node (.node
    (.node (.leaf certificateQuadLayers1Mask356) (.leaf certificateQuadLayers1Mask357)) (.node
    (.leaf (sunMask% ["8z258/4z5273/4z816/"])) (.leaf (sunMask%
    ["2z596/az887/2z2206/4z146/402z2540/"])))) (.node (.node (.leaf
    certificateQuadLayers1Mask358) (.leaf certificateQuadLayers1Mask359)) (.node (.leaf
    certificateQuadLayers1Mask360) (.leaf certificateQuadLayers1Mask361)))) (.node (.node (.node
    (.leaf (sunMask% ["1z4352/"])) (.leaf certificateQuadLayers1Mask362)) (.node (.leaf
    certificateQuadLayers1Mask363) (.leaf (sunMask%
    ["2z2426/4z607/4z79/2z488/2z2375/2z46/2z60/8z509/8z247/"])))) (.node (.node (.leaf (sunMask%
    ["2z2702/"])) (.leaf certificateQuadLayers1Mask364)) (.node (.leaf
    certificateQuadLayers1Mask365) (.leaf (sunMask%
    ["1z1035/1z61/1z2320/8z896/1z1231/1z46/1z35/4z296/4z250/"]))))))))) (.node (.node (.node
    (.node (.node (.node (.node (.leaf certificateQuadLayers1Mask366) (.leaf (sunMask%
    ["40002z1469/4z2374/4z1057/1z552/4z1277/"]))) (.node (.leaf certificateQuadLayers1Mask367)
    (.leaf certificateQuadLayers1Mask368))) (.node (.node (.leaf certificateQuadLayers1Mask369)
    (.leaf certificateQuadLayers1Mask370)) (.node (.leaf (sunMask%
    ["40000000008z1367/8z616/2z694/8z2010/8z1311/"])) (.leaf certificateQuadLayers1Mask371))))
    (.node (.node (.node (.leaf (sunMask% ["4z45/4z1744/2z4878/"])) (.leaf
    certificateQuadLayers1Mask372)) (.node (.leaf certificateQuadLayers1Mask373) (.leaf
    certificateQuadLayers1Mask374))) (.node (.node (.leaf (sunMask% ["4z94/8z946/2z4878/"]))
    (.leaf certificateQuadLayers1Mask375)) (.node (.leaf certificateQuadLayers1Mask376) (.leaf
    certificateQuadLayers1Mask377))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers1Mask378) (.leaf (sunMask%
    ["400002z345/1z1003/8z1398/4z177/az449/2z388/8z567/"]))) (.node (.leaf
    certificateQuadLayers1Mask379) (.leaf certificateQuadLayers1Mask380))) (.node (.node (.leaf
    certificateQuadLayers1Mask381) (.leaf certificateQuadLayers1Mask382)) (.node (.leaf
    certificateQuadLayers1Mask383) (.leaf certificateQuadLayers1Mask384)))) (.node (.node (.node
    (.leaf certificateQuadLayers1Mask385) (.leaf certificateQuadLayers1Mask386)) (.node (.leaf
    certificateQuadLayers1Mask387) (.leaf certificateQuadLayers1Mask388))) (.node (.node (.leaf
    certificateQuadLayers1Mask389) (.leaf certificateQuadLayers1Mask390)) (.node (.leaf
    certificateQuadLayers1Mask391) (.leaf (sunMask%
    ["1z269/808z450/1z991/4z1482/404z297/1z114/2z1073/"]))))))) (.node (.node (.node (.node
    (.node (.leaf certificateQuadLayers1Mask392) (.leaf certificateQuadLayers1Mask393)) (.node
    (.leaf (sunMask% ["2z153/1z123/2z3056/4z470/4z696/"])) (.leaf (sunMask%
    ["4z662/1000001z1182/1z2898/1z447/"])))) (.node (.node (.leaf (sunMask%
    ["8z2174/8z136/8z71/1z780/4z518/"])) (.leaf (sunMask% ["8z426/2z375/2z10/4z893/2z752/"])))
    (.node (.leaf certificateQuadLayers1Mask394) (.leaf certificateQuadLayers1Mask395)))) (.node
    (.node (.node (.leaf certificateQuadLayers1Mask396) (.leaf (sunMask% ["1z4615/1z242/"])))
    (.node (.leaf certificateQuadLayers1Mask397) (.leaf certificateQuadLayers1Mask398))) (.node
    (.node (.leaf certificateQuadLayers1Mask399) (.leaf (sunMask% ["1z251/8z36/2z583/8z1745/"])))
    (.node (.leaf certificateQuadLayers1Mask400) (.leaf (sunMask%
    ["21z2771/4z418/2z623/8z2625/"])))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers1Mask401) (.leaf certificateQuadLayers1Mask402)) (.node (.leaf
    certificateQuadLayers1Mask403) (.leaf 0x0))) (.node (.node (.leaf
    certificateQuadLayers1Mask404) (.leaf certificateQuadLayers1Mask405)) (.node (.leaf
    certificateQuadLayers1Mask406) (.leaf certificateQuadLayers1Mask407)))) (.node (.node (.node
    (.leaf certificateQuadLayers1Mask408) (.leaf certificateQuadLayers1Mask409)) (.node (.leaf
    certificateQuadLayers1Mask410) (.leaf (sunMask% ["8z112/10002z1563/8z338/"])))) (.node (.node
    (.leaf certificateQuadLayers1Mask411) (.leaf (sunMask%
    ["1z755/8z1714/8z12/1z143/4z46/1z449/4z985/"]))) (.node (.leaf certificateQuadLayers1Mask412)
    (.leaf (sunMask% ["1z330/1z1564/8z241/4z1189/"])))))))) (.node (.node (.node (.node (.node
    (.node (.leaf (sunMask% ["2z634/4z615/1z3766/1z205/4z16/4z470/1z179/8z58/1004z616/1z648/"]))
    (.leaf (sunMask% ["2z81/1z12/2z16/2z94/2z410/108z140/4z1013/8z64/4z1842/"]))) (.node (.leaf
    (sunMask% ["1z4384/1z760/1z1268/"])) (.leaf certificateQuadLayers1Mask413))) (.node (.node
    (.leaf certificateQuadLayers1Mask414) (.leaf certificateQuadLayers1Mask415)) (.node (.leaf
    certificateQuadLayers1Mask416) (.leaf certificateQuadLayers1Mask417)))) (.node (.node (.node
    (.leaf certificateQuadLayers1Mask418) (.leaf certificateQuadLayers1Mask419)) (.node (.leaf
    certificateQuadLayers1Mask420) (.leaf certificateQuadLayers1Mask421))) (.node (.node (.leaf
    (sunMask% ["8z1689/8z3932/1z1268/"])) (.leaf certificateQuadLayers1Mask422)) (.node (.leaf
    certificateQuadLayers1Mask423) (.leaf (sunMask%
    ["48z138/11z23/1z189/1z164/1z903/4z286/8z1541/4z2387/"])))))) (.node (.node (.node (.node
    (.leaf certificateQuadLayers1Mask424) (.leaf certificateQuadLayers1Mask425)) (.node (.leaf
    certificateQuadLayers1Mask426) (.leaf certificateQuadLayers1Mask427))) (.node (.node (.leaf
    certificateQuadLayers1Mask428) (.leaf certificateQuadLayers1Mask429)) (.node (.leaf
    certificateQuadLayers1Mask430) (.leaf certificateQuadLayers1Mask431)))) (.node (.node (.node
    (.leaf (sunMask% ["1z6644/2z294/"])) (.leaf certificateQuadLayers1Mask432)) (.node (.leaf
    (sunMask% ["8z1954/10002z56/8z426/2z3843/"])) (.leaf certificateQuadLayers1Mask433))) (.node
    (.node (.leaf certificateQuadLayers1Mask434) (.leaf certificateQuadLayers1Mask435)) (.node
    (.leaf certificateQuadLayers1Mask436) (.leaf certificateQuadLayers1Mask437)))))) (.node
    (.node (.node (.node (.node (.leaf certificateQuadLayers1Mask438) (.leaf
    certificateQuadLayers1Mask439)) (.node (.leaf certificateQuadLayers1Mask440) (.leaf
    certificateQuadLayers1Mask441))) (.node (.node (.leaf certificateQuadLayers1Mask442) (.leaf
    (sunMask% ["2z1471/4000004z2061/8z1304/1z301/4z196/4z134/1z695/2z167/8z174/"]))) (.node
    (.leaf certificateQuadLayers1Mask443) (.leaf certificateQuadLayers1Mask444)))) (.node (.node
    (.node (.leaf (sunMask%
    ["8z15/42z29/2z711/80cz15/6z29/2z15/1z686/9z4510/2z140/2z156/4z932/"])) (.leaf
    certificateQuadLayers1Mask445)) (.node (.leaf certificateQuadLayers1Mask446) (.leaf
    certificateQuadLayers1Mask447))) (.node (.node (.leaf certificateQuadLayers1Mask448) (.leaf
    certificateQuadLayers1Mask449)) (.node (.leaf certificateQuadLayers1Mask450) (.leaf
    certificateQuadLayers1Mask451))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["2z111/1z23/8z331/2z80/84z19/2z6665/"])) (.leaf certificateQuadLayers1Mask452)) (.node
    (.leaf certificateQuadLayers1Mask453) (.leaf certificateQuadLayers1Mask454))) (.node (.node
    (.leaf certificateQuadLayers1Mask455) (.leaf (sunMask%
    ["1z595/2z1660/8z426/2z1355/2z163/2z189/2z1939/8z671/1z120/"]))) (.node (.leaf
    certificateQuadLayers1Mask456) (.leaf certificateQuadLayers1Mask457)))) (.node (.node (.node
    (.leaf (sunMask% ["8z800/2z589/28z1118/4z1241/8z270/1z25/4z1350/"])) (.leaf (sunMask%
    ["2z4527/4z774/"]))) (.node (.leaf (sunMask% ["2z1430/8z4625/4z146/4z251/1z522/"])) (.leaf
    certificateQuadLayers1Mask458))) (.node (.node (.leaf certificateQuadLayers1Mask459) (.leaf
    (sunMask% ["2z329/3z206/2z31/4z16/1z1210/8z534/2z118/8z16/2z67/1z315/44z399/"]))) (.node
    (.leaf certificateQuadLayers1Mask460) (.leaf certificateQuadLayers1Mask461))))))))) (.node
    (.node (.node (.node (.node (.node (.node (.node (.leaf (sunMask% ["4z3813/"])) (.leaf
    (sunMask% ["2z615/8008z16/2z248/4z774/"]))) (.node (.leaf (sunMask%
    ["2z1161/2z20/8z48/1z1535/1z369/4z66/50000008z1205/8z109/4z774/"])) (.leaf (sunMask%
    ["1z142/400000008z1729/1z571/2z396/1z1221/"])))) (.node (.node (.leaf
    certificateQuadLayers1Mask462) (.leaf certificateQuadLayers1Mask463)) (.node (.leaf
    certificateQuadLayers1Mask464) (.leaf certificateQuadLayers1Mask465)))) (.node (.node (.node
    (.leaf (sunMask% ["4z3961/1z982/4z1569/"])) (.leaf certificateQuadLayers1Mask466)) (.node
    (.leaf certificateQuadLayers1Mask467) (.leaf certificateQuadLayers1Mask468))) (.node (.node
    (.leaf (sunMask% ["4z3172/1z111/4z2422/"])) (.leaf certificateQuadLayers1Mask469)) (.node
    (.leaf certificateQuadLayers1Mask470) (.leaf certificateQuadLayers1Mask471))))) (.node (.node
    (.node (.node (.leaf (sunMask% ["8z33/1z6794/"])) (.leaf (sunMask%
    ["4z1629/8z895/1z1322/8z783/"]))) (.node (.leaf (sunMask%
    ["2z1609/1z2042/8z1090/2z96/8z369/8z1448/"])) (.leaf (sunMask% ["2z154/4z2440/1z3009/"]))))
    (.node (.node (.leaf (sunMask% ["4z17/1z6033/"])) (.leaf (sunMask%
    ["2z1090/2z1091/8z379/4z47/8z967/1z2323/"]))) (.node (.leaf (sunMask%
    ["4z1183/2z730/2z2376/1z518/"])) (.leaf (sunMask% ["2z772/1z539/2z4292/"]))))) (.node (.node
    (.node (.leaf (sunMask% ["4z2164/2z2612/8z2009/"])) (.leaf (sunMask%
    ["2z791/4z12/1z1042/2z3803/"]))) (.node (.leaf certificateQuadLayers1Mask472) (.leaf 0x0)))
    (.node (.node (.leaf (sunMask% ["8z2579/4z521/1z2864/"])) (.leaf
    certificateQuadLayers1Mask473)) (.node (.leaf (sunMask% ["2z514/8z275/2z10/8z4849/"])) (.leaf
    0x0)))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune1
