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

/-- Four-prime pruning layer `L2` for the quad layers1layer2 case. -/
noncomputable def L2 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z5475/40000001z100/2z823/1z226/"]))) (.node (.leaf (sunMask% ["4z1544/"])) (.leaf
    (sunMask% ["8z3840/"])))) (.node (.node (.leaf (sunMask% ["8z1451/az4001/"])) (.leaf
    (sunMask% ["1z421/2z387/1z4668/"]))) (.node (.leaf (sunMask% ["8z2026/"])) (.leaf (sunMask%
    ["8z2026/"]))))) (.node (.node (.node (.leaf (sunMask% ["8z4602/"])) (.leaf (sunMask%
    ["8z4602/"]))) (.node (.leaf (sunMask% ["1z2182/1z461/8z1447/"])) (.leaf (sunMask%
    ["8z2351/az2385/"])))) (.node (.node (.leaf (sunMask% ["2z2221/"])) (.leaf (sunMask%
    ["4z5339/"]))) (.node (.leaf (sunMask% ["1z6117/2z70/1z12/2z212/4z88/"])) (.leaf 0x0)))))
    (.node (.node (.node (.node (.leaf (sunMask% ["8z4602/"])) (.leaf (sunMask% ["8z4602/"])))
    (.node (.leaf (sunMask% ["8z2026/"])) (.leaf (sunMask% ["8z2026/"])))) (.node (.node (.leaf
    (sunMask% ["8z669/4z284/5z496/2z929/2z282/1z901/1z1886/"])) (.leaf 0x0)) (.node (.leaf 0x0)
    (.leaf (sunMask% ["8z138/1z58/8z368/4z1186/4z795/8z628/5z1756/"]))))) (.node (.node (.node
    (.leaf (sunMask% ["2z3009/"])) (.leaf (sunMask%
    ["2z1153/2z141/88z2420/2z428/8z34/4z99/8z206/"]))) (.node (.leaf
    certificateQuadLayers1Mask474) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["4z4832/"]))
    (.leaf certificateQuadLayers1Mask475)) (.node (.leaf (sunMask%
    ["2z837/2z188/12z1233/1z123/4z66/2z214/4z82/"])) (.leaf 0x0)))))) (.node (.node (.node (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["8z189/9z1259/2z2064/8z10/1z273/1z634/1z229/"]))) (.node
    (.leaf certificateQuadLayers1Mask476) (.leaf (sunMask% ["4z4171/"])))) (.node (.node (.leaf
    0x0) (.leaf certificateQuadLayers1Mask477)) (.node (.leaf (sunMask%
    ["8z236/22z988/8z564/4z59/2z523/8z505/2z75/"])) (.leaf (sunMask% ["2z5585/"]))))) (.node
    (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z1103/4z142/2z46/48z435/1z494/4z227/4z895/1z535/4z602/"]))) (.node (.leaf (sunMask%
    ["4z796/1z658/2z230/4z188/24z46/8z939/8z924/1z440/4z364/"])) (.leaf 0x0))) (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["4z439/4z93/44z140/1z1120/2z299/1z1149/2z1263/2z193/4z306/"])))
    (.node (.leaf (sunMask% ["4z1016/4z649/2z744/4z142/1z141/44z226/4z326/4z288/8z876/"])) (.leaf
    0x0))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["1z28/1z47/4z20/2z287/4z85/2z775/1z3966/1z1203/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["8z4875/24z30/1z1438/"])) (.leaf (sunMask% ["1z17/4z12/2408z58/8z80/1z4182/4z142/"]))))
    (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z653/1z3802/8z375/8z778/8z1227/10000000002z177/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z505/8z785/2z1167/1z1193/4z3027/1004z166/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["108z22/1z3620/2z1939/"])) (.leaf (sunMask% ["8z7027/"]))) (.node (.leaf (sunMask%
    ["4z2682/24z38/4z2569/"])) (.leaf (sunMask% ["8z6345/"])))) (.node (.node (.leaf (sunMask%
    ["2z2583/81z19/8z4424/"])) (.leaf (sunMask% ["1z74/4z40/40000002z18/142z1183/2z149/"])))
    (.node (.leaf (sunMask% ["2z28/4z94/1z18/8z69/1z99/2z4974/8z769/2z959/"])) (.leaf 0x0)))))))
    (.node (.node (.node (.node (.node (.node (.leaf (sunMask% ["2z1428/2z39/1z5560/"])) (.leaf
    (sunMask% ["4z379/4z16/2z1406/4z49/20400000000041z3756/8z1575/"]))) (.node (.leaf (sunMask%
    ["2z718/4z841/4z2306/"])) (.leaf (sunMask%
    ["8z897/1z814/2z110/1z1159/2z472/1z2767/2z626/"])))) (.node (.node (.leaf (sunMask%
    ["4z526/4z356/8z2295/"])) (.leaf (sunMask%
    ["8z427/1z3720/4z141/8z637/8z149/1z712/1z1009/"]))) (.node (.leaf (sunMask%
    ["8z3753/8z22/4z2569/"])) (.leaf (sunMask%
    ["4z189/4z28/4z1158/1z125/1z2683/48z18/200000008z1955/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["4z229/2z101/1z259/8z371/8z80/4z13/8z4565/4z729/8z81/"])) (.leaf 0x0)) (.node
    (.leaf certificateQuadLayers1Mask478) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["4z1420/"])) (.leaf (sunMask% ["1z4806/4z1420/"]))) (.node (.leaf (sunMask%
    ["2z32/8z109/8z563/8z2618/1z68/100020102z92/4z1158/2z583/"])) (.leaf 0x0))))) (.node (.node
    (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z160/8z5704/8z57/1z303/"]))) (.node (.leaf
    (sunMask% ["1z1320/1z241/1102z11/4z10/2z29/2z130/4z1238/8z412/"])) (.leaf (sunMask%
    ["4z5765/"])))) (.node (.node (.leaf (sunMask% ["4z1420/"])) (.leaf (sunMask% ["4z1420/"])))
    (.node (.leaf (sunMask% ["8z229/2z1457/1z1563/10002z1833/"])) (.leaf 0x0)))) (.node (.node
    (.node (.leaf (sunMask% ["8z5761/48z81/"])) (.leaf (sunMask% ["8z41/1z2598/8z266/"]))) (.node
    (.leaf (sunMask% ["4z1051/2z695/2z189/100020000000004z1687/4z135/"])) (.leaf (sunMask%
    ["108z1351/4z1495/2z538/4z864/1z134/4z2109/1z620/"])))) (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["8z7239/"]))) (.node (.leaf (sunMask%
    ["102z1715/2z1885/1000001z18/2z166/4z1048/1z10/4z591/"])) (.leaf 0x0)))))) (.node (.node
    (.node (.node (.node (.leaf (sunMask% ["1z980/8z678/1z555/8z2132/8z2442/"])) (.leaf (sunMask%
    ["1z94/1z243/2z1748/8z54/1z1341/2z1018/1z26/"]))) (.node (.leaf (sunMask% ["2z174/"])) (.leaf
    (sunMask% ["1z1677/2z3562/4z1491/"])))) (.node (.node (.leaf (sunMask%
    ["4z12/8z2977/1z3654/"])) (.leaf (sunMask% ["1z7037/"]))) (.node (.leaf (sunMask%
    ["1z7037/"])) (.leaf (sunMask% ["2z3246/2z2240/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["2080000000008z433/1z3018/4z635/"])) (.leaf (sunMask% ["8z4098/"]))) (.node (.leaf (sunMask%
    ["4z411/10080001z3467/8z451/2z174/"])) (.leaf certificateQuadLayers1Mask479))) (.node (.node
    (.leaf (sunMask% ["4z102/8z598/8z555/1z4205/8z1271/"])) (.leaf (sunMask%
    ["1z2821/2z4215/"]))) (.node (.leaf (sunMask% ["1z6220/4z816/"])) (.leaf 0x0))))) (.node
    (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z4552/"]))) (.node (.leaf (sunMask%
    ["4z816/"])) (.leaf (sunMask% ["2z5784/"])))) (.node (.node (.leaf (sunMask%
    ["2z1543/2z1482/4z250/1z33/400100000008z47/8z1779/"])) (.leaf (sunMask%
    ["2z475/1z491/4z2117/4z1129/"]))) (.node (.leaf (sunMask%
    ["8z1544/1z1537/4z272/1z190/1z1225/4z191/1z437/"])) (.leaf (sunMask%
    ["4z476/1z2836/4z993/4z116/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z3673/1z31/82z767/"]))) (.node (.leaf (sunMask% ["1z1994/1z1980/"])) (.leaf 0x0))) (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["2z1852/8z3441/"]))) (.node (.leaf (sunMask%
    ["2z2217/4z18/3z483/"])) (.leaf 0x0)))))))) (.node (.node (.node (.node (.node (.node (.node
    (.leaf (sunMask% ["4000040000002000000002z5241/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["1z1159/2z2311/84z502/"])) (.leaf (sunMask% ["8z1992/"])))) (.node (.node (.leaf (sunMask%
    ["9z23/800001z4006/"])) (.leaf (sunMask% ["2z771/2z3721/5z800/"]))) (.node (.leaf 0x0) (.leaf
    (sunMask% ["1z3445/"]))))) (.node (.node (.node (.leaf (sunMask% ["2z4878/"])) (.leaf
    (sunMask% ["4z7047/"]))) (.node (.leaf (sunMask% ["2z1742/"])) (.leaf (sunMask%
    ["4z3994/"])))) (.node (.node (.leaf (sunMask% ["2z4878/"])) (.leaf (sunMask% ["4z3204/"])))
    (.node (.leaf (sunMask% ["8z6161/"])) (.leaf (sunMask% ["4z5229/"])))))) (.node (.node (.node
    (.node (.leaf (sunMask% ["2z1018/4z2350/1z3195/"])) (.leaf 0x0)) (.node (.leaf
    certificateQuadLayers1Mask480) (.leaf (sunMask% ["1z1702/1z2571/1z1056/"])))) (.node (.node
    (.leaf (sunMask% ["8z2002/"])) (.leaf (sunMask% ["82z1449/8z1712/1z250/"]))) (.node (.leaf
    (sunMask% ["1z5190/"])) (.leaf (sunMask% ["1z2838/44z2435/2z55/"]))))) (.node (.node (.node
    (.leaf (sunMask% ["2z3324/2z222/8z1992/2z119/1z676/4z104/2z517/"])) (.leaf (sunMask%
    ["4z3198/"]))) (.node (.leaf (sunMask% ["1z1898/2z760/1z1153/1z1329/4z163/2z301/4z696/"]))
    (.leaf (sunMask% ["1z2201/"])))) (.node (.node (.leaf certificateQuadLayers1Mask481) (.leaf
    (sunMask% ["1z1676/8z1424/8z538/"]))) (.node (.leaf (sunMask% ["4z1651/2z1964/8z2192/"]))
    (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["2z64/4z2856/3z332/4z996/2z134/1z943/1z1234/"])) (.leaf (sunMask%
    ["4z1187/4z1057/200028z2246/4z1167/"]))) (.node (.leaf (sunMask% ["4z696/"])) (.leaf
    (sunMask% ["1z3346/"])))) (.node (.node (.leaf (sunMask% ["1z1299/"])) (.leaf (sunMask%
    ["8z2460/"]))) (.node (.leaf (sunMask%
    ["8z54/4z2157/200000001z343/8z122/2z1005/4z1173/4z996/"])) (.leaf (sunMask%
    ["20800004z394/2z759/8z818/4z518/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["44z389/2z5102/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z189/1z6683/4z248/"])) (.leaf
    0x0))) (.node (.node (.leaf (sunMask% ["4z1662/2z3634/8z194/"])) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["202z20/404z2401/1z332/4z156/1z902/4z1076/1z1029/"])) (.leaf 0x0))))) (.node
    (.node (.node (.node (.leaf (sunMask% ["2z6115/"])) (.leaf (sunMask%
    ["2z539/2z415/2z4990/1z95/"]))) (.node (.leaf (sunMask% ["1z4219/"])) (.leaf 0x0))) (.node
    (.node (.leaf (sunMask% ["2z1613/4z4782/"])) (.leaf certificateQuadLayers1Mask482)) (.node
    (.leaf certificateQuadLayers1Mask483) (.leaf (sunMask%
    ["2z335/4z1020/4z15/2z1769/1z423/4z2572/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["8z978/2z461/4z1052/8z2757/"])) (.leaf certificateQuadLayers1Mask484)) (.node (.leaf
    certificateQuadLayers1Mask485) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["4z1113/8z1242/2z19/18z2757/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["1z45/1z276/4z1272/2z1476/2z49/8z1484/4z1932/808z435/"])) (.leaf (sunMask%
    ["1z2996/"])))))))) (.node (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["2z5950/1z1268/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z760/1z1268/"])) (.leaf
    (sunMask% ["4z274/1z1510/4z819/4z1183/2z1739/2z646/"])))) (.node (.node (.leaf (sunMask%
    ["8z1575/8z3793/4z1407/"])) (.leaf (sunMask% ["2z173/1z372/2z1042/"]))) (.node (.leaf
    (sunMask% ["8z1519/1z2358/1z2029/"])) (.leaf (sunMask% ["1z288/4z3760/2z646/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["82z1692/1z792/1z2268/"])) (.leaf (sunMask% ["1z6353/"])))
    (.node (.leaf (sunMask% ["2z273/3z2116/8z3252/"])) (.leaf (sunMask% ["2z7005/"])))) (.node
    (.node (.leaf (sunMask% ["8z3932/1z1268/"])) (.leaf (sunMask%
    ["2z272/2z1286/2z1997/1z2059/2z373/2z1042/"]))) (.node (.leaf (sunMask% ["8z4887/1z1268/"]))
    (.leaf 0x0))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["2z170/4z822/2z1469/8z107/4z1585/1z3061/"])) (.leaf 0x0)) (.node (.leaf
    certificateQuadLayers1Mask486) (.leaf (sunMask% ["2z7005/"])))) (.node (.node (.leaf
    certificateQuadLayers1Mask487) (.leaf (sunMask% ["1z6353/"]))) (.node (.leaf (sunMask%
    ["4z875/4z50/8z512/2z273/2z3829/8z1539/"])) (.leaf 0x0)))) (.node (.node (.node (.leaf
    (sunMask% ["2z294/"])) (.leaf (sunMask% ["8z2105/4z1226/4z2138/"]))) (.node (.leaf (sunMask%
    ["8z4270/"])) (.leaf (sunMask% ["8z1280/2z1145/1z311/8z2107/10001800000001z33/1z855/"]))))
    (.node (.node (.leaf (sunMask% ["8001z1472/4z1207/1z870/2z2221/2z996/8z218/"])) (.leaf
    (sunMask% ["4z1838/8z3731/"]))) (.node (.leaf (sunMask%
    ["8z1278/8z179/2z1691/4z2845/40004z449/"])) (.leaf certificateQuadLayers1Mask488)))))) (.node
    (.node (.node (.node (.node (.leaf certificateQuadLayers1Mask489) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["1z1097/2z569/2z2165/8z2825/"])) (.leaf (sunMask% ["4z1212/2z1733/1z751/"]))))
    (.node (.node (.leaf (sunMask% ["1z1951/8z484/4z887/1z3400/2z294/"])) (.leaf (sunMask%
    ["4z4702/2z167/8z174/"]))) (.node (.leaf (sunMask%
    ["8z18/2z179/1z222/4z262/8z3078/8z899/24z325/8z490/8z179/4z1059/"])) (.leaf (sunMask%
    ["4z1810/8z78/2z445/2z541/1z721/8z1221/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["1z5741/"])) (.leaf 0x0)) (.node (.leaf certificateQuadLayers1Mask490) (.leaf (sunMask%
    ["8z1677/4z2849/8z927/2z293/"])))) (.node (.node (.leaf (sunMask% ["4z2426/1z1991/4z2316/"]))
    (.leaf certificateQuadLayers1Mask491)) (.node (.leaf (sunMask%
    ["4z1897/1z94/1z597/1z1451/4z542/1z1773/"])) (.leaf (sunMask% ["8z4108/4z2022/2z293/"]))))))
    (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["200008z89/1z2800/2z4272/"])) (.leaf (sunMask% ["21z188/49z36/8z118/8z4162/4z2469/"]))))
    (.node (.node (.leaf certificateQuadLayers1Mask492) (.leaf (sunMask%
    ["8z1782/2z2965/1z120/"]))) (.node (.leaf (sunMask% ["8z89/1z2568/4z2339/4z1898/4z265/"]))
    (.leaf (sunMask% ["1z964/8z1354/1z151/8z368/4z60/2z47/8z2426/"]))))) (.node (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["4z774/"]))) (.node (.leaf (sunMask% ["4z251/1z522/"])) (.leaf
    (sunMask% ["4z2868/8z45/2z381/10000000001z1092/2z2711/"])))) (.node (.node (.leaf
    certificateQuadLayers1Mask493) (.leaf (sunMask% ["2z206/2z2715/"]))) (.node (.leaf (sunMask%
    ["1z82/8z11/1z117/8z96/200001000000008z31/2z641/4z1446/2z349/4z276/"])) (.leaf (sunMask%
    ["8z1749/8z975/2z719/20000008z674/1z2033/"])))))))))) (.node (.node (.node (.node (.node
    (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z774/"]))) (.node (.leaf (sunMask%
    ["4z1389/4z774/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["1z664/1z22/1z146/2z19/2z491/4z1771/"])) (.leaf (sunMask%
    ["1000000008z462/1z698/1z18/1z470/1z3252/"]))) (.node (.leaf (sunMask% ["1z1769/1z522/"]))
    (.leaf (sunMask% ["1z1392/2z1663/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z425/4z4345/2z1519/2z22/1z366/"]))) (.node (.leaf (sunMask%
    ["1z684/208z11/1z175/2z2833/2z971/2z943/"])) (.leaf (sunMask%
    ["2z29/800008z151/1502z16/2z11/1z57/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z2301/4z225/4z46/110008z2367/4z693/"]))) (.node (.leaf (sunMask%
    ["2z1252/8z2571/2z2897/8z107/1z331/"])) (.leaf (sunMask%
    ["8z13/8z10/2z14/84001802z14/2z201/"])))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["4z4632/"]))) (.node (.leaf (sunMask% ["2z1915/"])) (.leaf (sunMask%
    ["2z5605/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z3339/"]))) (.node (.leaf
    (sunMask% ["2z2895/"])) (.leaf (sunMask% ["2z5605/"]))))) (.node (.node (.node (.leaf 0x0)
    (.leaf (sunMask% ["2z5651/"]))) (.node (.leaf (sunMask% ["2z2755/2z2895/"])) (.leaf 0x0)))
    (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z1018/4z4632/"]))) (.node (.leaf (sunMask%
    ["2z5651/"])) (.leaf 0x0)))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune1
