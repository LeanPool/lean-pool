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
noncomputable def L2 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z315/2z1889/400000801z290/2z6711/8z238/8z175/2z1443/2z1468/"]))) (.node (.leaf (sunMask%
    ["1z797/8z6566/"])) (.leaf (sunMask% ["8z15/1z463/2z16/4z532/8z9302/"])))) (.node (.node
    (.leaf (sunMask% ["4z10329/1z1255/"])) (.leaf (sunMask% ["2z137/az3146/"]))) (.node (.leaf
    (sunMask% ["5z2818/2z5018/4z3747/"])) (.leaf (sunMask%
    ["8z1173/2z359/1z1485/2z4708/2z518/1z3538/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["1000000002z147/4z1736/2z7325/4z332/2z2248/"])) (.leaf (sunMask%
    ["1z1457/1z10/8z6580/4z3751/"]))) (.node (.leaf (sunMask% ["28z136/2z2885/"])) (.leaf
    (sunMask% ["8z9839/1z492/"])))) (.node (.node (.leaf (sunMask%
    ["2z1172/40004z893/1z22/2z10664/"])) (.leaf (sunMask% ["2z585/1z5013/"]))) (.node (.leaf
    (sunMask% ["4z14/20001z259/2z2364/2z584/2z3831/8z1341/2z406/8z1297/2z1477/"])) (.leaf
    0x0))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["1z377/2z758/2z2458/1z140/2z1191/4z2206/8z3534/1z1130/"])) (.leaf (sunMask%
    ["1z3736/2z2863/4z164/4z536/2z2120/4z1246/1z1130/"]))) (.node (.leaf (sunMask%
    ["2z809/4z580/8z2232/2z1214/4z874/1z1921/1z1130/"])) (.leaf (sunMask%
    ["2z620/2z1085/2z1057/2z558/4z951/1z1054/2z4011/1z1130/"])))) (.node (.node (.leaf (sunMask%
    ["2z343/1z53/1z666/2z17/1z3468/2z1406/8z3106/6z25/1z1275/2z2248/"])) (.leaf
    certificateQuadLayers5Mask565)) (.node (.leaf certificateQuadLayers5Mask566) (.leaf (sunMask%
    ["20000001z1425/2z483/4z33/4z2762/2z443/2z1084/2z1440/cz62/4z2553/"]))))) (.node (.node
    (.node (.leaf (sunMask% ["1z224/2z12390/"])) (.leaf certificateQuadLayers5Mask567)) (.node
    (.leaf (sunMask% ["2z664/1z2919/1z1443/8z357/1z146/8z3524/8z66/8024z39/9z1748/"])) (.leaf
    (sunMask% ["1z294/8z1483/1z483/8z441/8z1784/1z1073/1z6467/"])))) (.node (.node (.leaf
    (sunMask% ["2z152/4z6890/"])) (.leaf (sunMask%
    ["2z630/1z1566/2z204/4z138/1z562/4z5935/1z1022/202z12/202z31/8z770/"]))) (.node (.leaf
    certificateQuadLayers5Mask568) (.leaf (sunMask%
    ["2z302/8z828/4z438/1z2126/1z1409/1z1628/2z5086/"]))))))) (.node (.node (.node (.node (.node
    (.leaf (sunMask% ["4z1260/2z552/4z1047/8z651/2z842/8z1810/1z5476/"])) (.leaf
    certificateQuadLayers5Mask569)) (.node (.leaf (sunMask%
    ["4z123/8z221/2z328/4z2008/8z5034/4z3377/88z11/22z24/2z1069/1z113/"])) (.leaf (sunMask%
    ["1z235/2z5939/"])))) (.node (.node (.leaf (sunMask%
    ["2z906/1z85/4z896/8z2168/1z2805/1z986/1z4785/"])) (.leaf (sunMask%
    ["4z2114/2z2762/4z129/1z336/2z1304/4z4753/20480000000012z127/2z99/"]))) (.node (.leaf
    certificateQuadLayers5Mask570) (.leaf (sunMask% ["2z202/1z8889/"]))))) (.node (.node (.node
    (.leaf certificateQuadLayers5Mask571) (.leaf certificateQuadLayers5Mask572)) (.node (.leaf
    certificateQuadLayers5Mask573) (.leaf certificateQuadLayers5Mask574))) (.node (.node (.leaf
    certificateQuadLayers5Mask575) (.leaf (sunMask%
    ["2z707/4z344/4z455/3z53/1z1282/4z109/8z1243/4z601/1z3788/4z2292/"]))) (.node (.leaf
    (sunMask% ["6z33/4z1452/4z482/4z1055/8z2721/1z1358/1z242/4z138/4z1231/1z3940/"])) (.leaf
    certificateQuadLayers5Mask576))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers5Mask577) (.leaf (sunMask% ["2z2025/"]))) (.node (.leaf (sunMask%
    ["2z1620/2z5418/4z1098/8z902/4z3187/4z121/"])) (.leaf (sunMask%
    ["4z7895/4004z35/4z1465/"])))) (.node (.node (.leaf (sunMask% ["1z1688/"])) (.leaf (sunMask%
    ["8z554/1z8680/8z426/4z1139/8z19/8z840/1z68/1z578/8z180/"]))) (.node (.leaf (sunMask%
    ["8z778/"])) (.leaf (sunMask% ["4z304/1z3510/8z1802/4z485/4z64/1z897/4z25/4z110/1z659/"])))))
    (.node (.node (.node (.leaf certificateQuadLayers5Mask578) (.leaf
    certificateQuadLayers5Mask579)) (.node (.leaf (sunMask%
    ["2z6418/4z579/az162/41z96/22z137/2z1496/2z272/404z10/8z184/2z3182/"])) (.leaf
    certificateQuadLayers5Mask580))) (.node (.node (.leaf (sunMask%
    ["8z852/1z2276/4z3153/4z334/4z869/1z1346/"])) (.leaf (sunMask% ["2z5588/21z24/1z1114/"])))
    (.node (.leaf certificateQuadLayers5Mask581) (.leaf (sunMask% ["1z3654/"])))))))) (.node
    (.node (.node (.node (.node (.node (.leaf (sunMask% ["8z6046/8z2811/"])) (.leaf
    certificateQuadLayers5Mask582)) (.node (.leaf certificateQuadLayers5Mask583) (.leaf (sunMask%
    ["1z357/1z8680/4z2299/"])))) (.node (.node (.leaf certificateQuadLayers5Mask584) (.leaf
    (sunMask% ["2z611/1z2095/1z3323/"]))) (.node (.leaf (sunMask% ["2z1353/4z3935/"])) (.leaf
    certificateQuadLayers5Mask585)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask586)
    (.leaf (sunMask% ["8z2483/8z1102/1z2253/8z1146/"]))) (.node (.leaf (sunMask%
    ["2z1898/842z11/108z190/8z1955/2z618/48z2155/4z236/1z3412/1z294/"])) (.leaf (sunMask%
    ["2z1673/402z17/8z2158/4z1576/4z2271/4z95/"])))) (.node (.node (.leaf (sunMask%
    ["8z4059/2z510/4z209/1z4728/4z483/8z910/8z734/2z237/"])) (.leaf (sunMask%
    ["8z4570/4z4361/4z1661/4z1282/"]))) (.node (.leaf certificateQuadLayers5Mask587) (.leaf
    (sunMask% ["2z4028/4z1350/cz3587/5z2367/"])))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["8z5793/2z6269/2z237/"])) (.leaf certificateQuadLayers5Mask588)) (.node (.leaf (sunMask%
    ["2z509/8z841/1z620/4z478/8z16/4z2358/2z6507/"])) (.leaf (sunMask% ["2z7494/4z3840/"]))))
    (.node (.node (.leaf (sunMask%
    ["4z191/8z3387/8z2405/4z1662/1z475/4z568/4z43/8z2057/2z1273/"])) (.leaf (sunMask%
    ["8z1783/4z2649/2z3498/4z620/4z1655/4z1667/"]))) (.node (.leaf certificateQuadLayers5Mask589)
    (.leaf certificateQuadLayers5Mask590)))) (.node (.node (.node (.leaf (sunMask%
    ["8z5128/2z6507/"])) (.leaf certificateQuadLayers5Mask591)) (.node (.leaf
    certificateQuadLayers5Mask592) (.leaf (sunMask% ["2z205/1z4088/4z1626/"])))) (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["1z6128/2z2777/4z3942/"]))) (.node (.leaf
    certificateQuadLayers5Mask593) (.leaf (sunMask% ["2z10823/"]))))))) (.node (.node (.node
    (.node (.node (.leaf certificateQuadLayers5Mask594) (.leaf certificateQuadLayers5Mask595))
    (.node (.leaf certificateQuadLayers5Mask596) (.leaf certificateQuadLayers5Mask597))) (.node
    (.node (.leaf (sunMask% ["1z594/4z4163/"])) (.leaf (sunMask%
    ["8z1448/8z620/4z3673/2z935/8z1976/"]))) (.node (.leaf (sunMask% ["44z6191/4z2186/8z1976/"]))
    (.leaf (sunMask% ["4z11568/2z308/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["2z1076/8z876/4z137/4z3274/1z194/8z25/1z419/1z1912/8z1619/"])) (.leaf (sunMask%
    ["4z4954/1z2242/"]))) (.node (.leaf (sunMask%
    ["4z3228/1z224/4z31/2z84/4z1120/2z795/4z1102/2z2923/8z3466/"])) (.leaf
    certificateQuadLayers5Mask598))) (.node (.node (.leaf certificateQuadLayers5Mask599) (.leaf
    (sunMask% ["2z7780/8z1453/8z522/"]))) (.node (.leaf (sunMask%
    ["2z2401/2z3462/4z2186/8z1976/"])) (.leaf (sunMask% ["1z10976/"])))))) (.node (.node (.node
    (.node (.leaf (sunMask% ["2z6015/2z5449/"])) (.leaf (sunMask% ["4z691/8z1985/8z5221/"])))
    (.node (.leaf (sunMask% ["8z1355/1z3051/5z2497/8z1359/"])) (.leaf (sunMask%
    ["201z1073/8z26/8z869/8z1547/1z1832/8z2661/"])))) (.node (.node (.leaf
    certificateQuadLayers5Mask600) (.leaf certificateQuadLayers5Mask601)) (.node (.leaf
    certificateQuadLayers5Mask602) (.leaf certificateQuadLayers5Mask603)))) (.node (.node (.node
    (.leaf (sunMask% ["8z3215/4000000008z879/2z714/8z546/"])) (.leaf (sunMask%
    ["1z43/2z53/200021z12/8z10494/8z546/"]))) (.node (.leaf certificateQuadLayers5Mask604) (.leaf
    (sunMask% ["4z2015/2z1431/1000008z268/420000000008z288/2z620/8z546/"])))) (.node (.node
    (.leaf (sunMask% ["1z7780/az1130/2z714/8z546/"])) (.leaf certificateQuadLayers5Mask605))
    (.node (.leaf (sunMask% ["20008z208/4z11/400008z25/2z7062/8z546/"])) (.leaf (sunMask%
    ["2z7286/4z1962/880000001z31/9z150/1z127/8z546/"]))))))))) (.node (.node (.node (.node (.node
    (.node (.node (.leaf (sunMask% ["10200004z2032/1z1480/2z1140/1z5465/1z2377/"])) (.leaf
    (sunMask% ["2z4001/8z17/4z2619/4z1172/1z2302/"]))) (.node (.leaf
    certificateQuadLayers5Mask606) (.leaf certificateQuadLayers5Mask607))) (.node (.node (.leaf
    (sunMask% ["2z275/2z4151/6z43/4z852/2z3870/1z2198/"])) (.leaf certificateQuadLayers5Mask608))
    (.node (.leaf (sunMask% ["4z22/1z3723/4z2203/1z548/1z2437/"])) (.leaf
    certificateQuadLayers5Mask609)))) (.node (.node (.node (.leaf (sunMask%
    ["1z3698/1z2412/4z3717/"])) (.leaf (sunMask% ["1z23/2z5140/"]))) (.node (.leaf (sunMask%
    ["2z6227/2z2725/"])) (.leaf (sunMask% ["1z2399/2z223/1z216/8z5768/"])))) (.node (.node (.leaf
    (sunMask% ["8z4123/1z1766/4z3053/"])) (.leaf (sunMask% ["1z2513/4z3562/"]))) (.node (.leaf
    (sunMask% ["cz9979/"])) (.leaf (sunMask% ["2z198/8z67/1z3261/2z5514/"])))))) (.node (.node
    (.node (.node (.leaf certificateQuadLayers5Mask610) (.leaf (sunMask%
    ["cz689/8z7448/2z4494/"]))) (.node (.leaf certificateQuadLayers5Mask611) (.leaf
    certificateQuadLayers5Mask612))) (.node (.node (.leaf 0x0) (.leaf
    certificateQuadLayers5Mask613)) (.node (.leaf 0x0) (.leaf certificateQuadLayers5Mask614))))
    (.node (.node (.node (.leaf certificateQuadLayers5Mask615) (.leaf (sunMask% ["4z10048/"])))
    (.node (.leaf certificateQuadLayers5Mask616) (.leaf (sunMask% ["8z7076/"])))) (.node (.node
    (.leaf certificateQuadLayers5Mask617) (.leaf certificateQuadLayers5Mask618)) (.node (.leaf
    certificateQuadLayers5Mask619) (.leaf (sunMask% ["8000008z1787/8z4519/1z3069/"]))))))) (.node
    (.node (.node (.node (.node (.leaf certificateQuadLayers5Mask620) (.leaf (sunMask%
    ["101000008z1369/1z40/408z16/2z4072/4z327/4z4938/8z2326/"]))) (.node (.leaf (sunMask%
    ["4z1912/8z5231/"])) (.leaf (sunMask% ["1z3594/4z248/2z226/2z137/2z3811/"])))) (.node (.node
    (.leaf (sunMask% ["8z1460/4z9040/"])) (.leaf (sunMask%
    ["8z7983/8z1533/8z137/8z81/4z2707/"]))) (.node (.leaf certificateQuadLayers5Mask621) (.leaf
    (sunMask% ["4z203/4z3912/902z1875/1042z22/8z2916/8z3329/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["8z3518/100000000022004800000002z1418/1z865/4z5557/800008z438/"])) (.leaf
    (sunMask% ["8z1288/1z1168/1z326/4z5371/"]))) (.node (.leaf certificateQuadLayers5Mask622)
    (.leaf (sunMask% ["4z26/4z644/5z50/1z4795/1z2712/1z4154/"])))) (.node (.node (.leaf (sunMask%
    ["8z762/8z539/8z420/2z798/4z364/2z826/8z3350/1z3752/"])) (.leaf (sunMask%
    ["2z1999/8z3243/2z4716/4z1568/"]))) (.node (.leaf certificateQuadLayers5Mask623) (.leaf
    (sunMask% ["1z3410/1z4898/18z474/8z3678/"])))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["1z4729/"])) (.leaf (sunMask%
    ["4z480/1z620/102z68/4z2759/4z6101/4z31/2z383/4z110/2z746/2z294/"]))) (.node (.leaf (sunMask%
    ["4z4785/4z552/2z1015/"])) (.leaf (sunMask% ["4z307/"])))) (.node (.node (.leaf (sunMask%
    ["2z9172/"])) (.leaf certificateQuadLayers5Mask624)) (.node (.leaf
    certificateQuadLayers5Mask625) (.leaf (sunMask% ["8z390/2004z633/2z8539/"]))))) (.node (.node
    (.node (.leaf (sunMask% ["4z3405/1z476/8z1085/4z2176/2z2315/2z811/"])) (.leaf
    certificateQuadLayers5Mask626)) (.node (.leaf certificateQuadLayers5Mask627) (.leaf (sunMask%
    ["4z3556/400000002z1671/108z367/1z6497/"])))) (.node (.node (.leaf (sunMask%
    ["8z2757/4z3533/200800012z635/88002z163/"])) (.leaf (sunMask%
    ["2z206/1z191/2z69/2z496/2z6272/1z1802/1z2487/"]))) (.node (.leaf
    certificateQuadLayers5Mask628) (.leaf (sunMask% ["1000002z680/4z70/1z8630/8z3678/"]))))))))
    (.node (.node (.node (.node (.node (.node (.leaf (sunMask% ["1z1677/4z499/4z548/4z9133/"]))
    (.leaf 0x0)) (.node (.leaf (sunMask% ["8z264/4z951/1z32/1z7440/2z707/"])) (.leaf
    certificateQuadLayers5Mask629))) (.node (.node (.leaf certificateQuadLayers5Mask630) (.leaf
    certificateQuadLayers5Mask631)) (.node (.leaf certificateQuadLayers5Mask632) (.leaf
    certificateQuadLayers5Mask633)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask634)
    (.leaf (sunMask% ["4z8511/"]))) (.node (.leaf certificateQuadLayers5Mask635) (.leaf (sunMask%
    ["4z4959/"])))) (.node (.node (.leaf (sunMask% ["2z22/1z3946/4z2383/1z5466/4z1282/"])) (.leaf
    certificateQuadLayers5Mask636)) (.node (.leaf (sunMask% ["4z1465/8z718/2z519/1z6428/"]))
    (.leaf 0x0))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["2z588/1z5795/8z1469/8z871/1z13/2z709/"])) (.leaf 0x0)) (.node (.leaf
    certificateQuadLayers5Mask637) (.leaf 0x0))) (.node (.node (.leaf
    certificateQuadLayers5Mask638) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["4z1433/2z767/2z3233/1z15/2z706/1z544/"])) (.leaf 0x0)))) (.node (.node (.node (.leaf
    (sunMask% ["4z5968/2z1648/4z1191/2z2309/"])) (.leaf certificateQuadLayers5Mask639)) (.node
    (.leaf (sunMask% ["8z108/4z5495/1z5528/"])) (.leaf (sunMask%
    ["1z350/4z458/1400000008000000001z547/4z245/4z7522/4z3256/1z244/"])))) (.node (.node (.leaf
    certificateQuadLayers5Mask640) (.leaf certificateQuadLayers5Mask641)) (.node (.leaf
    certificateQuadLayers5Mask642) (.leaf certificateQuadLayers5Mask643)))))) (.node (.node
    (.node (.node (.node (.leaf certificateQuadLayers5Mask644) (.leaf (sunMask%
    ["1z2355/8z11/1z1821/8z2179/1z2308/4z14/1z3681/"]))) (.node (.leaf
    certificateQuadLayers5Mask645) (.leaf certificateQuadLayers5Mask646))) (.node (.node (.leaf
    (sunMask% ["2z1909/2z673/1z565/8z1249/4z201/2z150/4z1228/2z1793/2z3493/"])) (.leaf (sunMask%
    ["4z21/1z529/4z67/4z8511/"]))) (.node (.leaf certificateQuadLayers5Mask647) (.leaf (sunMask%
    ["1z391/1z244/4z275/4z2730/2z711/1z1039/4z624/1z24/2z2485/2z980/"]))))) (.node (.node (.node
    (.leaf (sunMask% ["4z12970/"])) (.leaf (sunMask% ["1z9735/"]))) (.node (.leaf
    certificateQuadLayers5Mask648) (.leaf (sunMask%
    ["8z28/4z1659/2z35/4z28/2z1495/1z3272/8z543/4z1567/8z542/1z3584/"])))) (.node (.node (.leaf
    certificateQuadLayers5Mask649) (.leaf certificateQuadLayers5Mask650)) (.node (.leaf
    certificateQuadLayers5Mask651) (.leaf certificateQuadLayers5Mask652))))) (.node (.node (.node
    (.node (.leaf (sunMask% ["8z40/1z237/2z12256/"])) (.leaf certificateQuadLayers5Mask653))
    (.node (.leaf certificateQuadLayers5Mask654) (.leaf (sunMask%
    ["9z38/4z137/4z6592/1z113/2z436/1z3518/1z928/4z286/"])))) (.node (.node (.leaf
    certificateQuadLayers5Mask655) (.leaf (sunMask% ["4z3511/1z5871/2z337/18z2706/"]))) (.node
    (.leaf (sunMask% ["8z683/8z392/8z726/2z3812/4004z511/1z2110/2z2478/"])) (.leaf (sunMask%
    ["1z23/1z4760/2z274/1z317/8z441/1z1665/2z679/2z154/8z1513/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["2z33/4z1351/8z3247/1z2688/8z3716/2z1216/"])) (.leaf (sunMask%
    ["2z186/2z107/2z860/2z828/1z2835/1z3607/4z4014/"]))) (.node (.leaf (sunMask%
    ["1z269/4z5115/808z11/1z3607/4z4014/"])) (.leaf certificateQuadLayers5Mask656))) (.node
    (.node (.leaf certificateQuadLayers5Mask657) (.leaf (sunMask% ["8z9702/4z1949/"]))) (.node
    (.leaf certificateQuadLayers5Mask658) (.leaf (sunMask% ["1z581/8z1723/1z1969/"]))))))))))
    (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["2z2000/1z665/2z1114/1z3012/8z3010/"])) (.leaf (sunMask% ["8z2027/4z247/28z1491/1z2273/"])))
    (.node (.leaf (sunMask% ["8z3721/4z325/1z1414/1z2273/"])) (.leaf 0x0))) (.node (.node (.leaf
    (sunMask% ["1z689/2z1459/8z10/8z2047/2z207/1z141/3z1859/4z5654/8z433/8z512/"])) (.leaf
    (sunMask% ["1z1758/8z194/18z1287/14z1385/4z302/8z620/8z251/1z59/4z2213/"]))) (.node (.leaf
    certificateQuadLayers5Mask659) (.leaf certificateQuadLayers5Mask660)))) (.node (.node (.node
    (.leaf (sunMask% ["2z6606/"])) (.leaf certificateQuadLayers5Mask661)) (.node (.leaf (sunMask%
    ["2z383/4z851/4z620/4z835/2z336/4z526/8z6026/8z3425/"])) (.leaf (sunMask%
    ["cz40/2z924/8z3893/2z1724/1z2530/1z2588/"])))) (.node (.node (.leaf (sunMask% ["4z11876/"]))
    (.leaf (sunMask% ["8z1030/2z275/2z714/8z76/2z1898/2z445/1z2114/4z2579/"]))) (.node (.leaf
    certificateQuadLayers5Mask662) (.leaf (sunMask%
    ["8z2402/8z1772/10001z23/2z872/1z3863/4z3439/"])))))) (.node (.node (.node (.node (.leaf
    (sunMask% ["4z283/8z777/"])) (.leaf (sunMask% ["2z8038/1z2333/2z750/"]))) (.node (.leaf
    certificateQuadLayers5Mask663) (.leaf (sunMask% ["2z5301/8z664/1z1886/4z3301/"])))) (.node
    (.node (.leaf (sunMask% ["2z1357/8z389/"])) (.leaf certificateQuadLayers5Mask664)) (.node
    (.leaf (sunMask% ["2z4141/8z2110/8z1610/"])) (.leaf (sunMask%
    ["8z1574/4z731/4z5288/1z2519/"]))))) (.node (.node (.node (.leaf (sunMask% ["1z11818/"]))
    (.leaf (sunMask% ["1z3596/2z9208/"]))) (.node (.leaf (sunMask%
    ["1z2671/1z924/2z1002/4z8205/"])) (.leaf (sunMask% ["1z5132/4z640/1z2628/8z1852/"])))) (.node
    (.node (.leaf (sunMask% ["4z6442/"])) (.leaf (sunMask% ["1z1100/2z2495/2z4001/1z5206/"])))
    (.node (.leaf (sunMask% ["1z3596/2z9208/"])) (.leaf (sunMask%
    ["1z263/2z5467/8z2670/8z1852/"]))))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune5
