/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568QuadLayers3Masks
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers3 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite

/-- Four-prime pruning layer `L2` for the quad layers3layer2 case. -/
noncomputable def L2 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z14453/4z443/"]))) (.node (.leaf (sunMask% ["1z3580/"])) (.leaf (sunMask% ["1z6899/"]))))
    (.node (.node (.leaf (sunMask% ["1z40/8z11406/2z823/"])) (.leaf (sunMask% ["2z16276/"])))
    (.node (.leaf (sunMask% ["2z1250/4z3381/"])) (.leaf (sunMask% ["2z4632/"]))))) (.node (.node
    (.node (.leaf (sunMask% ["2z10511/"])) (.leaf (sunMask% ["4z919/2z10511/"]))) (.node (.leaf
    (sunMask% ["1z15945/"])) (.leaf (sunMask% ["2z39/1z952/8z2579/"])))) (.node (.node (.leaf
    (sunMask% ["1z12812/"])) (.leaf (sunMask% ["8z12280/"]))) (.node (.leaf (sunMask%
    ["4z15103/4z119/"])) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["2z10511/"])) (.leaf (sunMask% ["2z10511/"]))) (.node (.leaf (sunMask% ["2z4632/"])) (.leaf
    (sunMask% ["2z4632/"])))) (.node (.node (.leaf (sunMask% ["2z10200/"])) (.leaf (sunMask%
    ["8z326/"]))) (.node (.leaf (sunMask% ["8z326/"])) (.leaf (sunMask% ["2z4110/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["8z3927/8z6305/8z700/"])) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["2z14788/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["4z2815/4z7602/4z819/"])) (.leaf (sunMask% ["2z16303/"]))) (.node (.leaf 0x0) (.leaf
    0x0)))))) (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["8z15978/"])) (.leaf (sunMask% ["1z1462/8z4424/4z2576/"])))) (.node (.node (.leaf 0x0)
    (.leaf (sunMask% ["8z14027/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z278/8z8253/8z2697/"]))))) (.node (.node (.node (.leaf (sunMask% ["1z5530/"])) (.leaf
    (sunMask% ["2z7290/"]))) (.node (.leaf (sunMask% ["2z6208/"])) (.leaf (sunMask%
    ["4z9185/"])))) (.node (.node (.leaf (sunMask% ["8z3776/"])) (.leaf (sunMask% ["1z10237/"])))
    (.node (.leaf (sunMask% ["4z3916/"])) (.leaf (sunMask% ["8z12023/"])))))) (.node (.node
    (.node (.node (.leaf (sunMask% ["1z946/2z3065/8z8944/"])) (.leaf (sunMask%
    ["1z89/2z10242/4z61/"]))) (.node (.leaf (sunMask% ["8z8941/4z3331/"])) (.leaf (sunMask%
    ["2z10492/4z61/"])))) (.node (.node (.leaf (sunMask% ["4z3819/4z4835/"])) (.leaf (sunMask%
    ["8z1373/2z3113/1z11516/"]))) (.node (.leaf (sunMask% ["1z6859/4z6167/"])) (.leaf (sunMask%
    ["8z1225/4z10158/1z4344/"]))))) (.node (.node (.node (.leaf (sunMask% ["4z7027/8z5094/"]))
    (.leaf (sunMask% ["8z10759/1z17/4z4188/8z1037/"]))) (.node (.leaf (sunMask%
    ["8z2905/4z4435/"])) (.leaf (sunMask% ["4z7292/2z16/4z5489/1z1703/"])))) (.node (.node (.leaf
    (sunMask% ["2z5650/8z4521/"])) (.leaf (sunMask% ["2z2980/2z508/"]))) (.node (.leaf (sunMask%
    ["2z1879/1z32/8z4757/"])) (.leaf (sunMask% ["8z690/1z2584/2z508/"])))))))) (.node (.node
    (.node (.node (.node (.node (.leaf (sunMask% ["4z11094/"])) (.leaf (sunMask%
    ["1z3152/1z969/10000000004z95/8z3713/4z61/"]))) (.node (.leaf (sunMask%
    ["4z6362/1z1328/2z7223/"])) (.leaf (sunMask%
    ["8z529/4z1519/1z598/2z786/2z473/2z10319/1z1437/4z61/"])))) (.node (.node (.leaf (sunMask%
    ["2z6831/8z1103/4z5261/"])) (.leaf (sunMask%
    ["2z462/2z508/2z1530/1z2216/1z6873/2z1673/8z1825/2z508/"]))) (.node (.leaf (sunMask%
    ["2z9364/"])) (.leaf (sunMask% ["4z2496/40004z116/2z4884/1z5005/2z508/"]))))) (.node (.node
    (.node (.leaf (sunMask% ["2z12330/"])) (.leaf (sunMask% ["8z107/1z8724/"]))) (.node (.leaf
    (sunMask% ["2z776/"])) (.leaf (sunMask% ["4z8808/8z6139/"])))) (.node (.node (.leaf (sunMask%
    ["4z3256/"])) (.leaf (sunMask% ["1z2556/8z8496/4z3256/"]))) (.node (.leaf (sunMask%
    ["2z5357/2z868/1z934/8z1787/1z34/4z5189/4z103/201z954/"])) (.leaf (sunMask% ["8z8073/"]))))))
    (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z14310/"]))) (.node (.leaf
    (sunMask% ["2z10357/4z800/8z55/1z217/4z108/8z3152/1z108/2z543/4z232/"])) (.leaf (sunMask%
    ["1z13235/"])))) (.node (.node (.leaf (sunMask% ["4z3256/"])) (.leaf (sunMask% ["4z3256/"])))
    (.node (.leaf 0x0) (.leaf (sunMask% ["2z7634/8z428/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["4z1064/"])) (.leaf (sunMask% ["8z579/2z7223/"]))) (.node (.leaf (sunMask%
    ["8z3055/1z967/1z12/2z1621/4z2414/"])) (.leaf (sunMask%
    ["2z82/4z1881/4z1033/1z3525/2z1635/8z7650/1z422/"])))) (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["2z106/2z1153/2z3341/4z12010/"]))) (.node (.leaf 0x0) (.leaf 0x0)))))) (.node
    (.node (.node (.node (.node (.leaf (sunMask% ["2z167/2z919/8z10/4z11610/"])) (.leaf (sunMask%
    ["2z1501/2008z3363/1z9808/1z1808/"]))) (.node (.leaf (sunMask% ["4z6816/"])) (.leaf (sunMask%
    ["1z48/2z603/4z9134/4z2451/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z16163/"])))
    (.node (.leaf (sunMask% ["2z6813/8z9349/"])) (.leaf (sunMask% ["2z4312/8z6291/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["2z9396/"])) (.leaf (sunMask% ["2z4725/4z4670/"]))) (.node
    (.leaf (sunMask% ["2z9396/"])) (.leaf certificateQuadLayers3Mask518))) (.node (.node (.leaf
    (sunMask% ["2z6617/"])) (.leaf (sunMask% ["2z6587/1z9575/"]))) (.node (.leaf (sunMask%
    ["2z3478/4z6956/2z5727/"])) (.leaf (sunMask% ["4z1568/"])))))) (.node (.node (.node (.node
    (.leaf (sunMask% ["8z1366/"])) (.leaf (sunMask% ["1z715/"]))) (.node (.leaf 0x0) (.leaf
    (sunMask% ["4z1568/"])))) (.node (.node (.leaf (sunMask% ["8z1906/8z8776/"])) (.leaf
    (sunMask% ["1z2272/4z7302/"]))) (.node (.leaf (sunMask% ["1z4956/1z6552/"])) (.leaf (sunMask%
    ["4z250/"]))))) (.node (.node (.node (.leaf (sunMask% ["2z10596/"])) (.leaf (sunMask%
    ["4z325/201z62/4z216/1z9569/1z453/"]))) (.node (.leaf (sunMask% ["2z10596/"])) (.leaf
    (sunMask% ["1z7452/"])))) (.node (.node (.leaf (sunMask% ["1z6583/"])) (.leaf (sunMask%
    ["1z6583/"]))) (.node (.leaf (sunMask% ["2z297/4z27/1z40/4z216/1z5872/4z132/"])) (.leaf
    (sunMask% ["1z4314/"]))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
    (sunMask% ["2z258/8z216/2z8800/4z442/4z876/"])) (.leaf (sunMask% ["1z9493/"]))) (.node (.leaf
    (sunMask% ["2z10596/"])) (.leaf (sunMask% ["4z5690/804z1721/"])))) (.node (.node (.leaf
    (sunMask% ["1z153/4z108/8z4352/1z974/1z992/"])) (.leaf (sunMask% ["1z6583/"]))) (.node (.leaf
    (sunMask% ["8z12745/"])) (.leaf (sunMask% ["4z2995/401z1273/"]))))) (.node (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["1z9493/"]))) (.node (.leaf (sunMask% ["1z7003/"])) (.leaf
    0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z11235/"]))) (.node (.leaf (sunMask%
    ["8z12745/"])) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["2z475/2z3434/4z1137/2z7642/"])) (.leaf (sunMask% ["1z14734/"]))) (.node (.leaf (sunMask%
    ["1z2374/"])) (.leaf (sunMask% ["2z7642/"])))) (.node (.node (.leaf (sunMask% ["2z7642/"]))
    (.leaf (sunMask% ["2z5584/"]))) (.node (.leaf (sunMask% ["2z5584/"])) (.leaf (sunMask%
    ["2z7642/"]))))) (.node (.node (.node (.leaf (sunMask% ["4z1519/2z1467/"])) (.leaf (sunMask%
    ["4z2779/4z495/"]))) (.node (.leaf (sunMask% ["1z765/1z1608/"])) (.leaf (sunMask%
    ["8z10052/2z70/"])))) (.node (.node (.leaf (sunMask% ["2z1467/"])) (.leaf (sunMask%
    ["2z5584/"]))) (.node (.leaf (sunMask% ["2z3253/4z688/2z1096/8z4487/"])) (.leaf (sunMask%
    ["8z15856/"]))))))) (.node (.node (.node (.node (.node (.leaf (sunMask% ["2z424/8z14710/"]))
    (.leaf (sunMask% ["4z967/2z10/8z44/8z10265/"]))) (.node (.leaf (sunMask% ["4z7825/1z1608/"]))
    (.leaf (sunMask% ["8z15856/"])))) (.node (.node (.leaf (sunMask% ["1z8152/4z2987/"])) (.leaf
    (sunMask% ["1z14734/"]))) (.node (.leaf (sunMask% ["8z2725/2z13089/"])) (.leaf (sunMask%
    ["8z2665/2z51/1z32/1z3065/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["8z6221/4z5037/4z49/8z112/"])) (.leaf (sunMask% ["1z4737/4z443/"]))) (.node (.leaf (sunMask%
    ["1z5181/"])) (.leaf (sunMask% ["1z3153/2z10845/"])))) (.node (.node (.leaf
    certificateQuadLayers3Mask519) (.leaf (sunMask% ["1z5181/"]))) (.node (.leaf (sunMask%
    ["4z1901/4z108/8z4335/4z1956/1z5181/"])) (.leaf (sunMask% ["4z11583/"])))))) (.node (.node
    (.node (.node (.leaf (sunMask% ["4z12587/2z1342/"])) (.leaf (sunMask% ["8z2457/"]))) (.node
    (.leaf (sunMask% ["8z3748/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["8z10923/"]))
    (.leaf certificateQuadLayers3Mask520)) (.node (.leaf (sunMask%
    ["4z659/8z3697/2z3725/2z3499/"])) (.leaf (sunMask%
    ["8z170/4z1084/4z22/8z1385/4z659/8z4062/8z6860/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["2z543/4z2146/2z434/2z788/2z2158/1z7127/1z80/8z1261/4z1936/"])) (.leaf (sunMask%
    ["4z4796/4z2558/2z586/"]))) (.node (.leaf (sunMask% ["2z5231/1z3411/8z3977/"])) (.leaf
    (sunMask% ["1z11616/"])))) (.node (.node (.leaf (sunMask% ["8z46/2z7177/8z2006/"])) (.leaf
    (sunMask% ["2z15423/"]))) (.node (.leaf (sunMask% ["1z217/4z1086/1z1674/8z3544/1z9757/"]))
    (.leaf (sunMask% ["8z6860/"])))))))) (.node (.node (.node (.node (.node (.node (.leaf
    (sunMask% ["8z5993/1z5151/8z2913/"])) (.leaf (sunMask% ["1z7099/"]))) (.node (.leaf (sunMask%
    ["8z1751/8z2913/"])) (.leaf (sunMask% ["8z4169/400008z353/"])))) (.node (.node (.leaf
    (sunMask% ["4z583/8z2842/400008z2576/8z2012/4001z3934/"])) (.leaf (sunMask%
    ["2z10244/4z470/"]))) (.node (.leaf (sunMask%
    ["8z998/200000002z4856/2z537/8z60/1z1662/8z4665/"])) (.leaf (sunMask% ["4z3629/2z28/"])))))
    (.node (.node (.node (.leaf (sunMask% ["1z15699/"])) (.leaf (sunMask% ["1z15699/"]))) (.node
    (.leaf (sunMask% ["1z14589/"])) (.leaf (sunMask% ["1z14589/"])))) (.node (.node (.leaf
    (sunMask% ["4z9045/8z2913/"])) (.leaf (sunMask% ["2z11876/1z12/8z350/"]))) (.node (.leaf
    (sunMask% ["4z5421/4z8110/8z2913/"])) (.leaf (sunMask% ["4z9810/"])))))) (.node (.node (.node
    (.node (.leaf (sunMask% ["4z2568/1z12921/"])) (.leaf (sunMask% ["1z7099/"]))) (.node (.leaf
    (sunMask% ["1z6626/1z1670/2z6291/"])) (.leaf (sunMask% ["1z14589/"])))) (.node (.node (.leaf
    (sunMask% ["1z6943/8z3286/1z5468/"])) (.leaf (sunMask% ["1z15699/"]))) (.node (.leaf
    (sunMask% ["8z6553/4z7012/"])) (.leaf (sunMask% ["4z9810/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["1z729/"])) (.leaf (sunMask% ["2z7621/8z60/"]))) (.node (.leaf (sunMask%
    ["2z10483/"])) (.leaf (sunMask%
    ["8z180/2z22/8z4373/1z326/8z325/4z2935/2z325/1z1304/1z333/"])))) (.node (.node (.leaf
    (sunMask% ["4z2836/4z3417/1z4999/8z875/2z3452/"])) (.leaf (sunMask%
    ["1z287/2z1669/4z12746/"]))) (.node (.leaf (sunMask%
    ["4z776/4z2067/2z2631/8z135/4z514/4z1634/1z4983/"])) (.leaf (sunMask%
    ["4z250/4z2644/8z9850/"]))))))) (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["4z11627/"])) (.leaf (sunMask% ["4z1172/"]))) (.node (.leaf (sunMask% ["4z14258/"])) (.leaf
    (sunMask% ["4z4610/2z7935/4z1711/"])))) (.node (.node (.leaf (sunMask%
    ["1z3394/4z10897/1z729/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z5688/1z9333/"])) (.leaf
    (sunMask% ["2z5274/8z7038/"]))))) (.node (.node (.node (.leaf (sunMask% ["2z15629/"])) (.leaf
    (sunMask% ["4z1172/"]))) (.node (.leaf (sunMask% ["2z5352/8z5455/4z1730/2z3089/"])) (.leaf
    (sunMask% ["4z7227/1z7290/"])))) (.node (.node (.leaf (sunMask%
    ["2z6901/2z3478/4z4259/2z988/"])) (.leaf (sunMask%
    ["2z4450/4z2014/2z2405/28az13/1z11/50000002z10/8z5230/"]))) (.node (.leaf (sunMask%
    ["8z216/2z1370/4z3245/2z5763/4z4784/4z463/"])) (.leaf (sunMask%
    ["4z9009/4z1255/2z3992/"])))))) (.node (.node (.node (.node (.leaf (sunMask% ["4z8000/"]))
    (.leaf (sunMask% ["4z565/"]))) (.node (.leaf (sunMask% ["4z5819/"])) (.leaf (sunMask%
    ["1z1006/2z8223/8z1090/4z5819/"])))) (.node (.node (.leaf (sunMask%
    ["8z6173/8z7545/1z1670/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["2z5248/"])) (.leaf
    (sunMask% ["2z828/8z2185/8z7030/"]))))) (.node (.node (.node (.leaf (sunMask% ["1z3740/"]))
    (.leaf (sunMask% ["8z1784/"]))) (.node (.leaf (sunMask% ["8z638/8z1145/"])) (.leaf (sunMask%
    ["4z453/4z467/8z152/2z10/2z11277/1z275/8z3344/4z119/"])))) (.node (.node (.leaf
    certificateQuadLayers3Mask521) (.leaf (sunMask% ["2z6305/"]))) (.node (.leaf (sunMask%
    ["1z2364/2z485/4z5819/"])) (.leaf (sunMask%
    ["1z4115/1z605/2z2172/1z752/2z813/2z485/4z4050/1z1768/"])))))))))) (.node (.node (.node
    (.node (.node (.node (.node (.node (.leaf (sunMask% ["1z3740/"])) (.leaf (sunMask%
    ["8z4632/8z1784/"]))) (.node (.leaf (sunMask% ["2z2508/1z12208/8z1784/"])) (.leaf (sunMask%
    ["1z3740/"])))) (.node (.node (.leaf (sunMask% ["1z9527/1z2008/"])) (.leaf (sunMask%
    ["2z8997/"]))) (.node (.leaf (sunMask% ["1z420/2z5135/2z8991/8z1145/"])) (.leaf (sunMask%
    ["21z5568/8z1717/2z5312/"]))))) (.node (.node (.node (.leaf (sunMask% ["2z11755/"])) (.leaf
    (sunMask% ["8z14454/"]))) (.node (.leaf (sunMask% ["2z3264/4z1091/2z10157/"])) (.leaf
    (sunMask% ["2z6625/4z5129/"])))) (.node (.node (.leaf (sunMask% ["8z8715/"])) (.leaf
    (sunMask% ["4z9463/2z675/1z6342/"]))) (.node (.leaf (sunMask% ["2z15876/"])) (.leaf (sunMask%
    ["8z5318/4z3396/"])))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["8z262/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z362/"])))
    (.node (.leaf 0x0) (.leaf 0x0)))) (.node (.node (.node (.leaf (sunMask% ["8z8715/"])) (.leaf
    (sunMask% ["4z8885/2z3993/"]))) (.node (.leaf (sunMask% ["2z1865/1z290/4z12879/"])) (.leaf
    (sunMask% ["8z6895/2z1819/"])))) (.node (.node (.leaf (sunMask% ["2z11755/"])) (.leaf
    (sunMask% ["4z1378/2z536/4z12879/"]))) (.node (.leaf (sunMask% ["4z5500/1z7378/"])) (.leaf
    (sunMask% ["2z10574/1z1180/"]))))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune3
