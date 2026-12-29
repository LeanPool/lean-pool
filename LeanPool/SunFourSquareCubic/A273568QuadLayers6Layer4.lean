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


/-- Four-prime pruning layer `L4` for the quad layers6layer4 case. -/
noncomputable def L4 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z592/"]))) (.node (.leaf (sunMask% ["4z1441/2z9315/"])) (.leaf 0x0))) (.node (.node (.leaf
    0x0) (.leaf (sunMask% ["2z2246/1z592/"]))) (.node (.leaf (sunMask% ["1z13876/"])) (.leaf
    (sunMask% ["1z13876/"]))))) (.node (.node (.node (.leaf (sunMask% ["4z18667/"])) (.leaf
    (sunMask% ["4z18667/"]))) (.node (.leaf (sunMask% ["2z1498/4z111/"])) (.leaf 0x0))) (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["8z1376/2z8583/"]))) (.node (.leaf (sunMask%
    ["2z1610/"])) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["4z5942/4z75/1z12648/"])) (.leaf (sunMask% ["4z6018/1z5710/8z6937/"]))) (.node (.leaf
    (sunMask% ["1z5781/1z1156/8z6937/"])) (.leaf (sunMask% ["1z1151/4z4629/1z8094/"])))) (.node
    (.node (.leaf (sunMask% ["8z1810/1z12648/"])) (.leaf (sunMask% ["2z155/1z6558/2z6089/"])))
    (.node (.leaf (sunMask% ["2z4709/1z4180/1z3913/"])) (.leaf (sunMask% ["4z12238/1z8094/"])))))
    (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z7309/4z4551/"]))) (.node (.leaf
    (sunMask% ["8z5898/"])) (.leaf (sunMask% ["400000002z4266/8z11861/"])))) (.node (.node (.leaf
    0x0) (.leaf (sunMask% ["1z5911/"]))) (.node (.leaf (sunMask% ["4z11016/4z5735/"])) (.leaf
    (sunMask% ["4z623/az16128/"]))))))) (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["1000000008z2846/1z15456/"])) (.leaf (sunMask% ["1z11460/4z3995/"]))) (.node (.leaf
    (sunMask% ["4z5892/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["14z10791/2z7519/"]))
    (.leaf (sunMask% ["2z5903/"]))) (.node (.leaf (sunMask% ["2z2314/1z5204/"])) (.leaf 0x0))))
    (.node (.node (.node (.leaf (sunMask% ["1z305/2z6527/2z991/"])) (.leaf (sunMask%
    ["8z6536/4z5324/"]))) (.node (.leaf (sunMask% ["2z3062/2z4456/"])) (.leaf (sunMask%
    ["8z121/2z10747/2z991/"])))) (.node (.node (.leaf (sunMask% ["4z191/1z13707/8z1748/"]))
    (.leaf (sunMask% ["1z10354/2z5101/"]))) (.node (.leaf (sunMask% ["4z12086/4z4665/"])) (.leaf
    (sunMask% ["4z17/2z14985/8z1748/"])))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["8z3758/4z14967/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["2z12442/1z759/2z1958/2z63/4z1239/8z1701/"])) (.leaf (sunMask% ["4z6584/"])))) (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["2z4909/4z11254/8z3537/"]))) (.node (.leaf 0x0) (.leaf
    (sunMask% ["4z1764/2z5381/1z5181/"]))))) (.node (.node (.node (.leaf (sunMask% ["8z16212/"]))
    (.leaf (sunMask% ["2z1615/1z9422/8z8663/"]))) (.node (.leaf (sunMask% ["2z18167/"])) (.leaf
    (sunMask% ["1z624/8z5132/4z12328/"])))) (.node (.node (.leaf (sunMask%
    ["8z12454/2z544/2z1520/1z1632/4z48/8000000000"])) (.leaf (sunMask% ["4z4312/"]))) (.node
    (.leaf (sunMask% ["4z1485/4z10738/"])) (.leaf 0x0))))))) (.node (.node (.node (.node (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["4z5652/"]))) (.node (.leaf (sunMask%
    ["1z9466/8z5519/"])) (.leaf (sunMask% ["1z8158/8z649/2z995/1z5181/"])))) (.node (.node (.leaf
    (sunMask% ["2z7298/2z3421/"])) (.leaf (sunMask% ["2z5980/1z664/8z536/8z3537/"]))) (.node
    (.leaf 0x0) (.leaf (sunMask% ["8z3142/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["1z781/2z3764/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["8z19149/"])) (.leaf (sunMask%
    ["400000002z2464/2z3764/"])))) (.node (.node (.leaf (sunMask% ["8z14194/8z847/2z3764/"]))
    (.leaf (sunMask% ["8z14194/8z279/8z2310/2z2021/"]))) (.node (.leaf (sunMask% ["4z1833/"]))
    (.leaf (sunMask% ["2z3764/"])))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z2310/2z2021/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["2z7906/"])))) (.node (.node
    (.leaf (sunMask% ["8z18807/"])) (.leaf (sunMask% ["8z18807/"]))) (.node (.leaf 0x0) (.leaf
    (sunMask% ["4z6237/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z6234/4z1090/"]))) (.node (.leaf (sunMask% ["4z7492/"])) (.leaf (sunMask%
    ["1z10176/2z6815/4z1090/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z8674/"])))
    (.node (.leaf 0x0) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["2z2136/8z6523/8z11314/"])) (.leaf (sunMask% ["1z6682/8z499/"]))) (.node (.leaf (sunMask%
    ["1z15580/8z4995/"])) (.leaf (sunMask% ["8z19757/"])))) (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["2z3113/"]))) (.node (.leaf (sunMask% ["2z3113/"])) (.leaf (sunMask%
    ["2z2523/4z17510/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["8z1086/2z5408/8z107/1z357/4z5622/1z44/"])) (.leaf (sunMask% ["10002z25/1z6025/"]))) (.node
    (.leaf (sunMask% ["1z7917/8z28/8z1057/4z108/4z5436/1z5980/1z44/"])) (.leaf (sunMask%
    ["1z869/1z89/10002z14/2z217/8z5447/4z3033/2z108/4z216/1z5437/4z216/1z217/4z152/"])))) (.node
    (.node (.leaf (sunMask% ["4z5667/"])) (.leaf (sunMask% ["1z622/8z9877/1z2346/2z3113/"])))
    (.node (.leaf (sunMask% ["1z5405/4z5559/8z1881/2z3113/"])) (.leaf (sunMask%
    ["2z12571/"])))))) (.node (.node (.node (.node (.leaf (sunMask% ["1z4550/"])) (.leaf 0x0))
    (.node (.leaf (sunMask% ["4z10555/"])) (.leaf (sunMask% ["2z10150/8z2420/"])))) (.node (.node
    (.leaf (sunMask% ["8z7228/8z6524/8z4924/"])) (.leaf (sunMask% ["8z9877/1z5460/"]))) (.node
    (.leaf (sunMask% ["8z13753/8z4841/4z82/"])) (.leaf (sunMask% ["2z10648/4z9385/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["8z2253/4z3652/8z1965/"])) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["2z295/8z7872/"])) (.leaf (sunMask% ["2z7332/8z10/1z824/"])))) (.node (.node
    (.leaf (sunMask% ["4z10852/8z2331/8z1965/"])) (.leaf (sunMask% ["2z732/4z15150/"]))) (.node
    (.leaf 0x0) (.leaf (sunMask% ["2z15058/1000008z818/"]))))))))) (.node (.node (.node (.node
    (.node (.node (.node (.leaf (sunMask% ["2z15456/"])) (.leaf (sunMask% ["2z15883/"]))) (.node
    (.leaf (sunMask% ["1z4160/2z3986/1z11351/"])) (.leaf (sunMask% ["4z3865/2z544/2z15338/"]))))
    (.node (.node (.leaf (sunMask% ["1z7513/"])) (.leaf (sunMask% ["8z9575/1z2847/8z7940/"])))
    (.node (.leaf (sunMask% ["2z8168/"])) (.leaf (sunMask% ["1z2789/2z227/8z7940/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["4z5618/"])) (.leaf (sunMask% ["2z7957/1z10788/"]))) (.node
    (.leaf (sunMask% ["1z8715/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["8z4297/"]))
    (.leaf (sunMask% ["1z13061/"]))) (.node (.leaf (sunMask% ["1z9137/1z10361/"])) (.leaf
    0x0))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["1z2171/8z2156/8z9881/1z554/8z5516/"])) (.leaf (sunMask% ["4z15708/4z3133/"]))) (.node
    (.leaf (sunMask% ["4z17/8z398/"])) (.leaf (sunMask% ["2z5191/1z5672/8z398/"])))) (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["4z4478/4z14363/"]))) (.node (.leaf 0x0) (.leaf
    (sunMask% ["4z2474/8z11888/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["2z12484/8z4999/4z2228/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z1452/8z11918/4z416/"]))
    (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["800000004z2228/"])) (.leaf (sunMask%
    ["8z11980/4z2384/8z2236/"]))) (.node (.leaf (sunMask%
    ["8z2193/1z7289/2z6210/4z1182/2z3438/"])) (.leaf (sunMask% ["8z6289/8z5598/"]))))))) (.node
    (.node (.node (.node (.node (.leaf (sunMask% ["1z6071/"])) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["1z13788/"])) (.leaf (sunMask% ["1z6071/"])))) (.node (.node (.leaf (sunMask%
    ["8z7228/"])) (.leaf (sunMask% ["4z4621/"]))) (.node (.leaf (sunMask% ["4z4621/"])) (.leaf
    0x0)))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z7381/8z243/8z12649/"]))) (.node
    (.leaf (sunMask% ["8z6029/4z6619/"])) (.leaf (sunMask% ["4z20/1z4195/4z6619/"])))) (.node
    (.node (.leaf (sunMask% ["2z13143/"])) (.leaf (sunMask% ["1z18193/"]))) (.node (.leaf
    (sunMask% ["1z1837/4z585/2z2625/2z2026/1z1075/8z2129/8z923/8z366/4z6619/"])) (.leaf (sunMask%
    ["4z6619/"])))))) (.node (.node (.node (.node (.leaf (sunMask% ["4z306/2z15344/"])) (.leaf
    (sunMask% ["4z20275/"]))) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["2z4562/8z9623/"])) (.leaf (sunMask% ["8z6248/2z1292/8z9230/4z3662/"]))) (.node (.leaf
    (sunMask% ["2z6129/2z5917/2z8268/"])) (.leaf (sunMask% ["8z5064/2z12653/1z1532/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["4z1235/"])) (.leaf (sunMask% ["8z12770/"]))) (.node (.leaf
    (sunMask% ["8z5890/"])) (.leaf (sunMask% ["4z10836/"])))) (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["1z18193/"]))) (.node (.leaf (sunMask% ["1z18193/"])) (.leaf (sunMask%
    ["1z1532/"])))))))) (.node (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["4z1994/2z827/1z3360/2z9087/1z1164/"])) (.leaf (sunMask% ["1z6576/"]))) (.node (.leaf
    (sunMask% ["8z482/2z446/2z13276/1z1164/"])) (.leaf (sunMask% ["4z17282/"])))) (.node (.node
    (.leaf (sunMask% ["4z5894/4z3596/8z50/1z7006/"])) (.leaf (sunMask% ["1z9539/1z6576/"])))
    (.node (.leaf (sunMask% ["2z3643/8z4177/2z59/1z7006/"])) (.leaf (sunMask%
    ["2z10290/4z4326/"]))))) (.node (.node (.node (.leaf (sunMask% ["1z11127/4z2485/"])) (.leaf
    0x0)) (.node (.leaf (sunMask% ["2z5057/4z2485/"])) (.leaf 0x0))) (.node (.node (.leaf
    (sunMask% ["2z3786/4z401/2z8229/8z2022/"])) (.leaf (sunMask% ["2z8916/"]))) (.node (.leaf
    (sunMask% ["1z4755/8z929/2z6897/2z5520/8z2022/"])) (.leaf (sunMask% ["4z4326/"])))))) (.node
    (.node (.node (.node (.leaf (sunMask% ["8z16955/"])) (.leaf (sunMask% ["2z8916/"]))) (.node
    (.leaf (sunMask% ["2z2165/2z6532/8z11293/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["8z1846/4z5277/1z9460/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["4z9025/"])) (.leaf
    (sunMask% ["4z17282/"]))))) (.node (.node (.node (.leaf (sunMask% ["8z601/2z4100/"])) (.leaf
    (sunMask% ["2z611/4z17075/"]))) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf
    (sunMask% ["8z3194/"])) (.leaf (sunMask% ["2z19078/"]))) (.node (.leaf (sunMask%
    ["8z3194/"])) (.leaf (sunMask% ["2z416/4z17/2z6524/2z675/"]))))))) (.node (.node (.node
    (.node (.node (.leaf (sunMask% ["2z35/4z14745/"])) (.leaf (sunMask% ["2z6454/2z13108/"])))
    (.node (.leaf (sunMask% ["4z220/8z14524/"])) (.leaf (sunMask%
    ["1z1086/8z2302/8z11176/1z700/2z2646/"])))) (.node (.node (.leaf (sunMask%
    ["4z5750/2z10680/2z4100/"])) (.leaf (sunMask% ["4z10082/2z6992/"]))) (.node (.leaf (sunMask%
    ["8z5927/"])) (.leaf (sunMask% ["4z20532/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["2z19563/"]))) (.node (.leaf (sunMask% ["2z976/8z1780/1z4246/"])) (.leaf (sunMask%
    ["8z103/"])))) (.node (.node (.leaf (sunMask% ["1z3439/1z1739/1z10971/8z548/1z2645/"]))
    (.leaf (sunMask% ["2z1237/8z542/1z869/1z2501/8z867/108002z6521/8z5139/"]))) (.node (.leaf
    (sunMask% ["1z3994/1z1381/8z527/1z10801/8z546/4z2647/"])) (.leaf (sunMask%
    ["1z1381/8z3324/4z8509/2z2689/"])))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["2z19307/"])) (.leaf (sunMask% ["2z305/1z16/8z1588/8z17395/"]))) (.node (.leaf (sunMask%
    ["8z9859/2z7535/"])) (.leaf (sunMask% ["4z3718/"])))) (.node (.node (.leaf (sunMask%
    ["1z10745/"])) (.leaf (sunMask% ["4z3128/8z10019/"]))) (.node (.leaf (sunMask%
    ["8z5276/8z1394/"])) (.leaf (sunMask% ["4z11170/8z5635/8z1394/"]))))) (.node (.node (.node
    (.leaf (sunMask% ["2z19307/"])) (.leaf (sunMask% ["1z726/2z12954/2z6352/"]))) (.node (.leaf
    (sunMask% ["2z468/1z3762/4z9918/2z6352/"])) (.leaf (sunMask% ["2z19861/"])))) (.node (.node
    (.leaf (sunMask% ["1z9816/2z1289/8z3477/"])) (.leaf (sunMask% ["8z3477/"]))) (.node (.leaf
    (sunMask% ["8z645/8z271/8z2777/8z427/"])) (.leaf (sunMask%
    ["4z3196/8z11526/8z3477/"])))))))))) (.node (.node (.node (.node (.node (.node (.node (.node
    (.leaf (sunMask% ["2z2264/1z991/2z4767/"])) (.leaf (sunMask% ["2z6352/"]))) (.node (.leaf
    (sunMask% ["4z8246/2z488/2z1182/2z3224/8z3127/"])) (.leaf 0x0))) (.node (.node (.leaf
    (sunMask% ["1z5759/"])) (.leaf (sunMask% ["4z13148/"]))) (.node (.leaf (sunMask%
    ["2z6317/1z14185/"])) (.leaf (sunMask% ["2001z27/1z729/1z6396/8z1759/8z5270/"]))))) (.node
    (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z2826/2z10117/"]))) (.node (.leaf (sunMask%
    ["4z106/108z5587/2z14681/200000"])) (.leaf (sunMask% ["8z1952/2z6209/"])))) (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["24z154/2z6695/2z10486/4z881/"]))) (.node (.leaf (sunMask%
    ["2z1957/8z18604/"])) (.leaf (sunMask% ["8z9893/1z5996/"])))))) (.node (.node (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["8z3599/"]))) (.node (.leaf (sunMask% ["4z19660/200000"]))
    (.leaf (sunMask% ["4z18050/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z10181/4z881/"]))) (.node (.leaf (sunMask% ["2z3821/"])) (.leaf (sunMask%
    ["8z16521/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z20165/"]))) (.node
    (.leaf (sunMask% ["8z498/4z3889/1z11954/2z3821/"])) (.leaf (sunMask%
    ["8z421/8z322/1z15776/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z9101/2z2795/4z4667/8z3599/"]))) (.node (.leaf (sunMask% ["8z20165/"])) (.leaf (sunMask%
    ["4z1950/8z7831/4z8267/"]))))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune6
