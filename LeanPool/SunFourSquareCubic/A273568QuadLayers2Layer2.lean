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

/-- Four-prime pruning layer `L2` for the quad layers2layer2 case. -/
noncomputable def L2 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z281/4z200/2z7934/2z1504/"]))) (.node (.leaf (sunMask% ["1z673/"])) (.leaf 0x0))) (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["1z6013/"]))) (.node (.leaf (sunMask% ["2z2901/"]))
    (.leaf (sunMask% ["4z3632/2z459/4z2441/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["1z912/1z4098/4z2527/"])) (.leaf (sunMask% ["1z6626/"]))) (.node (.leaf (sunMask%
    ["1z6981/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z1506/"]))) (.node
    (.leaf (sunMask% ["2z68/2z201/4z8767/2z661/"])) (.leaf 0x0))))) (.node (.node (.node (.node
    (.leaf (sunMask% ["1z6626/"])) (.leaf (sunMask% ["1z6626/"]))) (.node (.leaf (sunMask%
    ["2z2901/"])) (.leaf (sunMask% ["2z2901/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z4277/1z4277/8z1735/"]))) (.node (.leaf (sunMask% ["1z3104/1z5244/2z1736/"])) (.leaf
    0x0)))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z5896/"]))) (.node (.leaf
    (sunMask% ["8z742/4z1330/8z43/8z4509/8z2688/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0)
    (.leaf (sunMask% ["4z622/4z1660/1z43/8z3242/8z4772/"]))) (.node (.leaf (sunMask%
    ["4z7767/"])) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["1z2261/"]))) (.node (.leaf (sunMask% ["8z221/1z4756/4z29/2z1310/2z3805/"]))
    (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z45/1z2408/2z2621/2z11/2z3747/"]))) (.node (.leaf (sunMask% ["2z3444/"])) (.leaf 0x0))))
    (.node (.node (.node (.leaf (sunMask% ["8z9322/4z60/800000004z13/"])) (.leaf (sunMask%
    ["8z2158/2z7704/"]))) (.node (.leaf (sunMask% ["2z7434/8z2326/"])) (.leaf (sunMask%
    ["2z9245/2z11/4z68/4z289/"])))) (.node (.node (.leaf (sunMask% ["8z8067/1z275/100008z21/"]))
    (.leaf (sunMask% ["8z5173/1z3540/"]))) (.node (.leaf (sunMask% ["2z2897/1z5750/"])) (.leaf
    (sunMask% ["2z8071/12z274/1z95/"])))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["4z3364/4z4049/"])) (.leaf (sunMask% ["8z4213/"]))) (.node (.leaf (sunMask% ["2z6652/"]))
    (.leaf (sunMask% ["8z385/8z5962/4z366/"])))) (.node (.node (.leaf (sunMask%
    ["8z2777/4z1541/"])) (.leaf (sunMask% ["8z10146/"]))) (.node (.leaf (sunMask%
    ["4z4940/1z800/"])) (.leaf (sunMask% ["4z9244/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["4z1710/2z5338/1z206/1z378/4z792/"])) (.leaf (sunMask% ["8z557/2z4638/2z4949/"]))) (.node
    (.leaf (sunMask% ["2z7313/1z741/1z208/8z827/8z495/"])) (.leaf (sunMask%
    ["4z815/4z4815/1z3612/"])))) (.node (.node (.leaf (sunMask% ["1z2437/"])) (.leaf (sunMask%
    ["8z96/2z2056/4z90/"]))) (.node (.leaf (sunMask% ["2z2731/4z2685/"])) (.leaf (sunMask%
    ["4z5726/"])))))))) (.node (.node (.node (.node (.node (.node (.leaf (sunMask% ["4z2617/"]))
    (.leaf (sunMask% ["2z1815/8z1227/4z1594/2z4949/"]))) (.node (.leaf (sunMask%
    ["2z3116/2z850/az98/1z135/2z3743/2z175/1z1465/"])) (.leaf (sunMask% ["2z5595/"])))) (.node
    (.node (.leaf (sunMask% ["4z4373/1z78/2z121/1z10/8z1713/8z1205/8z35/8z886/"])) (.leaf
    (sunMask% ["1z3858/"]))) (.node (.leaf (sunMask% ["1z7363/"])) (.leaf (sunMask%
    ["4z4815/1z762/1z876/1z1972/"]))))) (.node (.node (.node (.leaf (sunMask% ["4z351/2z4425/"]))
    (.leaf 0x0)) (.node (.leaf (sunMask% ["4z1253/4z91/8z4552/28z2171/2z501/"])) (.leaf 0x0)))
    (.node (.node (.leaf (sunMask% ["8z2010/"])) (.leaf (sunMask%
    ["8z301/4z1789/8z5278/8z2010/"]))) (.node (.leaf (sunMask% ["8z1951/2z360/1z4394/8z2673/"]))
    (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z9079/"])))
    (.node (.leaf (sunMask% ["8z1310/8z15/1z121/8z1990/8z544/"])) (.leaf (sunMask%
    ["1z4165/1z2790/"])))) (.node (.node (.leaf (sunMask% ["8z335/1z1674/"])) (.leaf (sunMask%
    ["8z2010/"]))) (.node (.leaf (sunMask% ["1z4394/8z2673/"])) (.leaf (sunMask% ["8z221/"])))))
    (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z1503/8z344/8z2294/2z337/1z728/4z4170/"]))) (.node (.leaf (sunMask%
    ["8z3936/4z2531/1z238/8z13/8z2659/"])) (.leaf (sunMask% ["2z4144/"])))) (.node (.node (.leaf
    0x0) (.leaf (sunMask% ["2z7607/"]))) (.node (.leaf (sunMask% ["4z2770/8z2673/"])) (.leaf
    0x0)))))) (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["1z607/8z143/8z11/2z1164/4z547/8z1911/5z3560/"])) (.leaf (sunMask%
    ["2z555/108z1320/4z2478/1000002z879/2z1450/8z84/4z1119/"]))) (.node (.leaf (sunMask%
    ["1z508/4z3820/"])) (.leaf (sunMask%
    ["8z619/20400000006z18/4z1778/2z621/8z235/4z275/4z2483/4z344/4z2891/2z1108/"])))) (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["8z465/8z4043/8z3326/8z2419/"]))) (.node (.leaf
    (sunMask% ["8z10256/"])) (.leaf (sunMask% ["8z4777/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["8z6614/"])) (.leaf (sunMask% ["4z1696/2z2944/"]))) (.node (.leaf (sunMask%
    ["8z8061/"])) (.leaf (sunMask% ["81z27/2z21/1z289/4z4671/8z3916/2z714/1z145/"])))) (.node
    (.node (.leaf (sunMask% ["4z4058/2z1175/2z57/4z727/"])) (.leaf (sunMask%
    ["8z4155/2z79/4z3043/8z2976/"]))) (.node (.leaf (sunMask% ["8z654/2z176/4z9424/"])) (.leaf
    (sunMask% ["1z7786/4z1030/"])))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0))
    (.node (.leaf 0x0) (.leaf (sunMask% ["1z4978/4z3314/4z1030/"])))) (.node (.node (.leaf 0x0)
    (.leaf (sunMask% ["2z6100/"]))) (.node (.leaf (sunMask% ["8z4050/8z1554/"])) (.leaf (sunMask%
    ["1z145/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z323/4z1062/4z3423/2z736/1z143/2z35/1z856/1z211/1z49/"]))) (.node (.leaf
    0x200080000000000000010800000000000000000000000000000002000000000000000) (.leaf 0x0))) (.node
    (.node (.leaf 0x0) (.leaf 0x411000200000000000000000000000000000000000000020000)) (.node
    (.leaf (sunMask% ["2z2781/2z557/4z807/4z2308/2z103/8z26/1z522/4z135/1z49/"])) (.leaf
    0x0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["2z7929/4z597/4z843/"])) (.leaf (sunMask% ["8z156/1z5889/"]))) (.node (.leaf (sunMask%
    ["1z1426/8z735/"])) (.leaf (sunMask% ["8z2759/8z1414/"])))) (.node (.node (.leaf (sunMask%
    ["1z8899/1z104/2z1283/"])) (.leaf (sunMask% ["2z2169/1z1118/"]))) (.node (.leaf (sunMask%
    ["1z370/4z7760/"])) (.leaf (sunMask% ["8z5312/8z1414/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["8z7618/"])) (.leaf (sunMask% ["8z2757/2z3288/"]))) (.node (.leaf (sunMask%
    ["4z7877/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["8z5820/"])) (.leaf (sunMask%
    ["2z6256/"]))) (.node (.leaf (sunMask% ["1z5968/1z2162/"])) (.leaf 0x0))))) (.node (.node
    (.node (.node (.leaf (sunMask% ["8z2421/"])) (.leaf (sunMask% ["1z5277/8z4101/"]))) (.node
    (.leaf (sunMask% ["2z1946/1z1509/"])) (.leaf (sunMask% ["12z30/102z3456/"])))) (.node (.node
    (.leaf (sunMask% ["1z8117/"])) (.leaf (sunMask% ["2z2207/2z802/8z4101/"]))) (.node (.leaf
    (sunMask% ["1z3774/"])) (.leaf (sunMask% ["4z2114/1z68/1z3650/"]))))) (.node (.node (.node
    (.leaf (sunMask% ["2z915/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z1509/"])) (.leaf
    0x0))) (.node (.node (.leaf (sunMask% ["1z4184/2z915/"])) (.leaf (sunMask%
    ["10000400802z5090/"]))) (.node (.leaf (sunMask% ["8z6692/"])) (.leaf (sunMask%
    ["8z4209/4z5834/"]))))))) (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["1z4303/4z195/1z5100/"])) (.leaf (sunMask%
    ["4z617/1z431/1z2343/8z149/4z156/2z1416/1000002z10/1z170/800000002z21/4z3025/cz1856/"])))
    (.node (.leaf (sunMask% ["1z3945/8z5654/"])) (.leaf (sunMask% ["8z10044/"])))) (.node (.node
    (.leaf (sunMask% ["1z4494/8z3822/"])) (.leaf (sunMask% ["1z9379/"]))) (.node (.leaf (sunMask%
    ["1z3037/1z1822/2z3456/"])) (.leaf (sunMask%
    ["2z1059/8z714/1z4666/1z24/4z70/1z96/420001z1026/2z141/4z303/8z178/48z1799/"]))))) (.node
    (.node (.node (.leaf (sunMask%
    ["4z97/1z157/4z19/40000000004z57/8z410/8z4112/2z28/1z185/2z2918/1z97/8z136/"])) (.leaf
    (sunMask% ["8z4483/2z3844/"]))) (.node (.leaf (sunMask% ["c0000000810004z7476/"])) (.leaf
    0x0))) (.node (.node (.leaf (sunMask% ["4z3170/4z4779/"])) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["8z4721/4z4089/"])) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["12z44/4z367/1z5795/1z1531/"]))) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["4z651/4z707/12z1192/2z1842/8z620/4z3518/4z1247/"]))) (.node
    (.leaf (sunMask% ["4z58/1z4559/"])) (.leaf (sunMask% ["2z473/2z4738/8z3684/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["4z482/4z4416/2z4054/"])) (.leaf (sunMask%
    ["2z3525/4z1957/"]))) (.node (.leaf (sunMask% ["1z495/8z2363/2z2319/"])) (.leaf (sunMask%
    ["4z2988/8z391/2z62/az3552/"])))) (.node (.node (.leaf (sunMask%
    ["2z13/8z676/1z1127/4z481/12z344/2z200/8z1650/2z1606/2z168/2002002z4048/"])) (.leaf (sunMask%
    ["4z6882/8z2901/"]))) (.node (.leaf (sunMask% ["2z1300/4z858/1z687/8z6808/2z672/"])) (.leaf
    (sunMask% ["2z27/4z4431/8z5869/"])))))))) (.node (.node (.node (.node (.node (.node (.leaf
    (sunMask% ["4z1819/"])) (.leaf (sunMask% ["8z17/1z4072/1z4496/"]))) (.node (.leaf (sunMask%
    ["2z5546/8z1092/4z591/1z1227/"])) (.leaf (sunMask% ["8z4968/8z17/1z187/8z1897/1z1227/"]))))
    (.node (.node (.leaf (sunMask% ["8z1549/1z961/1z6960/2z616/"])) (.leaf (sunMask%
    ["1z2347/4z198/2z70/8z482/8z40/4z2640/1z3103/2z616/"]))) (.node (.leaf (sunMask%
    ["2z252/1z6221/8z1684/1z1227/"])) (.leaf (sunMask%
    ["4z566/2z695/2z264/4z3137/8z1679/2z11/4z790/1z1227/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["1z1630/8z206/8z6701/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["2z1528/1z5588/1z2269/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["8z1953/1z5757/4z1202/2z616/"])) (.leaf (sunMask%
    ["4z4829/4z213/20000000001z3969/2z616/"]))) (.node (.leaf (sunMask% ["4z1819/"])) (.leaf
    (sunMask% ["4001z3623/4z6232/"])))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["2z274/1z2680/8z295/1z301/8z299/1z4632/1z999/8z377/"])) (.leaf (sunMask%
    ["2z18/4z1034/1z4496/"]))) (.node (.leaf (sunMask% ["8z7381/2z1367/"])) (.leaf 0x0))) (.node
    (.node (.leaf (sunMask% ["1z8344/2z1323/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["4z135/8z388/2z182/1z5509/2z150/1z861/2z1242/1z92/"])) (.leaf (sunMask%
    ["4z2265/8002z3963/"]))))) (.node (.node (.node (.leaf (sunMask% ["8z581/8z2962/"])) (.leaf
    (sunMask% ["1z4833/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["4z1668/4z1849/4z1278/"]))))
    (.node (.node (.leaf (sunMask% ["2z493/8z1575/1z579/4z7524/"])) (.leaf (sunMask% [
    "4z689/4z1103/4z137/4z511/1z759/4z1023/8z410/4z228/8z251/2040081z15/4z711/2z3314/80000",
    "0004z1371/"]))) (.node (.leaf (sunMask% ["8z1575/1z7117/8z344/4z641/"])) (.leaf (sunMask%
      ["40900000008z16/20002z558/2z2169/8z335/20000000004z5000/"]))))))) (.node (.node (.node
      (.node (.node (.leaf (sunMask% ["8z2321/2z7358/"])) (.leaf (sunMask% ["4z8000/1z753/"])))
      (.node (.leaf (sunMask% ["488z10/2000008z9662/"])) (.leaf (sunMask% ["8z4600/8z65/"]))))
      (.node (.node (.leaf (sunMask% ["2z7358/"])) (.leaf (sunMask% ["2z4291/"]))) (.node (.leaf
      (sunMask% ["4z680/4z136/1z501/1z5416/"])) (.leaf (sunMask%
      ["20002z4183/8z563/2z2081/1z1784/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
      ["2z1631/1z753/"]))) (.node (.leaf (sunMask% ["1z6028/"])) (.leaf (sunMask%
      ["2z4036/4z2192/4z1195/1z1784/"])))) (.node (.node (.leaf (sunMask% ["1z2815/"])) (.leaf
      (sunMask% ["8z963/4z790/2z25/8z10/41z17/4z553/1z541/2z4291/"]))) (.node (.leaf (sunMask%
      ["1z6514/"])) (.leaf (sunMask% ["4z981/4z3699/"])))))) (.node (.node (.node (.node (.leaf
      (sunMask% ["1z5104/"])) (.leaf (sunMask% ["8z632/1z9458/"]))) (.node (.leaf (sunMask%
      ["8z2476/4z1386/8z6512/"])) (.leaf (sunMask% ["4z8200/1z1394/"])))) (.node (.node (.leaf
      (sunMask% ["8z420/2z8525/8z805/"])) (.leaf (sunMask% ["8z10091/"]))) (.node (.leaf
      (sunMask% ["8z3700/4z117/1z2105/2z1075/2z2447/1z27/4z899/"])) (.leaf (sunMask%
      ["8z4456/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z1116/"]))) (.node
      (.leaf (sunMask% ["8z5625/2z385/4z3039/4z375/1z740/"])) (.leaf (sunMask%
      ["4z1378/4z3683/4z472/"])))) (.node (.node (.leaf (sunMask%
      ["2z554/1z2173/204z20/4z192/2z1326/4z66/4z684/2z635/"])) (.leaf 0x0)) (.node (.leaf
      (sunMask% ["8z2519/1z38/4z919/"])) (.leaf (sunMask% ["4z2928/"])))))))))) (.node (.node
      (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z1116/"])))
      (.node (.leaf (sunMask% ["8z2793/4z1116/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
      ["1z3933/8z201/2z3226/"])) (.leaf (sunMask% ["1z569/4z5696/"]))) (.node (.leaf (sunMask%
      ["4z3742/4z3415/1z740/"])) (.leaf (sunMask% ["8z299/4z3683/4z327/8z144/"]))))) (.node
      (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z1495/"]))) (.node (.leaf (sunMask%
      ["2z9526/"])) (.leaf (sunMask% ["1z3003/2z2923/1z371/"])))) (.node (.node (.leaf 0x0)
      (.leaf (sunMask% ["2z8555/"]))) (.node (.leaf (sunMask% ["4z1529/"])) (.leaf (sunMask%
      ["4z1785/1z1784/4z358/"])))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node
      (.leaf (sunMask% ["2z353/4z141/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf
      (sunMask% ["2z206/8z268/"]))) (.node (.leaf 0x0) (.leaf 0x0)))) (.node (.node (.node (.leaf
      0x0) (.leaf (sunMask% ["1z8182/"]))) (.node (.leaf (sunMask% ["1z247/1z7934/"])) (.leaf
      0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z1971/4z6210/"]))) (.node (.leaf
      (sunMask% ["1z8182/"])) (.leaf 0x0)))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune2
