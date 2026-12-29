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

/-- Four-prime pruning layer `L3` for the quad layers5layer3 case. -/
noncomputable def L3 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z10332/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["8z10332/"])))) (.node (.node (.leaf
    (sunMask% ["4z11585/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["4z2818/2z8766/"])) (.leaf
    (sunMask% ["2z4708/2z4057/"]))))) (.node (.node (.node (.leaf (sunMask% ["1z9552/2z2248/"]))
    (.leaf (sunMask% ["1z1468/8z10332/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["8z10332/"]))))
    (.node (.node (.leaf (sunMask% ["4z11585/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["4z11585/"])) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["1z3736/2z6933/1z1130/"])) (.leaf (sunMask% ["1z3736/2z6933/1z1130/"]))) (.node (.leaf
    (sunMask% ["2z3623/2z4011/1z1130/"])) (.leaf (sunMask% ["2z3623/2z4011/1z1130/"])))) (.node
    (.node (.leaf (sunMask% ["2z1406/8z4408/2z2248/"])) (.leaf (sunMask%
    ["2z37/2z302/9z7761/"]))) (.node (.leaf (sunMask% ["2z2959/2z520/12z4620/"])) (.leaf
    (sunMask% ["2z443/2z1084/2z4057/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z2710/1z5970/2z1570/"]))) (.node (.leaf (sunMask% ["8z42/9z1748/"])) (.leaf (sunMask%
    ["1z1778/1z2710/1z7541/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z14/2z33/8z770/"]))) (.node (.leaf (sunMask% ["4z438/1z9281/1z970/"])) (.leaf (sunMask%
    ["4z438/1z3536/1z6715/"]))))))) (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["4z1813/4z4353/1z5476/"])) (.leaf (sunMask% ["4z1813/4z9480/1z349/"]))) (.node (.leaf
    (sunMask% ["8z12/2z25/2z1183/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["4z3065/1z3792/1z4785/"])) (.leaf (sunMask% ["2z11/12z227/"]))) (.node (.leaf (sunMask%
    ["4z6858/1z3697/2z1087/"])) (.leaf 0x0)))) (.node (.node (.node (.leaf (sunMask%
    ["1z4106/1z68/1z210/4z398/"])) (.leaf (sunMask% ["2z791/1z2546/4z4994/"]))) (.node (.leaf
    (sunMask% ["2z4988/1z2546/1z4785/"])) (.leaf (sunMask% ["1z6535/1z50/1z275/1z678/"]))))
    (.node (.node (.leaf (sunMask% ["4z8720/2z16/8z1086/200000"])) (.leaf (sunMask%
    ["2z1052/4z3146/4z6683/"]))) (.node (.leaf (sunMask% ["4z1055/8z4080/1z5554/"])) (.leaf
    (sunMask% ["4z8822/2z314/8z443/2z1109/"])))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["8z2249/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["4z2001/4z3309/"])) (.leaf (sunMask%
    ["4z1465/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z12492/"]))) (.node (.leaf 0x0)
    (.leaf (sunMask% ["4z7864/"]))))) (.node (.node (.node (.leaf (sunMask% ["8z8858/"])) (.leaf
    (sunMask% ["8z804/8z189/2z2638/8z2826/2z53/2z5977/"]))) (.node (.leaf (sunMask% ["2z5289/"]))
    (.leaf (sunMask% ["2z158/1z47/2z3425/4z1608/2z965/2z5289/"])))) (.node (.node (.leaf
    (sunMask% ["8z6618/4z2216/"])) (.leaf (sunMask% ["2z1140/"]))) (.node (.leaf (sunMask%
    ["4z3257/"])) (.leaf 0x0))))))) (.node (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["8z8858/"])) (.leaf (sunMask% ["8z2189/8z137/8z2678/4z2187/8z721/8z941/"]))) (.node (.leaf
    (sunMask% ["2z9265/"])) (.leaf (sunMask% ["1z11338/"])))) (.node (.node (.leaf (sunMask%
    ["1z10237/"])) (.leaf (sunMask% ["2z6031/"]))) (.node (.leaf (sunMask% ["2z5289/"])) (.leaf
    (sunMask% ["1z137/1z4321/2z2389/8z1981/1z116/4z800/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["2z2566/4z1576/4z2367/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["2z1898/802z11/108z8867/"])) (.leaf (sunMask% ["4z2178/4z1576/4z2367/"])))) (.node (.node
    (.leaf (sunMask% ["8z4570/4z4938/4z2367/"])) (.leaf (sunMask% ["8z4570/4z6023/4z1282/"])))
    (.node (.leaf (sunMask% ["2z2175/8z275/8z1576/4z2148/8z2969/4z2187/"])) (.leaf (sunMask%
    ["2z4028/4z4938/4z2367/"])))))) (.node (.node (.node (.node (.leaf (sunMask% ["2z6507/"]))
    (.leaf (sunMask% ["4z8620/4z1282/"]))) (.node (.leaf (sunMask%
    ["2z509/8z1941/8z2375/2z6507/"])) (.leaf (sunMask% ["2z11335/"])))) (.node (.node (.leaf
    (sunMask% ["8z7932/4z3944/"])) (.leaf (sunMask% ["8z7932/4z3944/"]))) (.node (.leaf (sunMask%
    ["8z8883/"])) (.leaf (sunMask% ["2z1976/4z3944/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["2z6507/"])) (.leaf (sunMask% ["1z2353/8z3736/2z5117/"]))) (.node (.leaf (sunMask%
    ["2z1381/4z1429/8z482/8z1892/2z4454/8z2052/"])) (.leaf (sunMask% ["2z5921/"])))) (.node
    (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask% ["8z5794/2z3088/"])) (.leaf 0x0))))))
    (.node (.node (.node (.node (.node (.leaf (sunMask% ["8z731/1z2060/2z5277/108z4499/"]))
    (.leaf (sunMask% ["8z13/1z12645/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z4175/8z2106/4z3271/"])))) (.node (.node (.leaf (sunMask% ["4z4163/"])) (.leaf (sunMask%
    ["8z5230/8z1976/"]))) (.node (.leaf (sunMask% ["4z2186/8z1976/"])) (.leaf 0x0)))) (.node
    (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask% ["2z1205/2z8289/"])) (.leaf
    (sunMask% ["1z840/2z34/2z3612/1z1975/2z3965/"])))) (.node (.node (.leaf (sunMask%
    ["4z4163/"])) (.leaf (sunMask% ["2z7780/8z1453/8z522/"]))) (.node (.leaf (sunMask%
    ["2z3462/4z2186/8z1976/"])) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf
    0x0)) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["1z6881/8z1676/4z3959/"])) (.leaf (sunMask% ["2z2888/2z1031/2z8725/"]))) (.node (.leaf
    (sunMask% ["4z942/1z9562/8z1019/"])) (.leaf (sunMask% ["1z731/2z1674/4z3534/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["2z714/8z546/"])) (.leaf (sunMask% ["1z11054/"]))) (.node
    (.leaf (sunMask% ["1z95/12z7171/4z2141/1z2188/1z859/"])) (.leaf (sunMask%
    ["4z3723/2z919/8z546/"])))) (.node (.node (.leaf (sunMask% ["2z714/8z546/"])) (.leaf
    (sunMask% ["2z3110/8z116/1z18/4z3173/4z2185/1z1508/"]))) (.node (.leaf (sunMask%
    ["8z7635/"])) (.leaf (sunMask% ["2z9250/8z317/8z546/"]))))))))) (.node (.node (.node (.node
    (.node (.node (.node (.leaf (sunMask% ["2z12503/"])) (.leaf (sunMask% ["2z10115/"]))) (.node
    (.leaf (sunMask% ["2z2722/2z2097/8z6775/1z859/"])) (.leaf (sunMask%
    ["2z381/2z130/8z8700/2z901/"])))) (.node (.node (.leaf (sunMask% ["2z6966/"])) (.leaf
    (sunMask% ["1z4064/2z1883/2z3596/1z1508/"]))) (.node (.leaf (sunMask% ["4z5190/"])) (.leaf
    (sunMask% ["4z84/2z70/8z3102/2z1931/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf 0x0))
    (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0)
    (.leaf 0x0))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["4z2630/4z14/4z348/1z337/2z3811/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["4z6876/1z267/"])) (.leaf (sunMask% ["8z2469/2z1288/2z3811/"])))) (.node (.node (.leaf 0x0)
    (.leaf (sunMask% ["2z579/2z1924/4z776/4z8384/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z2888/1z806/2z364/2z5100/"]))))) (.node (.node (.node (.leaf (sunMask% ["2z1398/"]))
    (.leaf 0x0)) (.node (.leaf (sunMask% ["1z267/"])) (.leaf 0x0))) (.node (.node (.leaf
    (sunMask% ["8z9102/2z1398/"])) (.leaf (sunMask% ["8z3569/4z5456/8z2927/"]))) (.node (.leaf
    (sunMask% ["8z7435/20000000001z127/8z198/1z2728/"])) (.leaf 0x0)))))) (.node (.node (.node
    (.node (.node (.leaf (sunMask% ["4z3062/2z269/2z3811/"])) (.leaf (sunMask% ["2z11666/"])))
    (.node (.leaf (sunMask% ["4z7144/"])) (.leaf (sunMask% ["2z3811/"])))) (.node (.node (.leaf
    (sunMask% ["8z10501/"])) (.leaf (sunMask% ["8z2927/"]))) (.node (.leaf (sunMask%
    ["8z7573/8z254/4z2672/"])) (.leaf (sunMask% ["1z6272/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["4z8295/"])) (.leaf (sunMask% ["8z1288/1z6867/"]))) (.node (.leaf (sunMask%
    ["8z5868/1z715/1z2414/1z1023/"])) (.leaf (sunMask% ["4z4846/1z2712/1z4154/"])))) (.node
    (.node (.leaf (sunMask% ["8z1759/4z1191/8z7103/"])) (.leaf (sunMask%
    ["2z1999/8z7960/4z1568/"]))) (.node (.leaf (sunMask%
    ["2z1505/8z2661/4z1006/4z1853/8z345/1z475/8z2109/4z1568/"])) (.leaf (sunMask%
    ["1z8309/1z475/8z3678/"])))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z10034/4z1568/"]))) (.node (.leaf (sunMask% ["4z1568/"])) (.leaf 0x0))) (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["8z8156/"]))) (.node (.leaf (sunMask% ["8z10227/"])) (.leaf
    (sunMask% ["2z8539/"]))))) (.node (.node (.node (.leaf (sunMask% ["1z6055/2z811/"])) (.leaf
    (sunMask% ["8z1230/4z11272/"]))) (.node (.leaf (sunMask% ["8z5097/"])) (.leaf (sunMask%
    ["2z1671/1z6867/"])))) (.node (.node (.leaf (sunMask% ["8z6291/2z811/"])) (.leaf (sunMask%
    ["2z11529/"]))) (.node (.leaf (sunMask% ["8z96/2z7850/8z3678/"])) (.leaf (sunMask%
    ["8z3678/"])))))))) (.node (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["4z499/4z548/4z9133/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["8z264/4z984/1z8148/"]))
    (.leaf (sunMask% ["4z5287/8z4394/"])))) (.node (.node (.leaf (sunMask%
    ["4z343/4z2932/1z2311/4004z1406/8z244/4z2782/"])) (.leaf (sunMask% ["1z6428/"]))) (.node
    (.leaf (sunMask% ["8z2338/4z630/1z1990/cz492/1z69/8z3874/"])) (.leaf (sunMask%
    ["4z9682/"]))))) (.node (.node (.node (.leaf (sunMask% ["8z1374/2z56/8z12/8z1582/"])) (.leaf
    0x0)) (.node (.leaf (sunMask% ["8z2291/8z1037/1z39/1z504/"])) (.leaf 0x0))) (.node (.node
    (.leaf (sunMask% ["2z3969/4z2383/1z6749/"])) (.leaf (sunMask% ["1z2670/2z3757/"]))) (.node
    (.leaf (sunMask% ["4z2184/2z519/1z6428/"])) (.leaf 0x0))))) (.node (.node (.node (.node
    (.leaf (sunMask% ["2z7854/8z1595/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["4z5296/2z7024/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["8z2596/2z7362/"])) (.leaf
    0x0)) (.node (.leaf (sunMask% ["4z6158/1z544/"])) (.leaf 0x0)))) (.node (.node (.node (.leaf
    (sunMask% ["4z3501/"])) (.leaf (sunMask% ["1z704/1z5299/2z5881/"]))) (.node (.leaf (sunMask%
    ["4z11024/"])) (.leaf (sunMask% ["4z564/4z245/4z7522/4z3501/"])))) (.node (.node (.leaf
    (sunMask% ["1z4843/4z72/4z2050/"])) (.leaf (sunMask%
    ["4z883/2z4195/4z379/4z4138/4z2709/2z558/"]))) (.node (.leaf (sunMask%
    ["2z376/1z4916/4z2050/"])) (.leaf certificateQuadLayers5Mask665)))))) (.node (.node (.node
    (.node (.node (.leaf (sunMask% ["2z5857/4z3501/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["4z928/4z3647/8z2897/8z2667/"])) (.leaf (sunMask% ["10002z2283/4z1228/4z4482/4z3501/"]))))
    (.node (.node (.leaf (sunMask% ["2z9359/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["1z1295/"])) (.leaf (sunMask% ["1z9512/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf 0x0))
    (.node (.leaf (sunMask% ["1z9604/"])) (.leaf (sunMask% ["1z9512/"])))) (.node (.node (.leaf
    (sunMask% ["1z4916/4z2050/"])) (.leaf (sunMask% ["1z1859/4z1913/4z5313/2z2093/"]))) (.node
    (.leaf (sunMask% ["8z108/4z881/4z928/4z2245/1z4916/4z2050/"])) (.leaf (sunMask%
    ["4z1810/4z9213/"])))))) (.node (.node (.node (.node (.leaf (sunMask% ["2z12256/"])) (.leaf
    (sunMask% ["2z723/1z551/1000008z4271/1z6702/"]))) (.node (.leaf (sunMask%
    ["2z745/1z258/az9773/4z947/"])) (.leaf (sunMask% ["4z12016/"])))) (.node (.node (.leaf 0x0)
    (.leaf 0x0)) (.node (.leaf (sunMask% ["8z10721/"])) (.leaf (sunMask% ["8z4456/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["2z1385/8z3247/1z7622/"])) (.leaf (sunMask%
    ["2z4633/1z3607/4z4014/"]))) (.node (.leaf (sunMask% ["1z5399/1z3607/4z4014/"])) (.leaf
    (sunMask% ["8z1005/1z2241/1z6088/4z413/4z1119/"])))) (.node (.node (.leaf (sunMask%
    ["8z1510/4z1499/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["2z1081/"])) (.leaf (sunMask%
    ["8z3693/"])))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
    (sunMask% ["2z6794/8z3010/"])) (.leaf (sunMask% ["4z1740/1z2273/"]))) (.node (.leaf (sunMask%
    ["4z325/1z1414/1z2273/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["8z10870/"])) (.leaf
    (sunMask% ["1z2273/"]))) (.node (.leaf (sunMask%
    ["1z1295/2z2727/1z68/1z68/1z238/1z5174/1z1172/1z2273/"])) (.leaf (sunMask%
    ["1z404/8z1871/1z4541/8z762/8z3693/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z1006/1z2258/"]))) (.node (.leaf (sunMask% ["4z12625/"])) (.leaf (sunMask%
    ["8z11704/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z7039/"]))) (.node (.leaf
    (sunMask% ["1z513/2z2025/"])) (.leaf (sunMask% ["1z8200/"])))))) (.node (.node (.node (.node
    (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf
    0x0)) (.node (.leaf 0x0) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z3596/2z9208/"]))) (.node (.leaf (sunMask% ["1z3596/2z1002/4z8205/"])) (.leaf (sunMask%
    ["1z8402/8z1852/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z1100/2z2495/2z9208/"]))) (.node (.leaf (sunMask% ["1z3596/2z9208/"])) (.leaf (sunMask%
    ["1z8402/8z1852/"]))))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune5
