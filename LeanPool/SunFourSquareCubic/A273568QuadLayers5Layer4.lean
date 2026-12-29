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

/-- Four-prime pruning layer `L4` for the quad layers5layer4 case. -/
noncomputable def L4 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z10332/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["8z10332/"])))) (.node (.node (.leaf
    (sunMask% ["4z11585/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["4z2818/2z8766/"])) (.leaf
    (sunMask% ["2z8766/"]))))) (.node (.node (.node (.leaf (sunMask% ["1z11801/"])) (.leaf
    (sunMask% ["1z1468/8z10332/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["8z10332/"])))) (.node
    (.node (.leaf (sunMask% ["4z11585/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["4z11585/"]))
    (.leaf 0x0))))) (.node (.node (.node (.node (.leaf (sunMask% ["1z3736/2z6933/1z1130/"]))
    (.leaf (sunMask% ["1z3736/2z6933/1z1130/"]))) (.node (.leaf (sunMask%
    ["2z3623/2z4011/1z1130/"])) (.leaf (sunMask% ["2z3623/2z4011/1z1130/"])))) (.node (.node
    (.leaf (sunMask% ["2z5815/2z2248/"])) (.leaf (sunMask% ["2z37/2z8064/"]))) (.node (.leaf
    (sunMask% ["2z2959/2z5142/"])) (.leaf (sunMask% ["2z1084/2z4057/"]))))) (.node (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["1z7541/"]))) (.node (.leaf (sunMask% ["8z1791/"])) (.leaf
    (sunMask% ["1z1778/1z2710/1z7541/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z770/"]))) (.node (.leaf (sunMask% ["4z10691/"])) (.leaf (sunMask%
    ["4z438/1z3536/1z6715/"]))))))) (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["4z1813/4z4353/1z5476/"])) (.leaf (sunMask% ["4z9830/"]))) (.node (.leaf (sunMask%
    ["2z1183/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["4z3065/1z3792/1z4785/"])) (.leaf
    (sunMask% ["2z240/"]))) (.node (.leaf (sunMask% ["1z4785/"])) (.leaf 0x0)))) (.node (.node
    (.node (.leaf (sunMask% ["1z4106/1z279/4z398/"])) (.leaf (sunMask% ["1z7541/"]))) (.node
    (.leaf (sunMask% ["1z4785/"])) (.leaf (sunMask% ["1z6535/1z326/1z678/"])))) (.node (.node
    (.leaf (sunMask% ["4z8720/2z16/8z1092/"])) (.leaf (sunMask% ["4z9830/"]))) (.node (.leaf
    (sunMask% ["4z10691/"])) (.leaf (sunMask% ["4z9137/8z443/2z1109/"])))))) (.node (.node (.node
    (.node (.leaf (sunMask% ["8z2249/"])) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))) (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["8z12492/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z7864/"]))))) (.node (.node (.node (.leaf (sunMask% ["8z8858/"])) (.leaf (sunMask%
    ["8z994/2z2638/8z2826/2z6031/"]))) (.node (.leaf (sunMask% ["2z5289/"])) (.leaf (sunMask%
    ["2z158/1z3473/4z2574/2z5289/"])))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["4z3257/"])) (.leaf 0x0))))))) (.node (.node (.node (.node (.node (.node (.leaf
    (sunMask% ["8z8858/"])) (.leaf (sunMask% ["8z2327/8z2678/4z3851/"]))) (.node (.leaf 0x0)
    (.leaf (sunMask% ["1z11338/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z6031/"])))
    (.node (.leaf (sunMask% ["2z5289/"])) (.leaf (sunMask% ["1z4459/2z2389/8z2899/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["4z2367/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["8z8883/"])) (.leaf (sunMask% ["4z2178/4z1576/4z2367/"])))) (.node (.node (.leaf (sunMask%
    ["8z4570/4z4938/4z2367/"])) (.leaf (sunMask% ["8z4570/4z6023/4z1282/"]))) (.node (.leaf
    (sunMask% ["2z2451/8z1576/4z5118/4z2187/"])) (.leaf (sunMask% ["2z4028/4z4938/4z2367/"]))))))
    (.node (.node (.node (.node (.leaf (sunMask% ["2z6507/"])) (.leaf (sunMask%
    ["4z8620/4z1282/"]))) (.node (.leaf (sunMask% ["2z509/8z1941/8z2375/2z6507/"])) (.leaf
    (sunMask% ["2z11335/"])))) (.node (.node (.leaf (sunMask% ["8z11877/"])) (.leaf (sunMask%
    ["8z11877/"]))) (.node (.leaf (sunMask% ["8z8883/"])) (.leaf (sunMask%
    ["2z1976/4z3944/"]))))) (.node (.node (.node (.leaf (sunMask% ["2z6507/"])) (.leaf 0x0))
    (.node (.leaf (sunMask% ["4z1429/8z2375/2z4454/8z2052/"])) (.leaf (sunMask% ["2z5921/"]))))
    (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask% ["8z8883/"])) (.leaf 0x0))))))
    (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf
    (sunMask% ["2z9554/"])))) (.node (.node (.leaf (sunMask% ["4z4163/"])) (.leaf (sunMask%
    ["8z1976/"]))) (.node (.leaf (sunMask% ["4z2186/8z1976/"])) (.leaf 0x0)))) (.node (.node
    (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf (sunMask% ["2z3612/1z5941/"]))))
    (.node (.node (.leaf (sunMask% ["4z4163/"])) (.leaf (sunMask% ["2z7780/8z1453/8z522/"])))
    (.node (.leaf (sunMask% ["2z3462/4z2186/8z1976/"])) (.leaf 0x0))))) (.node (.node (.node
    (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf
    (sunMask% ["4z3959/"])) (.leaf (sunMask% ["2z1031/2z8725/"]))) (.node (.leaf (sunMask%
    ["4z11525/"])) (.leaf (sunMask% ["1z731/2z5209/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["2z1261/"])) (.leaf (sunMask% ["1z11054/"]))) (.node (.leaf (sunMask%
    ["1z7172/4z4330/1z859/"])) (.leaf (sunMask% ["4z3723/2z919/8z546/"])))) (.node (.node (.leaf
    (sunMask% ["2z1261/"])) (.leaf (sunMask% ["2z3246/4z5359/1z1508/"]))) (.node (.leaf (sunMask%
    ["8z7635/"])) (.leaf (sunMask% ["2z9250/8z317/8z546/"]))))))))) (.node (.node (.node (.node
    (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z10115/"]))) (.node (.leaf (sunMask%
    ["2z2097/8z6775/1z859/"])) (.leaf (sunMask% ["2z381/2z9733/"])))) (.node (.node (.leaf 0x0)
    (.leaf (sunMask% ["1z5948/2z3596/1z1508/"]))) (.node (.leaf (sunMask% ["4z5190/"])) (.leaf
    (sunMask% ["4z84/2z5105/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf
    0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0)))))
    (.node (.node (.node (.node (.leaf (sunMask% ["4z3332/2z3811/"])) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["4z6876/1z267/"])) (.leaf (sunMask% ["8z2469/2z1288/2z3811/"])))) (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["2z2504/4z776/4z8384/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z2888/1z1171/2z5100/"]))))) (.node (.node (.node (.leaf (sunMask% ["2z1398/"])) (.leaf
    0x0)) (.node (.leaf (sunMask% ["1z267/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["8z9102/2z1398/"])) (.leaf (sunMask% ["8z3569/4z5456/8z2927/"]))) (.node (.leaf (sunMask%
    ["8z7573/8z2927/"])) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["4z3332/2z3811/"])) (.leaf (sunMask% ["2z11666/"]))) (.node (.leaf (sunMask% ["4z7144/"]))
    (.leaf (sunMask% ["2z3811/"])))) (.node (.node (.leaf (sunMask% ["8z10501/"])) (.leaf
    (sunMask% ["8z2927/"]))) (.node (.leaf (sunMask% ["8z7573/8z2927/"])) (.leaf (sunMask%
    ["1z6272/"]))))) (.node (.node (.node (.leaf (sunMask% ["4z8295/"])) (.leaf (sunMask%
    ["8z8156/"]))) (.node (.leaf (sunMask% ["8z5868/1z715/1z3438/"])) (.leaf (sunMask%
    ["4z4846/1z2712/1z4154/"])))) (.node (.node (.leaf (sunMask% ["4z1191/8z7103/"])) (.leaf
    (sunMask% ["2z1999/8z7960/4z1568/"]))) (.node (.leaf (sunMask%
    ["2z1505/8z5868/1z475/8z2109/4z1568/"])) (.leaf (sunMask% ["1z8309/1z475/8z3678/"]))))))
    (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z1568/"]))) (.node (.leaf
    (sunMask% ["4z1568/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z8156/"]))) (.node (.leaf (sunMask% ["8z10227/"])) (.leaf (sunMask% ["2z8539/"])))))
    (.node (.node (.node (.leaf (sunMask% ["1z6055/2z811/"])) (.leaf 0x0)) (.node (.leaf 0x0)
    (.leaf (sunMask% ["2z1671/1z6867/"])))) (.node (.node (.leaf (sunMask% ["2z811/"])) (.leaf
    (sunMask% ["2z11529/"]))) (.node (.leaf (sunMask% ["2z7850/8z3678/"])) (.leaf (sunMask%
    ["8z3678/"])))))))) (.node (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["4z499/4z548/4z9133/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["8z264/4z984/1z8148/"]))
    (.leaf (sunMask% ["4z9682/"])))) (.node (.node (.leaf (sunMask%
    ["4z2932/1z2311/4z1409/8z3027/"])) (.leaf (sunMask% ["1z6428/"]))) (.node (.leaf (sunMask%
    ["8z2969/1z1990/4z562/8z3874/"])) (.leaf (sunMask% ["4z9682/"]))))) (.node (.node (.node
    (.leaf (sunMask% ["8z1431/8z12/8z1582/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["8z2291/8z1037/1z544/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["2z3969/4z2383/1z6749/"])) (.leaf (sunMask% ["1z6428/"]))) (.node (.leaf (sunMask%
    ["4z2184/2z519/1z6428/"])) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["8z1595/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["4z12321/"])) (.leaf 0x0))) (.node (.node
    (.leaf (sunMask% ["2z7362/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z544/"])) (.leaf
    0x0)))) (.node (.node (.node (.leaf (sunMask% ["4z3501/"])) (.leaf (sunMask%
    ["1z5299/2z5881/"]))) (.node (.leaf (sunMask% ["4z11024/"])) (.leaf (sunMask%
    ["4z564/4z245/4z7522/4z3501/"])))) (.node (.node (.leaf (sunMask% ["1z4916/4z2050/"])) (.leaf
    (sunMask% ["4z7407/"]))) (.node (.leaf (sunMask% ["1z4916/4z2050/"])) (.leaf 0x0)))))) (.node
    (.node (.node (.node (.node (.leaf (sunMask% ["2z5857/4z3501/"])) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["4z928/4z6545/8z2667/"])) (.leaf (sunMask% ["4z5711/4z3501/"])))) (.node (.node
    (.leaf (sunMask% ["2z9359/"])) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z9512/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["1z9604/"])) (.leaf (sunMask% ["1z9512/"])))) (.node (.node (.leaf (sunMask%
    ["1z4916/4z2050/"])) (.leaf (sunMask% ["1z3773/4z7407/"]))) (.node (.leaf (sunMask%
    ["4z881/4z928/4z2245/1z4916/4z2050/"])) (.leaf (sunMask% ["4z1810/4z9213/"])))))) (.node
    (.node (.node (.node (.leaf (sunMask% ["2z12256/"])) (.leaf (sunMask% ["2z1275/1z10980/"])))
    (.node (.leaf (sunMask% ["2z745/1z258/8z10721/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0)
    (.leaf 0x0)) (.node (.leaf (sunMask% ["8z10721/"])) (.leaf (sunMask% ["8z4456/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["2z1385/8z3247/1z7622/"])) (.leaf (sunMask%
    ["2z4633/1z3607/4z4014/"]))) (.node (.leaf (sunMask% ["1z5399/1z3607/4z4014/"])) (.leaf
    (sunMask% ["8z3247/1z6088/4z413/4z1119/"])))) (.node (.node (.leaf (sunMask% ["8z3010/"]))
    (.leaf 0x0)) (.node (.leaf (sunMask% ["2z1081/"])) (.leaf (sunMask% ["8z3693/"]))))))))))
    (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (sunMask% ["8z3010/"])) (.leaf
    (sunMask% ["4z1740/1z2273/"]))) (.node (.leaf (sunMask% ["4z325/1z1414/1z2273/"])) (.leaf
    0x0))) (.node (.node (.leaf (sunMask% ["8z10870/"])) (.leaf (sunMask% ["1z2273/"]))) (.node
    (.leaf (sunMask% ["1z1295/2z2727/1z6724/1z2273/"])) (.leaf (sunMask%
    ["8z1871/1z4541/8z762/8z3693/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z2258/"]))) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node
    (.leaf (sunMask% ["2z2025/"])) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf
    0x0)) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf
    0x0) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z3596/2z9208/"])))
    (.node (.leaf (sunMask% ["1z3596/2z1002/4z8205/"])) (.leaf (sunMask% ["1z10255/"])))) (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["1z1100/2z2495/2z9208/"]))) (.node (.leaf (sunMask%
    ["1z3596/2z9208/"])) (.leaf (sunMask% ["1z10255/"]))))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune5
