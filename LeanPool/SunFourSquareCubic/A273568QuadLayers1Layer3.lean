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

/-- Four-prime pruning layer `L3` for the quad layers1layer3 case. -/
noncomputable def L3 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node
    (.leaf (sunMask% ["4z1544/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["8z1451/2z4001/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["8z2026/"])) (.leaf (sunMask%
    ["8z2026/"]))))) (.node (.node (.node (.leaf (sunMask% ["8z4602/"])) (.leaf (sunMask%
    ["8z4602/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["8z2351/8z2385/"])))) (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["4z5339/"]))) (.node (.leaf 0x0) (.leaf 0x0))))) (.node (.node
    (.node (.node (.leaf (sunMask% ["8z4602/"])) (.leaf (sunMask% ["8z4602/"]))) (.node (.leaf
    (sunMask% ["8z2026/"])) (.leaf (sunMask% ["8z2026/"])))) (.node (.node (.leaf (sunMask%
    ["8z1451/2z4001/"])) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf (sunMask% ["8z2351/8z2385/"])))))
    (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z4181/4z306/"]))) (.node (.leaf
    (sunMask% ["40000002z4946/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z10/8z5512/"]))) (.node (.leaf (sunMask% ["2z2385/4z364/"])) (.leaf 0x0)))))) (.node
    (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z2075/1z1138/"]))) (.node (.leaf
    (sunMask% ["4000000002z3519/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z12/8z2565/"]))) (.node (.leaf (sunMask% ["8z564/4z1165/"])) (.leaf 0x0)))) (.node (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["2z3349/1z1138/"]))) (.node (.leaf (sunMask%
    ["8z1365/4z364/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z2907/4z306/"]))) (.node (.leaf (sunMask% ["2z1584/4z1165/"])) (.leaf 0x0))))) (.node
    (.node (.node (.node (.leaf (sunMask% ["4z6341/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["8z4907/1z1438/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z653/1z6373/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["8z505/8z6345/"]))))) (.node (.node
    (.node (.leaf (sunMask% ["1z5560/"])) (.leaf (sunMask% ["8z7027/"]))) (.node (.leaf (sunMask%
    ["4z2569/"])) (.leaf (sunMask% ["8z6345/"])))) (.node (.node (.leaf (sunMask%
    ["2z2604/8z4424/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["2z7017/"])) (.leaf 0x0)))))))
    (.node (.node (.node (.node (.node (.node (.leaf (sunMask% ["2z1468/1z5560/"])) (.leaf
    (sunMask% ["4z5343/"]))) (.node (.leaf (sunMask% ["2z3867/"])) (.leaf (sunMask%
    ["8z897/1z2085/2z3867/"])))) (.node (.node (.leaf (sunMask% ["4z2652/"])) (.leaf (sunMask%
    ["8z427/1z3720/4z2652/"]))) (.node (.leaf (sunMask% ["8z3776/4z2569/"])) (.leaf (sunMask%
    ["8z1982/"]))))) (.node (.node (.node (.leaf (sunMask% ["8z5762/8z81/"])) (.leaf 0x0)) (.node
    (.leaf (sunMask% ["4z4286/1z11/1z1837/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["4z1420/"])) (.leaf (sunMask% ["1z4806/4z1420/"]))) (.node (.leaf (sunMask% ["1z1837/"]))
    (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z6227/"])))
    (.node (.leaf (sunMask% ["1z1562/11z185/4z1651/"])) (.leaf (sunMask% ["4z5765/"])))) (.node
    (.node (.leaf (sunMask% ["4z1420/"])) (.leaf (sunMask% ["4z1420/"]))) (.node (.leaf (sunMask%
    ["1z1563/1z1837/"])) (.leaf 0x0)))) (.node (.node (.node (.leaf (sunMask% ["8z5762/8z81/"]))
    (.leaf (sunMask% ["1z2865/"]))) (.node (.leaf (sunMask% ["1z1837/"])) (.leaf (sunMask%
    ["1z1353/4z2899/1z2865/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z7239/"])))
    (.node (.leaf (sunMask% ["1z185/4z1651/"])) (.leaf 0x0)))))) (.node (.node (.node (.node
    (.node (.leaf (sunMask% ["8z2442/"])) (.leaf (sunMask% ["8z2442/"]))) (.node (.leaf (sunMask%
    ["2z174/"])) (.leaf (sunMask% ["1z6732/"])))) (.node (.node (.leaf (sunMask%
    ["8z2977/1z3654/"])) (.leaf (sunMask% ["1z7037/"]))) (.node (.leaf (sunMask% ["1z7037/"]))
    (.leaf (sunMask% ["2z5487/"]))))) (.node (.node (.node (.leaf (sunMask% ["8z443/1z3654/"]))
    (.leaf (sunMask% ["8z4098/"]))) (.node (.leaf (sunMask% ["8z3923/2z174/"])) (.leaf (sunMask%
    ["1z2627/2000008z12/8z3968/4z116/"])))) (.node (.node (.leaf (sunMask% ["8z6632/"])) (.leaf
    (sunMask% ["1z2821/2z4215/"]))) (.node (.leaf (sunMask% ["1z6220/4z816/"])) (.leaf 0x0)))))
    (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask% ["4z816/"]))
    (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["1z1872/"])) (.leaf (sunMask% ["2z4215/"])))
    (.node (.leaf 0x0) (.leaf (sunMask% ["4z116/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["1z800/"]))) (.node (.leaf (sunMask% ["1z3975/"])) (.leaf 0x0))) (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["2z5294/"]))) (.node (.leaf (sunMask% ["4z502/"])) (.leaf
    0x0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node
    (.leaf (sunMask% ["1z3472/4z502/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z4493/1z800/"]))) (.node (.leaf 0x0) (.leaf 0x0)))) (.node (.node (.node (.leaf (sunMask%
    ["2z4878/"])) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["2z4878/"])) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))))) (.node (.node (.node (.node
    (.leaf (sunMask% ["2z1018/4z5546/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["1z4191/2z998/"])) (.leaf (sunMask% ["1z5331/"])))) (.node (.node (.leaf (sunMask%
    ["8z2002/"])) (.leaf (sunMask% ["8z1450/8z1963/"]))) (.node (.leaf (sunMask% ["1z5190/"]))
    (.leaf (sunMask% ["1z2838/4z2492/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["1z676/4z622/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["2z301/4z696/"])) (.leaf 0x0)))
    (.node (.node (.leaf (sunMask% ["8z1379/4z622/"])) (.leaf (sunMask% ["8z1963/"]))) (.node
    (.leaf (sunMask% ["4z1651/2z4157/"])) (.leaf 0x0)))))) (.node (.node (.node (.node (.node
    (.leaf (sunMask% ["2z6565/"])) (.leaf (sunMask% ["8z3414/"]))) (.node (.leaf (sunMask%
    ["4z696/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["1z1299/"])) (.leaf 0x0)) (.node
    (.leaf (sunMask% ["4z5809/"])) (.leaf (sunMask% ["4z2492/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["4z5492/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z6932/"])) (.leaf 0x0)))
    (.node (.node (.leaf (sunMask% ["4z5492/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["2z5926/"])) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf (sunMask% ["2z6115/"]))
    (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["4z4782/"]))
    (.leaf (sunMask% ["4z1020/cz20/8z73/8z2585/2z2101/"]))) (.node (.leaf (sunMask% ["4z4782/"]))
    (.leaf (sunMask% ["4z1020/4z1785/1z2996/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["8z2757/"])) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["8z2757/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z6932/"])) (.leaf (sunMask%
    ["1z2996/"])))))))) (.node (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["2z5950/1z1268/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z760/1z1268/"])) (.leaf
    (sunMask% ["2z646/"])))) (.node (.node (.leaf (sunMask% ["8z5201/"])) (.leaf (sunMask%
    ["2z1042/"]))) (.node (.leaf (sunMask% ["1z2029/"])) (.leaf (sunMask% ["2z646/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["8z1693/1z3061/"])) (.leaf (sunMask% ["1z6353/"]))) (.node
    (.leaf (sunMask% ["2z273/2z5369/"])) (.leaf (sunMask% ["2z7005/"])))) (.node (.node (.leaf
    (sunMask% ["8z3932/1z1268/"])) (.leaf (sunMask% ["2z1042/"]))) (.node (.leaf (sunMask%
    ["8z4887/1z1268/"])) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["2z2463/8z1693/1z3061/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["2z2733/"])) (.leaf
    (sunMask% ["2z7005/"])))) (.node (.node (.leaf (sunMask% ["1z3838/"])) (.leaf (sunMask%
    ["1z6353/"]))) (.node (.leaf (sunMask% ["8z512/2z273/2z5369/"])) (.leaf 0x0)))) (.node (.node
    (.node (.leaf (sunMask% ["2z294/"])) (.leaf (sunMask% ["4z3365/"]))) (.node (.leaf 0x0)
    (.leaf (sunMask% ["8z2738/8z2112/8z897/"])))) (.node (.node (.leaf (sunMask% ["1z4308/"]))
    (.leaf (sunMask% ["8z3731/"]))) (.node (.leaf (sunMask% ["2z4991/"])) (.leaf (sunMask%
    ["4z26/4z5564/"]))))))) (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["1z672/8z5068/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["2z4991/"])) (.leaf (sunMask%
    ["2z1733/1z751/"])))) (.node (.node (.leaf (sunMask% ["8z4773/2z294/"])) (.leaf 0x0)) (.node
    (.leaf 0x0) (.leaf (sunMask% ["8z524/2z1263/8z1221/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["1z5741/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z1346/"])) (.leaf (sunMask%
    ["8z4527/8z927/2z293/"])))) (.node (.node (.leaf (sunMask% ["1z1991/4z2316/"])) (.leaf
    (sunMask% ["1z532/8z1234/8z365/4z1048/408z20/1z1638/1z627/8z26/"]))) (.node (.leaf (sunMask%
    ["4z2316/"])) (.leaf (sunMask% ["4z2022/2z293/"])))))) (.node (.node (.node (.node (.leaf
    0x0) (.leaf 0x0)) (.node (.leaf (sunMask% ["8z89/1z7073/"])) (.leaf 0x0))) (.node (.node
    (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask% ["8z89/1z4908/4z2164/"])) (.leaf (sunMask%
    ["8z1354/1z3056/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z774/"])))
    (.node (.leaf (sunMask% ["4z251/1z522/"])) (.leaf (sunMask% ["4z3306/1z3804/"])))) (.node
    (.node (.leaf (sunMask% ["2z681/1z2033/"])) (.leaf (sunMask% ["2z2715/"]))) (.node (.leaf
    (sunMask% ["2z2715/"])) (.leaf (sunMask% ["8z1695/2z681/1z2033/"])))))))))) (.node (.node
    (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z774/"]))) (.node
    (.leaf (sunMask% ["4z1389/4z774/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0))
    (.node (.leaf (sunMask% ["1z522/"])) (.leaf (sunMask% ["1z3056/"]))))) (.node (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["2z1542/1z366/"]))) (.node (.leaf (sunMask%
    ["2z3023/2z1915/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z272/1z3066/"]))) (.node (.leaf (sunMask% ["2z3005/1z331/"])) (.leaf 0x0))))) (.node
    (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z4632/"]))) (.node (.leaf (sunMask%
    ["2z1915/"])) (.leaf (sunMask% ["2z5605/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z3339/"]))) (.node (.leaf (sunMask% ["2z2895/"])) (.leaf (sunMask% ["2z5605/"]))))) (.node
    (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z5651/"]))) (.node (.leaf (sunMask%
    ["2z2755/2z2895/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z1018/4z4632/"]))) (.node (.leaf (sunMask% ["2z5651/"])) (.leaf 0x0)))))) (.leaf 0))
    (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune1
