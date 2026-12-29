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

/-- Four-prime pruning layer `L3` for the quad layers2layer3 case. -/
noncomputable def L3 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z9439/"]))) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z6013/"]))) (.node (.leaf (sunMask% ["2z2901/"])) (.leaf (sunMask% ["2z2901/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["1z6626/"])) (.leaf (sunMask% ["1z6626/"]))) (.node (.leaf
    (sunMask% ["1z6981/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["2z9631/"])) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["1z6626/"])) (.leaf (sunMask% ["1z6626/"]))) (.node (.leaf (sunMask% ["2z2901/"])) (.leaf
    (sunMask% ["2z2901/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z6013/"]))) (.node
    (.leaf (sunMask% ["1z6981/"])) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x0) (.leaf 0x0))
    (.node (.leaf (sunMask% ["8z2073/8z7242/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["4z2327/8z8015/"]))) (.node (.leaf 0x0) (.leaf 0x0)))))) (.node (.node (.node
    (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask% ["8z5008/2z5116/"])) (.leaf
    0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z5076/2z3759/"]))) (.node (.leaf 0x0)
    (.leaf 0x0)))) (.node (.node (.node (.leaf 0x8000000000000000000000) (.leaf 0x0)) (.node
    (.leaf 0x0) (.leaf (sunMask% ["2z370/"])))) (.node (.node (.leaf 0x8000000000000000000000)
    (.leaf 0x0)) (.node (.leaf 0x0) (.leaf (sunMask% ["2z370/"])))))) (.node (.node (.node (.node
    (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask% ["2z6652/"])) (.leaf (sunMask%
    ["8z6715/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z10146/"]))) (.node (.leaf 0x0)
    (.leaf (sunMask% ["4z9244/"]))))) (.node (.node (.node (.leaf (sunMask% ["4z8428/"])) (.leaf
    (sunMask% ["8z557/2z4638/2z4949/"]))) (.node (.leaf (sunMask% ["2z9588/"])) (.leaf (sunMask%
    ["4z815/4z4815/1z3612/"])))) (.node (.node (.leaf (sunMask% ["1z2437/"])) (.leaf (sunMask%
    ["8z2244/"]))) (.node (.leaf 0x0) (.leaf 0x0))))))) (.node (.node (.node (.node (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["2z1815/8z2822/2z4949/"]))) (.node (.leaf (sunMask%
    ["2z4202/2z5385/"])) (.leaf (sunMask% ["2z5595/"])))) (.node (.node (.leaf (sunMask%
    ["4z4373/1z4054/"])) (.leaf (sunMask% ["1z3858/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z4815/1z762/1z2849/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["8z2171/2z501/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["8z2010/"]))
    (.leaf (sunMask% ["8z301/4z7068/8z2010/"]))) (.node (.leaf (sunMask%
    ["8z2312/1z4394/8z2673/"])) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["4z9079/"]))) (.node (.leaf (sunMask% ["8z2673/"])) (.leaf (sunMask%
    ["1z6956/"])))) (.node (.node (.leaf (sunMask% ["8z2010/"])) (.leaf (sunMask% ["8z2010/"])))
    (.node (.leaf (sunMask% ["1z4394/8z2673/"])) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x0)
    (.leaf (sunMask% ["8z4481/1z4899/"]))) (.node (.leaf (sunMask% ["8z3936/4z2770/8z2673/"]))
    (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z7607/"]))) (.node (.leaf
    (sunMask% ["4z2770/8z2673/"])) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf
    (sunMask% ["1z1928/4z6020/"])) (.leaf (sunMask% ["4z2478/1z2421/4z1119/"]))) (.node (.leaf
    (sunMask% ["1z4329/"])) (.leaf (sunMask% ["6z2419/8z2995/4z4345/"])))) (.node (.node (.leaf
    0x0) (.leaf (sunMask% ["8z10256/"]))) (.node (.leaf (sunMask% ["8z10256/"])) (.leaf (sunMask%
    ["8z4777/"]))))) (.node (.node (.node (.leaf (sunMask% ["8z6614/"])) (.leaf (sunMask%
    ["2z2944/"]))) (.node (.leaf (sunMask% ["8z8061/"])) (.leaf (sunMask%
    ["81z27/2z4983/8z4631/1z145/"])))) (.node (.node (.leaf (sunMask% ["4z6020/"])) (.leaf
    (sunMask% ["8z4155/2z79/4z6020/"]))) (.node (.leaf (sunMask% ["8z10256/"])) (.leaf (sunMask%
    ["4z1030/"])))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0)
    (.leaf (sunMask% ["4z3314/4z1030/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z6100/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["1z145/"]))))) (.node (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["4z5403/1z1068/1z49/"]))) (.node (.leaf
    0x10000000000000000000000000000000000000000000000000) (.leaf 0x0))) (.node (.node (.leaf 0x0)
    (.leaf 0x10000000000000000000000000000000000000000000000000)) (.node (.leaf (sunMask%
    ["4z3220/8z685/1z49/"])) (.leaf 0x0)))))))) (.node (.node (.node (.node (.node (.node (.node
    (.leaf (sunMask% ["4z843/"])) (.leaf (sunMask% ["8z6046/"]))) (.node (.leaf (sunMask%
    ["1z1426/8z735/"])) (.leaf (sunMask% ["8z1414/"])))) (.node (.node (.leaf (sunMask%
    ["2z1283/"])) (.leaf (sunMask% ["2z2169/1z1118/"]))) (.node (.leaf (sunMask% ["1z8131/"]))
    (.leaf (sunMask% ["8z1414/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z2757/2z3288/"]))) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0))
    (.node (.leaf (sunMask% ["1z5968/1z2162/"])) (.leaf 0x0))))) (.node (.node (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["1z5277/8z4101/"]))) (.node (.leaf (sunMask%
    ["2z1946/1z1509/"])) (.leaf (sunMask% ["2z3456/"])))) (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["2z802/8z4101/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["4z2183/1z3650/"])))))
    (.node (.node (.node (.leaf (sunMask% ["2z915/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["1z1509/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["1z4184/2z915/"])) (.leaf
    (sunMask% ["1z5100/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["8z4209/4z5834/"]))))))) (.node
    (.node (.node (.node (.node (.leaf (sunMask% ["1z4499/1z5100/"])) (.leaf (sunMask%
    ["2z1416/1z195/2z4904/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["8z10044/"])))) (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["1z9379/"]))) (.node (.leaf (sunMask%
    ["1z4860/2z3456/"])) (.leaf (sunMask% ["1z193/2z1476/8z1979/"]))))) (.node (.node (.node
    (.leaf (sunMask% ["4z468/8z7344/8z136/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["8z7481/"]))
    (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["4z7950/"])) (.leaf 0x0)) (.node (.leaf 0x0)
    (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z1531/"])))
    (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z9784/"])))
    (.node (.leaf 0x0) (.leaf 0x0)))) (.node (.node (.node (.leaf (sunMask% ["2z4054/"])) (.leaf
    (sunMask% ["2z3525/4z1957/"]))) (.node (.leaf (sunMask% ["8z2363/2z2319/"])) (.leaf 0x0)))
    (.node (.node (.leaf (sunMask% ["8z1650/2z1775/2z4054/"])) (.leaf (sunMask% ["4z9784/"])))
    (.node (.leaf (sunMask% ["2z2847/8z7481/"])) (.leaf 0x0))))))) (.node (.node (.node (.node
    (.node (.node (.leaf (sunMask% ["4z1819/"])) (.leaf (sunMask% ["1z4496/"]))) (.node (.leaf
    (sunMask% ["8z1092/4z591/1z1227/"])) (.leaf (sunMask% ["1z1227/"])))) (.node (.node (.leaf
    (sunMask% ["1z961/1z6960/2z616/"])) (.leaf (sunMask% ["2z616/"]))) (.node (.leaf (sunMask%
    ["2z6474/8z1684/1z1227/"])) (.leaf (sunMask% ["1z1227/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["1z1630/8z6908/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["2z1528/1z7858/"]))
    (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["1z5757/4z1202/2z616/"])) (.leaf (sunMask%
    ["2z616/"]))) (.node (.leaf (sunMask% ["4z1819/"])) (.leaf (sunMask% ["4z6232/"])))))) (.node
    (.node (.node (.node (.leaf (sunMask% ["2z2955/8z6908/"])) (.leaf (sunMask% ["1z4496/"])))
    (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["4z707/1z7858/"])) (.leaf (sunMask% ["4z6232/"]))))) (.node (.node (.node (.leaf
    0x0) (.leaf (sunMask% ["1z4833/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["4z1278/"]))))
    (.node (.node (.leaf (sunMask% ["8z1575/1z8104/"])) (.leaf (sunMask%
    ["4z649/1z2697/4z5406/"]))) (.node (.leaf (sunMask% ["8z1575/1z8104/"])) (.leaf (sunMask%
    ["1z8104/"]))))))) (.node (.node (.node (.node (.node (.leaf (sunMask% ["8z2321/2z7358/"]))
    (.leaf (sunMask% ["4z8000/1z753/"]))) (.node (.leaf (sunMask% ["8z9680/"])) (.leaf 0x0)))
    (.node (.node (.leaf (sunMask% ["2z7358/"])) (.leaf (sunMask% ["2z4291/"]))) (.node (.leaf
    (sunMask% ["4z817/1z5918/"])) (.leaf (sunMask% ["8z2645/1z1784/"]))))) (.node (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["1z753/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z7425/1z1784/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["41z17/4z553/1z541/2z4291/"]))) (.node (.leaf 0x0) (.leaf 0x0))))) (.node (.node (.node
    (.node (.leaf (sunMask% ["1z5104/"])) (.leaf (sunMask% ["8z10091/"]))) (.node (.leaf
    (sunMask% ["8z2476/4z7899/"])) (.leaf (sunMask% ["4z9595/"])))) (.node (.node (.leaf
    (sunMask% ["8z420/2z9331/"])) (.leaf (sunMask% ["8z10091/"]))) (.node (.leaf (sunMask%
    ["8z7000/2z3375/"])) (.leaf (sunMask% ["8z4456/"]))))) (.node (.node (.node (.leaf 0x0)
    (.leaf (sunMask% ["4z1116/"]))) (.node (.leaf (sunMask% ["4z3039/4z375/1z740/"])) (.leaf
    (sunMask% ["4z1378/4z3683/4z472/"])))) (.node (.node (.leaf (sunMask% ["1z5104/"])) (.leaf
    0x0)) (.node (.leaf 0x0) (.leaf 0x0))))))))) (.node (.node (.node (.node (.node (.node (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["4z1116/"]))) (.node (.leaf (sunMask% ["4z1116/"]))
    (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["1z7362/"])) (.leaf (sunMask% ["4z5696/"])))
    (.node (.leaf (sunMask% ["4z3742/4z3415/1z740/"])) (.leaf (sunMask%
    ["8z299/4z3683/4z472/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["2z9526/"])) (.leaf (sunMask% ["2z3295/"])))) (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["2z8555/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["1z2143/"])))))) (.node (.node
    (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask% ["4z141/"])) (.leaf 0x0)))
    (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z268/"]))) (.node (.leaf 0x0) (.leaf 0x0))))
    (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z8182/"]))) (.node (.leaf (sunMask%
    ["1z8182/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z8182/"]))) (.node
    (.leaf (sunMask% ["1z8182/"])) (.leaf 0x0)))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune2
