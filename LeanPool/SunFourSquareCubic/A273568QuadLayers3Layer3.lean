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

/-- Four-prime pruning layer `L3` for the quad layers3layer3 case. -/
noncomputable def L3 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z14897/"]))) (.node (.leaf (sunMask% ["1z3580/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0)
    (.leaf 0x0)) (.node (.leaf (sunMask% ["2z1250/4z3381/"])) (.leaf (sunMask% ["2z4632/"])))))
    (.node (.node (.node (.leaf (sunMask% ["2z10511/"])) (.leaf (sunMask% ["4z919/2z10511/"])))
    (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z12280/"])))
    (.node (.leaf (sunMask% ["4z15223/"])) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf
    (sunMask% ["2z10511/"])) (.leaf (sunMask% ["2z10511/"]))) (.node (.leaf (sunMask%
    ["2z4632/"])) (.leaf (sunMask% ["2z4632/"])))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node
    (.leaf 0x0) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["2z14788/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z16303/"]))) (.node (.leaf 0x0) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf
    0x0) (.leaf 0x0)) (.node (.leaf (sunMask% ["8z15978/"])) (.leaf 0x0))) (.node (.node (.leaf
    0x0) (.leaf (sunMask% ["8z14027/"]))) (.node (.leaf 0x0) (.leaf 0x0)))) (.node (.node (.node
    (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf
    0x0)) (.node (.leaf 0x0) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf
    0x40000000000000000000000000000000000000000000000000000000000000)) (.node (.leaf (sunMask%
    ["4z3331/"])) (.leaf (sunMask% ["2z10492/4z61/"])))) (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["8z1373/2z14630/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["8z1225/4z14503/"])))))
    (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z14966/8z1037/"]))) (.node (.leaf 0x0)
    (.leaf (sunMask% ["4z12799/1z1703/"])))) (.node (.node (.leaf (sunMask% ["2z10172/"])) (.leaf
    (sunMask% ["2z2980/2z508/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["2z508/"])))))))) (.node
    (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z3809/4z61/"]))) (.node
    (.leaf (sunMask% ["1z8552/"])) (.leaf (sunMask% ["8z529/4z1519/1z13617/4z61/"])))) (.node
    (.node (.leaf (sunMask% ["8z6365/"])) (.leaf (sunMask% ["2z971/2z1530/1z12590/2z508/"])))
    (.node (.leaf 0x0) (.leaf (sunMask% ["4z10007/2z508/"]))))) (.node (.node (.node (.leaf 0x0)
    (.leaf 0x0)) (.node (.leaf (sunMask% ["2z776/"])) (.leaf 0x0))) (.node (.node (.leaf
    (sunMask% ["4z3256/"])) (.leaf (sunMask% ["1z11053/4z3256/"]))) (.node (.leaf (sunMask%
    ["8z8073/"])) (.leaf (sunMask% ["8z8073/"])))))) (.node (.node (.node (.node (.leaf 0x0)
    (.leaf (sunMask% ["1z14310/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["1z13235/"])))) (.node
    (.node (.leaf (sunMask% ["4z3256/"])) (.leaf (sunMask% ["4z3256/"]))) (.node (.leaf 0x0)
    (.leaf 0x0)))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z7803/"]))) (.node (.leaf
    (sunMask% ["8z3055/1z5017/"])) (.leaf (sunMask% ["2z1964/4z1033/1z5161/8z8073/"])))) (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["2z4602/4z12010/"]))) (.node (.leaf 0x0) (.leaf
    0x0)))))) (.node (.node (.node (.node (.node (.leaf (sunMask% ["2z12541/"])) (.leaf (sunMask%
    ["1z1808/"]))) (.node (.leaf (sunMask% ["4z6816/"])) (.leaf (sunMask% ["4z11586/"])))) (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["2z16163/"]))) (.node (.leaf (sunMask%
    ["2z6813/8z9349/"])) (.leaf 0x0)))) (.node (.node (.node (.leaf (sunMask% ["2z9396/"]))
    (.leaf (sunMask% ["2z4725/4z4670/"]))) (.node (.leaf (sunMask% ["2z9396/"])) (.leaf (sunMask%
    ["4z45/2z9145/4z250/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["2z6587/1z9575/"])))
    (.node (.leaf (sunMask% ["2z16163/"])) (.leaf (sunMask% ["4z1568/"])))))) (.node (.node
    (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf (sunMask% ["4z1568/"]))))
    (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z9575/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z250/"]))))) (.node (.node (.node (.leaf (sunMask% ["2z10596/"])) (.leaf (sunMask%
    ["1z10303/"]))) (.node (.leaf (sunMask% ["2z10596/"])) (.leaf 0x0))) (.node (.node (.leaf
    (sunMask% ["1z6583/"])) (.leaf (sunMask% ["1z6583/"]))) (.node (.leaf (sunMask% ["4z6291/"]))
    (.leaf 0x0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["2z9276/4z1319/"])) (.leaf (sunMask% ["1z9493/"]))) (.node (.leaf (sunMask% ["2z10596/"]))
    (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["1z4615/1z1967/"])) (.leaf (sunMask%
    ["1z6583/"]))) (.node (.leaf (sunMask% ["8z12745/"])) (.leaf 0x0)))) (.node (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["1z9493/"]))) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node
    (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask% ["8z12745/"])) (.leaf 0x0))))) (.node (.node
    (.node (.node (.leaf (sunMask% ["2z5048/2z7642/"])) (.leaf (sunMask% ["1z14734/"]))) (.node
    (.leaf (sunMask% ["1z2374/"])) (.leaf (sunMask% ["2z7642/"])))) (.node (.node (.leaf
    (sunMask% ["2z7642/"])) (.leaf (sunMask% ["2z5584/"]))) (.node (.leaf (sunMask% ["2z5584/"]))
    (.leaf (sunMask% ["2z7642/"]))))) (.node (.node (.node (.leaf (sunMask% ["4z1519/2z1467/"]))
    (.leaf 0x0)) (.node (.leaf (sunMask% ["1z765/1z1608/"])) (.leaf 0x0))) (.node (.node (.leaf
    (sunMask% ["2z1467/"])) (.leaf (sunMask% ["2z5584/"]))) (.node (.leaf (sunMask%
    ["2z3942/2z5584/"])) (.leaf (sunMask% ["8z15856/"]))))))) (.node (.node (.node (.node (.node
    (.leaf (sunMask% ["2z424/8z14710/"])) (.leaf (sunMask% ["2z10321/"]))) (.node (.leaf
    (sunMask% ["1z1608/"])) (.leaf (sunMask% ["8z15856/"])))) (.node (.node (.leaf (sunMask%
    ["4z2987/"])) (.leaf (sunMask% ["1z14734/"]))) (.node (.leaf (sunMask% ["8z2725/2z13089/"]))
    (.leaf (sunMask% ["2z3150/"]))))) (.node (.node (.node (.leaf (sunMask% ["4z162/"])) (.leaf
    (sunMask% ["1z5181/"]))) (.node (.leaf (sunMask% ["1z5181/"])) (.leaf 0x0))) (.node (.node
    (.leaf (sunMask% ["2z4421/8z3955/"])) (.leaf (sunMask% ["1z5181/"]))) (.node (.leaf (sunMask%
    ["4z1901/4z6401/1z5181/"])) (.leaf (sunMask% ["4z11583/"])))))) (.node (.node (.node (.node
    (.leaf (sunMask% ["4z13930/"])) (.leaf (sunMask% ["8z2457/"]))) (.node (.leaf 0x0) (.leaf
    0x0))) (.node (.node (.leaf (sunMask% ["8z10923/"])) (.leaf (sunMask%
    ["2z1174/8z3253/8z70/8z96/2z4575/2z1548/1z666/8z4034/"]))) (.node (.leaf (sunMask%
    ["4z659/8z10923/"])) (.leaf (sunMask% ["8z2664/4z659/8z4062/8z6860/"]))))) (.node (.node
    (.node (.leaf (sunMask% ["4z2146/2z13790/"])) (.leaf (sunMask% ["4z3145/"]))) (.node (.leaf
    (sunMask% ["1z7389/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["8z9231/"])) (.leaf
    (sunMask% ["2z15423/"]))) (.node (.leaf (sunMask% ["1z2979/8z13302/"])) (.leaf (sunMask%
    ["8z6860/"])))))))) (.node (.node (.node (.node (.node (.node (.leaf (sunMask% ["8z2913/"]))
    (.leaf (sunMask% ["1z7099/"]))) (.node (.leaf (sunMask% ["8z1751/8z2913/"])) (.leaf 0x0)))
    (.node (.node (.leaf (sunMask% ["4z583/8z11375/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["2z2261/8z4665/"])) (.leaf 0x0)))) (.node (.node (.node (.leaf (sunMask% ["1z15699/"]))
    (.leaf (sunMask% ["1z15699/"]))) (.node (.leaf (sunMask% ["1z14589/"])) (.leaf (sunMask%
    ["1z14589/"])))) (.node (.node (.leaf (sunMask% ["4z9045/8z2913/"])) (.leaf 0x0)) (.node
    (.leaf (sunMask% ["8z2913/"])) (.leaf (sunMask% ["4z9810/"])))))) (.node (.node (.node (.node
    (.leaf (sunMask% ["4z15490/"])) (.leaf (sunMask% ["1z7099/"]))) (.node (.leaf (sunMask%
    ["1z8297/2z6291/"])) (.leaf (sunMask% ["1z14589/"])))) (.node (.node (.leaf (sunMask%
    ["1z6943/8z8755/"])) (.leaf (sunMask% ["1z15699/"]))) (.node (.leaf (sunMask% ["8z13566/"]))
    (.leaf (sunMask% ["4z9810/"]))))) (.node (.node (.node (.leaf (sunMask% ["1z729/"])) (.leaf
    (sunMask% ["2z7682/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["2z1964/"])))) (.node (.node
    (.leaf (sunMask% ["4z8417/8z4328/"])) (.leaf (sunMask% ["4z12746/"]))) (.node (.leaf
    (sunMask% ["4z5612/4z7133/"])) (.leaf (sunMask% ["4z12746/"]))))))) (.node (.node (.node
    (.node (.node (.leaf (sunMask% ["4z11627/"])) (.leaf (sunMask% ["4z1172/"]))) (.node (.leaf
    (sunMask% ["4z14258/"])) (.leaf (sunMask% ["4z12546/4z1711/"])))) (.node (.node (.leaf
    (sunMask% ["4z10897/1z729/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z9333/"])) (.leaf
    (sunMask% ["8z7038/"]))))) (.node (.node (.node (.leaf (sunMask% ["2z15629/"])) (.leaf
    (sunMask% ["4z1172/"]))) (.node (.leaf (sunMask% ["2z12539/2z3089/"])) (.leaf (sunMask%
    ["4z14518/"])))) (.node (.node (.leaf (sunMask% ["2z10380/4z5248/"])) (.leaf (sunMask%
    ["2z2407/2z25/4z5248/"]))) (.node (.leaf (sunMask% ["2z1370/4z9009/4z5248/"])) (.leaf
    (sunMask% ["4z9009/4z5248/"])))))) (.node (.node (.node (.node (.leaf (sunMask% ["4z8000/"]))
    (.leaf 0x0)) (.node (.leaf (sunMask% ["4z5819/"])) (.leaf (sunMask% ["2z9314/4z5819/"]))))
    (.node (.node (.leaf (sunMask% ["8z15390/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["2z5248/"])) (.leaf (sunMask% ["2z3014/8z7030/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["1z3740/"])) (.leaf (sunMask% ["8z1784/"]))) (.node (.leaf (sunMask% ["8z638/8z1145/"]))
    (.leaf (sunMask% ["4z11909/1z3740/"])))) (.node (.node (.leaf (sunMask%
    ["2z4104/2z272/1z2650/4z1694/2z125/8z2905/4z3273/"])) (.leaf (sunMask% ["2z6305/"]))) (.node
    (.leaf (sunMask% ["2z485/4z5819/"])) (.leaf (sunMask%
    ["1z605/2z3739/2z485/4z5819/"])))))))))) (.node (.node (.node (.node (.node (.node (.node
    (.node (.leaf (sunMask% ["1z3740/"])) (.leaf (sunMask% ["8z4632/8z1784/"]))) (.node (.leaf
    (sunMask% ["8z1784/"])) (.leaf (sunMask% ["1z3740/"])))) (.node (.node (.leaf (sunMask%
    ["1z11536/"])) (.leaf (sunMask% ["2z8997/"]))) (.node (.leaf (sunMask% ["2z8991/8z1145/"]))
    (.leaf (sunMask% ["8z1717/2z5312/"]))))) (.node (.node (.node (.leaf (sunMask% ["2z11755/"]))
    (.leaf 0x0)) (.node (.leaf (sunMask% ["4z11249/"])) (.leaf (sunMask% ["2z6625/4z5129/"]))))
    (.node (.node (.leaf (sunMask% ["8z8715/"])) (.leaf (sunMask% ["2z7018/"]))) (.node (.leaf
    0x0) (.leaf (sunMask% ["8z5318/4z3396/"])))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf
    0x0)) (.node (.leaf (sunMask% ["8z262/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["1z362/"]))) (.node (.leaf 0x0) (.leaf 0x0)))) (.node (.node (.node (.leaf
    (sunMask% ["8z8715/"])) (.leaf (sunMask% ["4z8885/2z3993/"]))) (.node (.leaf (sunMask%
    ["4z12879/"])) (.leaf (sunMask% ["8z8715/"])))) (.node (.node (.leaf (sunMask% ["2z11755/"]))
    (.leaf (sunMask% ["4z12879/"]))) (.node (.leaf (sunMask% ["4z5500/1z7378/"])) (.leaf
    (sunMask% ["2z11755/"]))))))) (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune3
