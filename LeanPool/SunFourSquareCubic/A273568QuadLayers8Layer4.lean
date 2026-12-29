/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Layers8 -/

@[expose] public section

namespace Sun273568.Quad.Prune8
open Sun273568.Quad Sun273568.Quad.Lite

/-- Four-prime pruning layer `L4` for the quad layers8layer4 case. -/
noncomputable def L4 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (sunMask% ["2z991/"]))
    (.leaf (sunMask% ["2z22256/2z892/2z991/"]))) (.node (.leaf (sunMask% ["2z892/2z991/"]))
    (.leaf (sunMask% ["2z892/2z991/"])))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["4z1478/"])) (.leaf (sunMask% ["8z19675/4z1478/"]))))) (.node (.node (.node (.leaf
    (sunMask% ["8z18064/2z941/"])) (.leaf (sunMask% ["2z941/"]))) (.node (.leaf 0x0) (.leaf
    0x0))) (.node (.node (.leaf (sunMask% ["2z229/2z991/"])) (.leaf (sunMask% ["2z229/2z991/"])))
    (.node (.leaf (sunMask% ["1z16394/2z229/2z991/"])) (.leaf (sunMask% ["2z991/"])))))) (.node
    (.node (.node (.node (.leaf (sunMask% ["8z25299/2z941/"])) (.leaf (sunMask%
    ["8z25299/2z941/"]))) (.node (.leaf (sunMask% ["2z14336/4z1478/"])) (.leaf (sunMask%
    ["2z14336/4z1478/"])))) (.node (.node (.leaf (sunMask% ["8z26241/"])) (.leaf (sunMask%
    ["8z13436/2z12804/"]))) (.node (.leaf (sunMask% ["2z3010/2z12804/"])) (.leaf (sunMask%
    ["2z15815/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z8708/"]))) (.node
    (.leaf (sunMask% ["2z868/"])) (.leaf (sunMask% ["2z8724/1z8708/"])))) (.node (.node (.leaf
    0x0) (.leaf (sunMask% ["1z27287/"]))) (.node (.leaf (sunMask% ["4z28497/"])) (.leaf (sunMask%
    ["4z11063/2z17433/"]))))))) (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["4z8727/1z14151/"])) (.leaf (sunMask% ["1z14151/"]))) (.node (.leaf (sunMask% ["4z22612/"]))
    (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["4z12423/4z10455/"])) (.leaf (sunMask%
    ["2z2065/"]))) (.node (.leaf (sunMask% ["4z10455/"])) (.leaf 0x0)))) (.node (.node (.node
    (.leaf (sunMask% ["4z14351/4z10455/"])) (.leaf (sunMask% ["1z8708/"]))) (.node (.leaf
    (sunMask% ["4z10455/"])) (.leaf (sunMask% ["4z16098/1z8708/"])))) (.node (.node (.leaf
    (sunMask% ["1z11858/4z2292/"])) (.leaf (sunMask% ["1z14151/"]))) (.node (.leaf (sunMask%
    ["4z28497/"])) (.leaf (sunMask% ["4z26204/4z2292/"])))))) (.node (.node (.node (.node (.leaf
    (sunMask% ["4z26295/"])) (.leaf (sunMask% ["4z26295/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z16393/8z9901/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z1649/"]))) (.node
    (.leaf 0x0) (.leaf (sunMask% ["2z29402/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["2z3260/2z13936/8z1649/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["2z4251/1z6302/2z18847/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z3740/1z12254/"]))) (.node (.leaf (sunMask% ["1z12254/"])) (.leaf (sunMask%
    ["1z12254/"])))))))) (.node (.node (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0))
    (.node (.leaf (sunMask% ["2z1483/"])) (.leaf (sunMask% ["1z25150/"])))) (.node (.node (.leaf
    (sunMask% ["2z22678/"])) (.leaf (sunMask% ["2z15586/"]))) (.node (.leaf 0x0) (.leaf 0x0))))
    (.node (.node (.node (.leaf (sunMask% ["2z9419/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["8z7953/"])) (.leaf (sunMask% ["2z4377/2z5041/"])))) (.node (.node (.leaf (sunMask%
    ["2z5074/1z4344/"])) (.leaf (sunMask% ["2z13336/1z4344/"]))) (.node (.leaf 0x0) (.leaf
    (sunMask% ["2z9419/"])))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["8z20670/4z4141/"])) (.leaf (sunMask% ["2z17681/"]))) (.node (.leaf 0x0) (.leaf 0x0)))
    (.node (.node (.leaf (sunMask% ["1z1816/2z2527/"])) (.leaf (sunMask% ["1z1816/2z2527/"])))
    (.node (.leaf 0x0) (.leaf (sunMask% ["2z2513/2z2527/"]))))) (.node (.node (.node (.leaf 0x0)
    (.leaf
    0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.node (.leaf 0x0) (.leaf (sunMask% ["1z6592/"])))) (.node (.node (.leaf (sunMask%
    ["4z4141/"])) (.leaf (sunMask% ["8z7551/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z6592/"]))))))) (.node (.node (.node (.node (.node (.leaf (sunMask% ["1z6125/"])) (.leaf
    (sunMask% ["4z6810/"]))) (.node (.leaf (sunMask% ["1z326/8z21932/"])) (.leaf (sunMask%
    ["2z12130/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z6297/4z10869/1z8664/"])))
    (.node (.leaf (sunMask% ["4z19534/"])) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["8z20221/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["1z3078/"])))) (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["4z7240/8z12293/"]))) (.node (.leaf (sunMask% ["4z19534/"]))
    (.leaf (sunMask% ["4z28103/"])))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0))
    (.node (.leaf 0x0) (.leaf (sunMask% ["4z28103/"])))) (.node (.node (.leaf (sunMask%
    ["1z9373/"])) (.leaf (sunMask% ["8z12293/"]))) (.node (.leaf (sunMask% ["1z22375/1z3456/"]))
    (.leaf (sunMask% ["1z3078/"]))))) (.node (.node (.node (.leaf (sunMask% ["1z8382/"])) (.leaf
    (sunMask% ["1z15958/"]))) (.node (.leaf (sunMask% ["4z6754/"])) (.leaf (sunMask%
    ["1z21039/4z6754/"])))) (.node (.node (.leaf (sunMask% ["1z8382/"])) (.leaf (sunMask%
    ["4z17949/"]))) (.node (.leaf (sunMask% ["2z10315/"])) (.leaf (sunMask%
    ["1z9844/4z17949/"]))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
    (sunMask% ["1z5339/4z1329/2z87/"])) (.leaf (sunMask% ["1z1113/4z17949/"]))) (.node (.leaf
    (sunMask% ["2z1853/"])) (.leaf (sunMask% ["4z16095/2z1853/"])))) (.node (.node (.leaf
    (sunMask% ["2z7018/2z1421/8z16531/"])) (.leaf (sunMask% ["8z29690/"]))) (.node (.leaf
    (sunMask% ["1z18497/4z6754/"])) (.leaf (sunMask% ["8z22935/4z6754/"]))))) (.node (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["1z19063/"]))) (.node (.leaf 0x0) (.leaf 0x0))) (.node
    (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z25252/"])) (.leaf 0x0))))) (.node
    (.node (.node (.node (.leaf (sunMask% ["8z19763/4z7158/"])) (.leaf (sunMask% ["8z27892/"])))
    (.node (.leaf (sunMask% ["2z26190/"])) (.leaf (sunMask% ["4z7158/"])))) (.node (.node (.leaf
    0x0) (.leaf (sunMask% ["1z23281/"]))) (.node (.leaf 0x0) (.leaf (sunMask% ["1z23281/"])))))
    (.node (.node (.node (.leaf (sunMask% ["2z7992/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["2z26190/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["2z7992/"])) (.leaf (sunMask%
    ["2z12995/"]))) (.node (.leaf (sunMask% ["2z10529/8z2465/"])) (.leaf (sunMask%
    ["2z17379/"]))))))) (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["2z13836/4z3223/1z3934/"])) (.leaf (sunMask% ["4z13692/"]))) (.node (.leaf 0x0) (.leaf
    (sunMask% ["2z10220/4z7158/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z14896/2z12995/"]))) (.node (.leaf (sunMask% ["4z1063/2z3138/2z12995/"])) (.leaf (sunMask%
    ["4z20876/"]))))) (.node (.node (.node (.leaf (sunMask% ["1z29525/"])) (.leaf (sunMask%
    ["4z6477/"]))) (.node (.leaf (sunMask% ["4z6184/"])) (.leaf (sunMask% ["2z9545/4z6184/"]))))
    (.node (.node (.leaf 0x0) (.leaf (sunMask% ["4z2750/"]))) (.node (.leaf (sunMask%
    ["8z5909/4z3433/4z2750/"])) (.leaf (sunMask% ["4z6184/"])))))) (.node (.node (.node (.node
    (.leaf (sunMask% ["8z15727/2z10906/"])) (.leaf (sunMask% ["8z15727/2z5185/2z5720/"]))) (.node
    (.leaf (sunMask% ["8z15727/2z10906/"])) (.leaf (sunMask% ["8z26634/"])))) (.node (.node
    (.leaf (sunMask% ["8z14714/2z11919/"])) (.leaf (sunMask% ["8z2401/1z17754/4z6477/"]))) (.node
    (.leaf (sunMask% ["8z26634/"])) (.leaf (sunMask% ["8z26634/"]))))) (.node (.node (.node
    (.leaf 0x0) (.leaf (sunMask% ["1z11193/"]))) (.node (.leaf (sunMask% ["1z26529/"])) (.leaf
    (sunMask% ["2z13170/1z2559/"])))) (.node (.node (.leaf (sunMask% ["4z14995/"])) (.leaf
    (sunMask% ["1z21481/4z2750/"]))) (.node (.leaf (sunMask% ["1z18316/4z2750/"])) (.leaf
    0x0))))))) (.node (.node (.node (.node (.node (.node (.leaf (sunMask% ["8z11178/"])) (.leaf
    (sunMask% ["2z4815/"]))) (.node (.leaf (sunMask% ["8z4663/4z6514/"])) (.leaf 0x0))) (.node
    (.node (.leaf (sunMask% ["8z8440/4z6625/4z9398/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["4z514/4z2883/4z6514/"])) (.leaf 0x0)))) (.node (.node (.node (.leaf (sunMask%
    ["2z28259/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["2z28259/"])) (.leaf 0x0))) (.node
    (.node (.leaf (sunMask% ["8z13286/8z11178/"])) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["8z11178/"])) (.leaf (sunMask% ["4z9810/"])))))) (.node (.node (.node (.node (.leaf
    (sunMask% ["8z28866/"])) (.leaf (sunMask% ["2z4815/"]))) (.node (.leaf (sunMask%
    ["4z9913/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["4z16024/"])) (.leaf 0x0)) (.node
    (.leaf (sunMask% ["2z4649/"])) (.leaf (sunMask% ["4z9810/"]))))) (.node (.node (.node (.leaf
    0x0) (.leaf (sunMask% ["8z1374/"]))) (.node (.leaf (sunMask% ["2z16399/1z11697/"])) (.leaf
    0x0))) (.node (.node (.leaf (sunMask% ["4z8065/8z13507/"])) (.leaf (sunMask% ["8z13507/"])))
    (.node (.leaf (sunMask% ["4z3968/4z8065/8z13507/"])) (.leaf (sunMask% ["8z13507/"])))))))
    (.node (.node (.node (.node (.node (.leaf (sunMask% ["8z19348/"])) (.leaf (sunMask%
    ["1z27490/"]))) (.node (.leaf (sunMask% ["4z15938/"])) (.leaf (sunMask%
    ["4z9290/2z6647/"])))) (.node (.node (.leaf (sunMask% ["8z19348/"])) (.leaf 0x0)) (.node
    (.leaf (sunMask% ["2z23144/"])) (.leaf (sunMask% ["1z6495/"]))))) (.node (.node (.node (.leaf
    0x0) (.leaf (sunMask% ["1z27490/"]))) (.node (.leaf (sunMask% ["1z11697/"])) (.leaf (sunMask%
    ["4z14518/"])))) (.node (.node (.leaf (sunMask% ["4z13014/4z8558/"])) (.leaf (sunMask%
    ["8z1374/"]))) (.node (.leaf (sunMask% ["4z5634/4z7379/4z8558/"])) (.leaf (sunMask%
    ["4z7379/4z8558/"])))))) (.node (.node (.node (.node (.leaf (sunMask% ["8z10333/2z18872/"]))
    (.leaf (sunMask% ["2z14852/4z4019/"]))) (.node (.leaf (sunMask% ["4z4019/"])) (.leaf
    (sunMask% ["4z13462/4z1975/"])))) (.node (.node (.leaf (sunMask% ["2z10388/"])) (.leaf 0x0))
    (.node (.leaf (sunMask% ["1z27542/"])) (.leaf (sunMask% ["1z17797/"]))))) (.node (.node
    (.node (.leaf (sunMask% ["2z18872/"])) (.leaf (sunMask% ["2z13389/2z5482/"]))) (.node (.leaf
    (sunMask% ["2z10731/4z5593/2z5482/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["8z10083/2z4995/1z11897/4z2228/"])) (.leaf (sunMask% ["8z21126/4z2228/"]))) (.node (.leaf
    (sunMask% ["4z2228/"])) (.leaf (sunMask% ["4z2228/"])))))))))) (.node (.node (.node (.node
    (.node (.node (.node (.node (.leaf (sunMask% ["2z19122/"])) (.leaf (sunMask% ["2z5482/"])))
    (.node (.leaf (sunMask% ["2z5482/"])) (.leaf (sunMask% ["1z18856/"])))) (.node (.node (.leaf
    (sunMask% ["4z9855/1z8803/4z2228/"])) (.leaf (sunMask% ["2z11519/8z3078/4z2228/"]))) (.node
    (.leaf (sunMask% ["2z9580/4z9998/4z2228/"])) (.leaf (sunMask% ["1z5569/4z9998/4z2228/"])))))
    (.node (.node (.node (.leaf (sunMask% ["4z17271/"])) (.leaf (sunMask% ["4z17271/"]))) (.node
    (.leaf 0x0) (.leaf (sunMask% ["1z5475/4z17271/"])))) (.node (.node (.leaf (sunMask%
    ["2z13888/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["2z13888/"])) (.leaf (sunMask%
    ["2z12122/2z1765/"])))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["8z1567/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z26897/"]))) (.node (.leaf 0x0) (.leaf 0x0)))) (.node (.node (.node (.leaf (sunMask%
    ["2z18625/"])) (.leaf (sunMask% ["1z17447/"]))) (.node (.leaf (sunMask% ["1z17447/"])) (.leaf
    (sunMask% ["8z18709/"])))) (.node (.node (.leaf (sunMask% ["8z22986/"])) (.leaf (sunMask%
    ["1z17447/"]))) (.node (.leaf (sunMask% ["1z17447/"])) (.leaf (sunMask% ["8z18709/"])))))))
    (.leaf 0)) (.leaf 0)) (.leaf 0)))

end Sun273568.Quad.Prune8
