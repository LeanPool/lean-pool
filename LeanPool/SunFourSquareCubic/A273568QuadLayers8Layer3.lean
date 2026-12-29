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

/-- Four-prime pruning layer `L3` for the quad layers8layer3 case. -/
noncomputable def L3 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (sunMask% ["2z991/"]))
    (.leaf (sunMask% ["1z978/20002z2170/2z20081/2z892/2z991/"]))) (.node (.leaf (sunMask%
    ["2z11144/2z892/2z991/"])) (.leaf (sunMask% ["2z892/2z991/"])))) (.node (.node (.leaf 0x0)
    (.leaf 0x0)) (.node (.leaf (sunMask% ["4z6085/4z1478/"])) (.leaf (sunMask%
    ["8z2904/2z5219/2z11550/4z1478/"]))))) (.node (.node (.node (.leaf (sunMask%
    ["2z5292/8z9170/4z8893/2z941/"])) (.leaf (sunMask% ["4z10991/2z941/"]))) (.node (.leaf 0x0)
    (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["2z229/2z991/"])) (.leaf (sunMask%
    ["4z8613/2z229/2z991/"]))) (.node (.leaf (sunMask%
    ["1z1087/4z1956/10001z16390/2z229/2z991/"])) (.leaf (sunMask% ["2z991/"])))))) (.node (.node
    (.node (.node (.leaf (sunMask% ["8z25299/2z941/"])) (.leaf (sunMask%
    ["8z14307/4z10991/2z941/"]))) (.node (.leaf (sunMask% ["2z8250/4z6085/4z1478/"])) (.leaf
    (sunMask% ["2z14336/4z1478/"])))) (.node (.node (.leaf (sunMask% ["8z26241/"])) (.leaf
    (sunMask% ["8z13436/2z12804/"]))) (.node (.leaf (sunMask% ["2z3010/2z12804/"])) (.leaf
    (sunMask% ["2z15815/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z8708/"])))
    (.node (.leaf (sunMask% ["2z868/"])) (.leaf (sunMask% ["1z5546/8z1945/2z8724/1z8708/"]))))
    (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z27287/"]))) (.node (.leaf (sunMask%
    ["4z28497/"])) (.leaf (sunMask% ["4z11063/2z653/8z16746/2z32/"]))))))) (.node (.node (.node
    (.node (.node (.leaf (sunMask% ["8z637/4z8727/1z11186/1z2964/"])) (.leaf (sunMask%
    ["1z14151/"]))) (.node (.leaf (sunMask% ["4z22612/"])) (.leaf 0x0))) (.node (.node (.leaf
    (sunMask% ["4z219/2z1957/8z10245/4z10455/"])) (.leaf (sunMask% ["2z2065/"]))) (.node (.leaf
    (sunMask% ["4z10455/"])) (.leaf 0x0)))) (.node (.node (.node (.leaf (sunMask%
    ["4z14351/4z10455/"])) (.leaf (sunMask% ["1z8708/"]))) (.node (.leaf (sunMask% ["4z10455/"]))
    (.leaf (sunMask% ["4z16098/1z8708/"])))) (.node (.node (.leaf (sunMask% ["1z11858/4z2292/"]))
    (.leaf (sunMask% ["1z14151/"]))) (.node (.leaf (sunMask% ["4z28497/"])) (.leaf (sunMask%
    ["4z26204/4z2292/"])))))) (.node (.node (.node (.node (.leaf (sunMask% ["4z26295/"])) (.leaf
    (sunMask% ["4z25989/4z305/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z11145/1z5204/1z42/8z9901/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z1649/"])))
    (.node (.leaf 0x0) (.leaf (sunMask% ["2z29402/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["4z1848/8z8916/2000000002z3251/2z13936/8z1649/"]))) (.node (.leaf 0x0) (.leaf
    (sunMask% ["2z4251/1z5867/2z434/21z16963/2z1882/"])))) (.node (.node (.leaf 0x0) (.leaf
    (sunMask% ["8z594/8z71/4z3740/1z12254/"]))) (.node (.leaf (sunMask% ["1z12254/"])) (.leaf
    (sunMask% ["1z8134/1z12254/"])))))))) (.node (.node (.node (.node (.node (.node (.leaf 0x0)
    (.leaf 0x0)) (.node (.leaf (sunMask% ["2z1483/"])) (.leaf (sunMask% ["1z25150/"])))) (.node
    (.node (.leaf (sunMask% ["2z22678/"])) (.leaf (sunMask% ["2z15586/"]))) (.node (.leaf 0x0)
    (.leaf 0x0)))) (.node (.node (.node (.leaf (sunMask% ["2z9419/"])) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["8z7953/"])) (.leaf (sunMask% ["2z4377/2z5041/"])))) (.node (.node (.leaf
    (sunMask% ["2z5074/1z4344/"])) (.leaf (sunMask% ["2z13151/8z184/1z4344/"]))) (.node (.leaf
    0x0) (.leaf (sunMask% ["2z9419/"])))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["2z996/8z20670/4z4141/"])) (.leaf (sunMask% ["2z17681/"]))) (.node (.leaf (sunMask%
    ["4z5497/1z9089/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["1z1816/2z2527/"])) (.leaf
    (sunMask% ["2z21464/1z1816/2z2527/"]))) (.node (.leaf (sunMask% ["1z21634/"])) (.leaf
    (sunMask% ["2z2513/2z2527/"]))))) (.node (.node (.node (.leaf 0x0) (.leaf
    0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.node (.leaf 0x0) (.leaf (sunMask% ["1z6592/"])))) (.node (.node (.leaf (sunMask%
    ["4z4141/"])) (.leaf (sunMask% ["8z7551/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z6592/"]))))))) (.node (.node (.node (.node (.node (.leaf (sunMask% ["1z6125/"])) (.leaf
    (sunMask% ["4z6810/"]))) (.node (.leaf (sunMask% ["1z326/8z10765/4z11166/"])) (.leaf
    (sunMask% ["4z9102/2z753/2z5808/2z12130/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z6297/4z10869/1z8664/"]))) (.node (.leaf (sunMask% ["1z6297/4z19534/"])) (.leaf 0x0))))
    (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z20221/"]))) (.node (.leaf 0x0) (.leaf
    (sunMask% ["1z3078/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z3850/8z3389/8z12293/"]))) (.node (.leaf (sunMask% ["4z19534/"])) (.leaf (sunMask%
    ["4z28103/"])))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0)
    (.leaf (sunMask% ["4z28103/"])))) (.node (.node (.leaf (sunMask% ["4z18422/1z9373/"])) (.leaf
    (sunMask% ["8z12293/"]))) (.node (.leaf (sunMask% ["1z17753/8z4621/1z3456/"])) (.leaf
    (sunMask% ["1z3078/"]))))) (.node (.node (.node (.leaf (sunMask% ["1z8382/"])) (.leaf
    (sunMask% ["1z15958/"]))) (.node (.leaf (sunMask% ["4z6754/"])) (.leaf (sunMask%
    ["1z21039/4z6754/"])))) (.node (.node (.leaf (sunMask% ["1z8382/"])) (.leaf (sunMask%
    ["4z17949/"]))) (.node (.leaf (sunMask% ["2z10315/"])) (.leaf (sunMask%
    ["1z9844/4z17949/"]))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf
    (sunMask% ["1z5339/4z1329/2z87/"])) (.leaf (sunMask% ["1z8073/1z1113/4z17949/"]))) (.node
    (.leaf (sunMask% ["2z1853/"])) (.leaf (sunMask% ["4z5100/4z16095/2z1853/"])))) (.node (.node
    (.leaf (sunMask% ["2z7018/2z1421/8z16531/"])) (.leaf (sunMask% ["8z29690/"]))) (.node (.leaf
    (sunMask% ["1z18497/4z3986/1z2767/"])) (.leaf (sunMask% ["8z10996/1z11938/4z6754/"])))))
    (.node (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z19063/"]))) (.node (.leaf 0x0) (.leaf
    0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z25252/"])) (.leaf
    0x0))))) (.node (.node (.node (.node (.leaf (sunMask% ["8z19763/4z7158/"])) (.leaf (sunMask%
    ["8z27892/"]))) (.node (.leaf (sunMask% ["2z26190/"])) (.leaf (sunMask% ["4z7158/"]))))
    (.node (.node (.leaf 0x0) (.leaf (sunMask% ["1z23281/"]))) (.node (.leaf 0x0) (.leaf
    (sunMask% ["1z23281/"]))))) (.node (.node (.node (.leaf (sunMask% ["2z7992/"])) (.leaf 0x0))
    (.node (.leaf (sunMask% ["2z26190/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask%
    ["2z7992/"])) (.leaf (sunMask% ["2z12995/"]))) (.node (.leaf (sunMask% ["2z10529/8z2465/"]))
    (.leaf (sunMask% ["2z17379/"]))))))) (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["2z13836/4z3223/1z3934/"])) (.leaf (sunMask% ["4z13692/"]))) (.node (.leaf 0x0) (.leaf
    (sunMask% ["2z10220/4z7158/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["8z14896/2z12995/"]))) (.node (.leaf (sunMask% ["4z1063/2z3138/2z12995/"])) (.leaf (sunMask%
    ["4z20876/"]))))) (.node (.node (.node (.leaf (sunMask% ["1z29122/2z402/"])) (.leaf (sunMask%
    ["4z6477/"]))) (.node (.leaf (sunMask% ["8z13604/4z6184/"])) (.leaf (sunMask%
    ["2z5098/2z4446/4z2403/1z3780/"])))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z2750/"]))) (.node (.leaf (sunMask% ["8z5909/4z3433/4z2750/"])) (.leaf (sunMask%
    ["4z6184/"])))))) (.node (.node (.node (.node (.leaf (sunMask% ["8z13304/1z2422/2z10906/"]))
    (.leaf (sunMask% ["8z15727/2z2574/4z2610/2z335/4z5384/"]))) (.node (.leaf (sunMask%
    ["8z13304/1z2422/2z10906/"])) (.leaf (sunMask% ["8z26634/"])))) (.node (.node (.leaf
    (sunMask% ["8z14714/2z11919/"])) (.leaf (sunMask% ["8z2401/1z17754/4z6074/2z402/"]))) (.node
    (.leaf (sunMask% ["8z26634/"])) (.leaf (sunMask% ["8z20091/8z6542/"]))))) (.node (.node
    (.node (.leaf 0x0) (.leaf (sunMask% ["1z11193/"]))) (.node (.leaf (sunMask% ["1z26529/"]))
    (.leaf (sunMask% ["2z13170/1z2559/"])))) (.node (.node (.leaf (sunMask% ["4z14995/"])) (.leaf
    (sunMask% ["1z21481/4z2750/"]))) (.node (.leaf (sunMask% ["1z7737/1z10578/4z2750/"])) (.leaf
    0x0))))))) (.node (.node (.node (.node (.node (.node (.leaf (sunMask% ["8z11178/"])) (.leaf
    (sunMask% ["2z4815/"]))) (.node (.leaf (sunMask% ["8z4546/2z116/4z6514/"])) (.leaf 0x0)))
    (.node (.node (.leaf (sunMask% ["8z8440/4z6625/4z5871/1z3526/"])) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["2z14383/4z514/4z2883/4z6514/"])) (.leaf 0x0)))) (.node (.node (.node (.leaf
    (sunMask% ["2z28259/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["2z28259/"])) (.leaf 0x0)))
    (.node (.node (.leaf (sunMask% ["8z2182/8z11103/8z11178/"])) (.leaf 0x0)) (.node (.leaf
    (sunMask% ["8z11178/"])) (.leaf (sunMask% ["4z9810/"])))))) (.node (.node (.node (.node
    (.leaf (sunMask% ["8z15108/8z13757/"])) (.leaf (sunMask% ["2z4815/"]))) (.node (.leaf
    (sunMask% ["4z9913/"])) (.leaf 0x0))) (.node (.node (.leaf (sunMask% ["4z16024/"])) (.leaf
    0x0)) (.node (.leaf (sunMask% ["4z23061/2z4649/"])) (.leaf (sunMask% ["4z9810/"]))))) (.node
    (.node (.node (.leaf 0x0) (.leaf (sunMask% ["8z1374/"]))) (.node (.leaf (sunMask%
    ["2z16399/1z11697/"])) (.leaf (sunMask% ["4z8916/1z1638/"])))) (.node (.node (.leaf (sunMask%
    ["4z8065/8z7298/1z6208/"])) (.leaf (sunMask% ["8z4400/2z30/8z2866/1z6208/"]))) (.node (.leaf
    (sunMask% ["4z3968/4z8065/8z13507/"])) (.leaf (sunMask% ["1z358/1z569/88z20/4z13486/"])))))))
    (.node (.node (.node (.node (.node (.leaf (sunMask% ["8z19348/"])) (.leaf (sunMask%
    ["1z27490/"]))) (.node (.leaf (sunMask% ["4z15938/"])) (.leaf (sunMask%
    ["4z9290/2z6647/"])))) (.node (.node (.leaf (sunMask% ["8z19348/"])) (.leaf 0x0)) (.node
    (.leaf (sunMask% ["2z23144/"])) (.leaf (sunMask% ["1z6495/"]))))) (.node (.node (.node (.leaf
    0x0) (.leaf (sunMask% ["1z21281/1z6208/"]))) (.node (.leaf (sunMask% ["1z11697/"])) (.leaf
    (sunMask% ["8z13359/4z14518/"])))) (.node (.node (.leaf (sunMask% ["4z13014/4z8558/"]))
    (.leaf (sunMask% ["8z1374/"]))) (.node (.leaf (sunMask% ["4z5634/4z7379/4z8558/"])) (.leaf
    (sunMask% ["4z7379/4z8558/"])))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["8z10333/2z18872/"])) (.leaf (sunMask% ["2z14852/4z4019/"]))) (.node (.leaf (sunMask%
    ["4z4019/"])) (.leaf (sunMask% ["4z4361/4z9100/4z1975/"])))) (.node (.node (.leaf (sunMask%
    ["2z10388/"])) (.leaf 0x0)) (.node (.leaf (sunMask% ["1z11670/8z15871/"])) (.leaf (sunMask%
    ["1z17797/"]))))) (.node (.node (.node (.leaf (sunMask% ["2z18872/"])) (.leaf (sunMask%
    ["2z13389/2z5482/"]))) (.node (.leaf (sunMask% ["2z10731/4z5593/2z5482/"])) (.leaf 0x0)))
    (.node (.node (.leaf (sunMask% ["8z10083/2z4995/1z6571/4z5325/4z2228/"])) (.leaf (sunMask%
    ["8z21126/4z2228/"]))) (.node (.leaf (sunMask% ["4z2228/"])) (.leaf (sunMask%
    ["4z2228/"])))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf
    (sunMask% ["2z19122/"])) (.leaf (sunMask% ["1z8643/2z3331/2z954/1z1195/"]))) (.node (.leaf
    (sunMask% ["2z5482/"])) (.leaf (sunMask% ["1z18856/"])))) (.node (.node (.leaf (sunMask%
    ["2z1857/4z9855/1z8803/4z2228/"])) (.leaf (sunMask% ["8z8021/2z11519/8z3078/4z2228/"])))
    (.node (.leaf (sunMask% ["6z5936/8z3643/4z4240/2z5757/4z2228/"])) (.leaf (sunMask%
    ["1z5569/4z9895/2z102/4z2228/"]))))) (.node (.node (.node (.leaf (sunMask% ["4z17271/"]))
    (.leaf (sunMask% ["4z12631/4z17271/"]))) (.node (.leaf 0x0) (.leaf (sunMask%
    ["4z7155/1z5475/4z17271/"])))) (.node (.node (.leaf (sunMask% ["2z13888/"])) (.leaf 0x0))
    (.node (.leaf (sunMask% ["2z13680/1z207/"])) (.leaf (sunMask% ["2z12122/2z1557/1z207/"]))))))
    (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf (sunMask%
    ["8z107/1z3806/8z1567/"])) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf (sunMask%
    ["1z217/4z12070/2z14608/"]))) (.node (.leaf 0x0) (.leaf 0x0)))) (.node (.node (.node (.leaf
    (sunMask% ["2z18625/"])) (.leaf (sunMask% ["4z12455/1z14848/2z2598/"]))) (.node (.leaf
    (sunMask% ["1z17447/"])) (.leaf (sunMask% ["8z18709/"])))) (.node (.node (.leaf (sunMask%
    ["8z22986/"])) (.leaf (sunMask% ["1z17447/"]))) (.node (.leaf (sunMask%
    ["4z12126/1z17239/1z207/"])) (.leaf (sunMask% ["8z18709/"]))))))) (.leaf 0)) (.leaf 0))
    (.leaf 0)))

end Sun273568.Quad.Prune8
