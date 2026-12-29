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

/-- Four-prime pruning layer `L1` for the quad layers3layer1 case. -/
noncomputable def L1 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["2z4841/4z6886/4z132/2z3940/"])) (.leaf certificateQuadLayers3Mask288)) (.node (.leaf
    certificateQuadLayers3Mask289) (.leaf certificateQuadLayers3Mask290))) (.node (.node (.leaf
    certificateQuadLayers3Mask291) (.leaf certificateQuadLayers3Mask292)) (.node (.leaf
    certificateQuadLayers3Mask293) (.leaf (sunMask% ["8z2821/4z4143/2z238/2z4632/"]))))) (.node
    (.node (.node (.leaf (sunMask% ["2z2522/2z4757/8z2615/8z3137/"])) (.leaf
    certificateQuadLayers3Mask294)) (.node (.leaf certificateQuadLayers3Mask295) (.leaf
    certificateQuadLayers3Mask296))) (.node (.node (.leaf certificateQuadLayers3Mask297) (.leaf
    certificateQuadLayers3Mask298)) (.node (.leaf certificateQuadLayers3Mask299) (.leaf (sunMask%
    ["2z5418/1z673/8z53/1z10203/"])))))) (.node (.node (.node (.node (.leaf (sunMask%
    ["1z250/2z1748/12z36/8z3905/2z1543/1z36/8z5998/1z2931/"])) (.leaf (sunMask%
    ["8z1519/8z1689/1z840/2z543/4z51/4z421/4z1051/2z10511/"]))) (.node (.leaf (sunMask%
    ["1z1629/2z1908/8z3683/1z4778/2z875/1z23/1z444/1z3287/"])) (.leaf (sunMask%
    ["1z184/8z1345/10008002z8595/4z82/4z1028/2z2462/4z2169/"])))) (.node (.node (.leaf
    certificateQuadLayers3Mask300) (.leaf certificateQuadLayers3Mask301)) (.node (.leaf
    certificateQuadLayers3Mask302) (.leaf certificateQuadLayers3Mask303)))) (.node (.node (.node
    (.leaf certificateQuadLayers3Mask304) (.leaf certificateQuadLayers3Mask305)) (.node (.leaf
    (sunMask% ["2z1978/4z5676/1z1040/4z760/2z4650/1z679/"])) (.leaf
    certificateQuadLayers3Mask306))) (.node (.node (.leaf certificateQuadLayers3Mask307) (.leaf
    (sunMask% ["2z5455/8z946/2z371/2z6043/1z2684/4z799/"]))) (.node (.leaf
    certificateQuadLayers3Mask308) (.leaf certificateQuadLayers3Mask309)))))) (.node (.node
    (.node (.node (.node (.leaf certificateQuadLayers3Mask310) (.leaf
    certificateQuadLayers3Mask311)) (.node (.leaf (sunMask%
    ["8z3527/4z260/4z1132/8z6805/8z1728/4z2521/"])) (.leaf certificateQuadLayers3Mask312)))
    (.node (.node (.leaf certificateQuadLayers3Mask313) (.leaf (sunMask%
    ["8z4169/2z598/2z1848/4z501/1z4266/4z2640/"]))) (.node (.leaf certificateQuadLayers3Mask314)
    (.leaf certificateQuadLayers3Mask315)))) (.node (.node (.node (.leaf
    certificateQuadLayers3Mask316) (.leaf certificateQuadLayers3Mask317)) (.node (.leaf
    certificateQuadLayers3Mask318) (.leaf certificateQuadLayers3Mask319))) (.node (.node (.leaf
    certificateQuadLayers3Mask320) (.leaf certificateQuadLayers3Mask321)) (.node (.leaf
    certificateQuadLayers3Mask322) (.leaf certificateQuadLayers3Mask323))))) (.node (.node (.node
    (.node (.leaf certificateQuadLayers3Mask324) (.leaf certificateQuadLayers3Mask325)) (.node
    (.leaf certificateQuadLayers3Mask326) (.leaf certificateQuadLayers3Mask327))) (.node (.node
    (.leaf certificateQuadLayers3Mask328) (.leaf certificateQuadLayers3Mask329)) (.node (.leaf
    certificateQuadLayers3Mask330) (.leaf certificateQuadLayers3Mask331)))) (.node (.node (.node
    (.leaf certificateQuadLayers3Mask332) (.leaf certificateQuadLayers3Mask333)) (.node (.leaf
    certificateQuadLayers3Mask334) (.leaf certificateQuadLayers3Mask335))) (.node (.node (.leaf
    certificateQuadLayers3Mask336) (.leaf certificateQuadLayers3Mask337)) (.node (.leaf
    certificateQuadLayers3Mask338) (.leaf certificateQuadLayers3Mask339))))))) (.node (.node
    (.node (.node (.node (.node (.leaf certificateQuadLayers3Mask340) (.leaf
    certificateQuadLayers3Mask341)) (.node (.leaf certificateQuadLayers3Mask342) (.leaf
    certificateQuadLayers3Mask343))) (.node (.node (.leaf certificateQuadLayers3Mask344) (.leaf
    certificateQuadLayers3Mask345)) (.node (.leaf certificateQuadLayers3Mask346) (.leaf
    certificateQuadLayers3Mask347)))) (.node (.node (.node (.leaf certificateQuadLayers3Mask348)
    (.leaf certificateQuadLayers3Mask349)) (.node (.leaf (sunMask%
    ["2z2232/1z4532/1z3258/8z3374/2z300/2z776/"])) (.leaf certificateQuadLayers3Mask350))) (.node
    (.node (.leaf (sunMask% ["1z1282/4z8085/1z3196/4z1647/1z1608/"])) (.leaf
    certificateQuadLayers3Mask351)) (.node (.leaf certificateQuadLayers3Mask352) (.leaf (sunMask%
    ["1z117/2z39/8z2304/1z5583/800004z48/8z5864/1z126/8z678/2z1402/"])))))) (.node (.node (.node
    (.node (.leaf certificateQuadLayers3Mask353) (.leaf certificateQuadLayers3Mask354)) (.node
    (.leaf certificateQuadLayers3Mask355) (.leaf certificateQuadLayers3Mask356))) (.node (.node
    (.leaf (sunMask% ["4z4118/2z3212/4z726/1z2529/"])) (.leaf (sunMask%
    ["8z2076/4z2360/1z761/8z1412/1z5935/4z120/4z3132/100"]))) (.node (.leaf
    certificateQuadLayers3Mask357) (.leaf certificateQuadLayers3Mask358)))) (.node (.node (.node
    (.leaf certificateQuadLayers3Mask359) (.leaf certificateQuadLayers3Mask360)) (.node (.leaf
    certificateQuadLayers3Mask361) (.leaf certificateQuadLayers3Mask362))) (.node (.node (.leaf
    (sunMask% ["8z27/8z24/4z734/1z297/4z43/8z1587/4z1564/1z10445/"])) (.leaf
    certificateQuadLayers3Mask363)) (.node (.leaf certificateQuadLayers3Mask364) (.leaf (sunMask%
    ["10004z1227/2z15236/"]))))))) (.node (.node (.node (.node (.node (.leaf
    certificateQuadLayers3Mask365) (.leaf certificateQuadLayers3Mask366)) (.node (.leaf
    certificateQuadLayers3Mask367) (.leaf certificateQuadLayers3Mask368))) (.node (.node (.leaf
    certificateQuadLayers3Mask369) (.leaf (sunMask%
    ["2z601/8000001z2172/2z2885/1z866/2z376/2z152/1z1151/2z7947/"]))) (.node (.leaf
    certificateQuadLayers3Mask370) (.leaf certificateQuadLayers3Mask371)))) (.node (.node (.node
    (.leaf certificateQuadLayers3Mask372) (.leaf certificateQuadLayers3Mask373)) (.node (.leaf
    certificateQuadLayers3Mask374) (.leaf certificateQuadLayers3Mask375))) (.node (.node (.leaf
    certificateQuadLayers3Mask376) (.leaf certificateQuadLayers3Mask377)) (.node (.leaf
    certificateQuadLayers3Mask378) (.leaf certificateQuadLayers3Mask379))))) (.node (.node (.node
    (.node (.leaf certificateQuadLayers3Mask380) (.leaf certificateQuadLayers3Mask381)) (.node
    (.leaf (sunMask% ["4z5684/8z6790/8z2410/4z885/"])) (.leaf (sunMask%
    ["1z3947/8z180/4z2102/8z2779/28z10/4z14/4z2065/2z814/1z1574/4z1568/"])))) (.node (.node
    (.leaf certificateQuadLayers3Mask382) (.leaf certificateQuadLayers3Mask383)) (.node (.leaf
    certificateQuadLayers3Mask384) (.leaf certificateQuadLayers3Mask385)))) (.node (.node (.node
    (.leaf certificateQuadLayers3Mask386) (.leaf certificateQuadLayers3Mask387)) (.node (.leaf
    certificateQuadLayers3Mask388) (.leaf certificateQuadLayers3Mask389))) (.node (.node (.leaf
    certificateQuadLayers3Mask390) (.leaf certificateQuadLayers3Mask391)) (.node (.leaf
    certificateQuadLayers3Mask392) (.leaf certificateQuadLayers3Mask393)))))))) (.node (.node
    (.node (.node (.node (.node (.node (.leaf certificateQuadLayers3Mask394) (.leaf
    certificateQuadLayers3Mask395)) (.node (.leaf (sunMask%
    ["2z6293/8z1108/4z1233/4z266/2z162/1z1141/2z387/"])) (.leaf certificateQuadLayers3Mask396)))
    (.node (.node (.leaf certificateQuadLayers3Mask397) (.leaf (sunMask%
    ["1z863/1z1661/1z2841/4z769/4z61/8z977/1z269/"]))) (.node (.leaf
    certificateQuadLayers3Mask398) (.leaf certificateQuadLayers3Mask399)))) (.node (.node (.node
    (.leaf (sunMask% ["1z3976/8z6226/2z3477/"])) (.leaf certificateQuadLayers3Mask400)) (.node
    (.leaf certificateQuadLayers3Mask401) (.leaf certificateQuadLayers3Mask402))) (.node (.node
    (.leaf (sunMask% ["1z2536/2z7764/4z5209/"])) (.leaf certificateQuadLayers3Mask403)) (.node
    (.leaf certificateQuadLayers3Mask404) (.leaf certificateQuadLayers3Mask405))))) (.node (.node
    (.node (.node (.leaf certificateQuadLayers3Mask406) (.leaf certificateQuadLayers3Mask407))
    (.node (.leaf certificateQuadLayers3Mask408) (.leaf certificateQuadLayers3Mask409))) (.node
    (.node (.leaf (sunMask% ["1z564/2z6107/8z860/1z673/"])) (.leaf (sunMask%
    ["1z12/2z1019/8z146/2z3415/1z62/1z789/1z1315/"]))) (.node (.leaf (sunMask%
    ["2z7007/2z2635/4z945/8z2002/"])) (.leaf (sunMask%
    ["4z33/8z1249/8z143/2z5127/2z352/1z77/2z2083/"]))))) (.node (.node (.node (.leaf
    certificateQuadLayers3Mask410) (.leaf certificateQuadLayers3Mask411)) (.node (.leaf
    certificateQuadLayers3Mask412) (.leaf certificateQuadLayers3Mask413))) (.node (.node (.leaf
    certificateQuadLayers3Mask414) (.leaf certificateQuadLayers3Mask415)) (.node (.leaf
    certificateQuadLayers3Mask416) (.leaf certificateQuadLayers3Mask417)))))) (.node (.node
    (.node (.node (.node (.leaf certificateQuadLayers3Mask418) (.leaf
    certificateQuadLayers3Mask419)) (.node (.leaf certificateQuadLayers3Mask420) (.leaf (sunMask%
    ["8z539/2z319/8z4513/8z2533/48z101/84z543/1z3055/4z1312/2z2931/"])))) (.node (.node (.leaf
    certificateQuadLayers3Mask421) (.leaf (sunMask%
    ["1z974/1z494/2z1831/4z5988/48z108/802z325/8z1178/4z902/8z2923/"]))) (.node (.leaf
    certificateQuadLayers3Mask422) (.leaf certificateQuadLayers3Mask423)))) (.node (.node (.node
    (.leaf certificateQuadLayers3Mask424) (.leaf (sunMask%
    ["4108z32/108000004z4584/2z4496/1z92/2z2810/1z243/8z1589/4z443/"]))) (.node (.leaf
    certificateQuadLayers3Mask425) (.leaf certificateQuadLayers3Mask426))) (.node (.node (.leaf
    certificateQuadLayers3Mask427) (.leaf (sunMask% ["21z1469/4z3374/8z38/1z3618/2z1562/"])))
    (.node (.leaf certificateQuadLayers3Mask428) (.leaf (sunMask%
    ["1z479/2000000001z1620/1z1407/4z3786/1z3477/4z2919/4z806/4z591/"])))))) (.node (.node (.node
    (.node (.leaf certificateQuadLayers3Mask429) (.leaf certificateQuadLayers3Mask430)) (.node
    (.leaf certificateQuadLayers3Mask431) (.leaf (sunMask% ["400000002z1166/8z7639/8z2438/"]))))
    (.node (.node (.leaf certificateQuadLayers3Mask432) (.leaf certificateQuadLayers3Mask433))
    (.node (.leaf certificateQuadLayers3Mask434) (.leaf certificateQuadLayers3Mask435)))) (.node
    (.node (.node (.leaf certificateQuadLayers3Mask436) (.leaf certificateQuadLayers3Mask437))
    (.node (.leaf certificateQuadLayers3Mask438) (.leaf certificateQuadLayers3Mask439))) (.node
    (.node (.leaf certificateQuadLayers3Mask440) (.leaf (sunMask%
    ["2z2701/8z901/2z2280/1z44/1z1921/8z20/4z4011/8z2609/1z928/"]))) (.node (.leaf
    certificateQuadLayers3Mask441) (.leaf certificateQuadLayers3Mask442))))))) (.node (.node
    (.node (.node (.node (.node (.leaf certificateQuadLayers3Mask443) (.leaf
    certificateQuadLayers3Mask444)) (.node (.leaf (sunMask%
    ["1z937/4z6259/2z434/2z1013/1z3128/8z154/1z327/1z1268/8z955/1z1957/"])) (.leaf
    certificateQuadLayers3Mask445))) (.node (.node (.leaf certificateQuadLayers3Mask446) (.leaf
    certificateQuadLayers3Mask447)) (.node (.leaf certificateQuadLayers3Mask448) (.leaf
    certificateQuadLayers3Mask449)))) (.node (.node (.node (.leaf (sunMask%
    ["1z910/1z211/4z329/8z1051/2z1349/81z41/1z7565/2z4183/2z51/"])) (.leaf (sunMask%
    ["1z893/1z5420/2z1950/1z7433/"]))) (.node (.leaf (sunMask%
    ["2z333/1z202/2z739/1z337/1z2855/4z7709/2004z13/8z3485/4z520/"])) (.leaf (sunMask%
    ["1z1197/2z2273/4z5975/1z5141/"])))) (.node (.node (.leaf (sunMask%
    ["8z512/8z1292/4z305/4z239/1z5202/1z217/4z580/1z2803/8z1943/8z969/"])) (.leaf
    certificateQuadLayers3Mask450)) (.node (.leaf certificateQuadLayers3Mask451) (.leaf
    certificateQuadLayers3Mask452))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers3Mask453) (.leaf certificateQuadLayers3Mask454)) (.node (.leaf
    certificateQuadLayers3Mask455) (.leaf (sunMask% ["1z4073/8z7718/4z1055/1z1740/"])))) (.node
    (.node (.leaf certificateQuadLayers3Mask456) (.leaf (sunMask%
    ["1z11829/4z1629/4z1476/2z762/"]))) (.node (.leaf certificateQuadLayers3Mask457) (.leaf
    certificateQuadLayers3Mask458)))) (.node (.node (.node (.leaf certificateQuadLayers3Mask459)
    (.leaf certificateQuadLayers3Mask460)) (.node (.leaf certificateQuadLayers3Mask461) (.leaf
    certificateQuadLayers3Mask462))) (.node (.node (.leaf certificateQuadLayers3Mask463) (.leaf
    certificateQuadLayers3Mask464)) (.node (.leaf certificateQuadLayers3Mask465) (.leaf
    certificateQuadLayers3Mask466)))))) (.node (.node (.node (.node (.node (.leaf
    certificateQuadLayers3Mask467) (.leaf certificateQuadLayers3Mask468)) (.node (.leaf
    certificateQuadLayers3Mask469) (.leaf certificateQuadLayers3Mask470))) (.node (.node (.leaf
    certificateQuadLayers3Mask471) (.leaf certificateQuadLayers3Mask472)) (.node (.leaf
    certificateQuadLayers3Mask473) (.leaf certificateQuadLayers3Mask474)))) (.node (.node (.node
    (.leaf (sunMask% ["8z982/2z9218/8z697/8z5712/"])) (.leaf (sunMask%
    ["1z1158/8z3098/2z53/4z13/1z6326/8z2961/4z636/1z434/1z100/"]))) (.node (.leaf
    certificateQuadLayers3Mask475) (.leaf certificateQuadLayers3Mask476))) (.node (.node (.leaf
    certificateQuadLayers3Mask477) (.leaf certificateQuadLayers3Mask478)) (.node (.leaf
    certificateQuadLayers3Mask479) (.leaf certificateQuadLayers3Mask480))))) (.node (.node (.node
    (.node (.leaf certificateQuadLayers3Mask481) (.leaf certificateQuadLayers3Mask482)) (.node
    (.leaf (sunMask% ["8z72/4z198/2z490/8z3966/4z2474/4z1795/2z15/2z4007/"])) (.leaf
    certificateQuadLayers3Mask483))) (.node (.node (.leaf certificateQuadLayers3Mask484) (.leaf
    certificateQuadLayers3Mask485)) (.node (.leaf certificateQuadLayers3Mask486) (.leaf
    certificateQuadLayers3Mask487)))) (.node (.node (.node (.leaf (sunMask%
    ["4z8488/4z2321/2z140/1z1408/8z46/1z2284/"])) (.leaf certificateQuadLayers3Mask488)) (.node
    (.leaf certificateQuadLayers3Mask489) (.leaf certificateQuadLayers3Mask490))) (.node (.node
    (.leaf certificateQuadLayers3Mask491) (.leaf certificateQuadLayers3Mask492)) (.node (.leaf
    certificateQuadLayers3Mask493) (.leaf certificateQuadLayers3Mask494))))))))) (.node (.node
    (.node (.node (.node (.node (.node (.node (.leaf certificateQuadLayers3Mask495) (.leaf
    (sunMask% ["4z294/1z46/8z2160/8z472/8z2572/1z478/8z256/1z1323/8z1784/"]))) (.node (.leaf
    certificateQuadLayers3Mask496) (.leaf certificateQuadLayers3Mask497))) (.node (.node (.leaf
    certificateQuadLayers3Mask498) (.leaf certificateQuadLayers3Mask499)) (.node (.leaf
    certificateQuadLayers3Mask500) (.leaf certificateQuadLayers3Mask501)))) (.node (.node (.node
    (.leaf certificateQuadLayers3Mask502) (.leaf certificateQuadLayers3Mask503)) (.node (.leaf
    certificateQuadLayers3Mask504) (.leaf certificateQuadLayers3Mask505))) (.node (.node (.leaf
    certificateQuadLayers3Mask506) (.leaf certificateQuadLayers3Mask507)) (.node (.leaf
    certificateQuadLayers3Mask508) (.leaf certificateQuadLayers3Mask509))))) (.node (.node (.node
    (.node (.leaf (sunMask% ["4z106/2z10559/2z608/8z897/4z3845/"])) (.leaf (sunMask%
    ["2z10127/"]))) (.node (.leaf certificateQuadLayers3Mask510) (.leaf (sunMask%
    ["1z1679/4z8648/"])))) (.node (.node (.leaf (sunMask%
    ["8z641/2z5938/8z2341/8z2184/1z3497/"])) (.leaf certificateQuadLayers3Mask511)) (.node (.leaf
    (sunMask% ["1z6323/"])) (.leaf (sunMask% ["1z5195/4z6296/"]))))) (.node (.node (.node (.leaf
    certificateQuadLayers3Mask512) (.leaf certificateQuadLayers3Mask513)) (.node (.leaf
    certificateQuadLayers3Mask514) (.leaf (sunMask%
    ["3z6067/1z252/8z4356/4z1603/2z27/8004z903/2z1544/1z274/"])))) (.node (.node (.leaf
    certificateQuadLayers3Mask515) (.leaf certificateQuadLayers3Mask516)) (.node (.leaf
    certificateQuadLayers3Mask517) (.leaf (sunMask%
    ["22z1500/1z159/2z4138/1z4853/4z38/cz1542/1z781/4z398/"]))))))) (.leaf 0)) (.leaf 0)) (.leaf
    0)))

end Sun273568.Quad.Prune3
