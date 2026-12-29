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

/-- Four-prime pruning layer `L1` for the quad layers5layer1 case. -/
noncomputable def L1 : QuadLayer :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (sunMask%
    ["2z1189/8z1005/8z3076/4z289/2z908/8z5319/"])) (.leaf certificateQuadLayers5Mask288)) (.node
    (.leaf certificateQuadLayers5Mask289) (.leaf certificateQuadLayers5Mask290))) (.node (.node
    (.leaf (sunMask% ["1z206/1z433/4z854/8z6967/4z1258/8z1247/1z1255/"])) (.leaf
    certificateQuadLayers5Mask291)) (.node (.leaf certificateQuadLayers5Mask292) (.leaf
    certificateQuadLayers5Mask293)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask294)
    (.leaf certificateQuadLayers5Mask295)) (.node (.leaf certificateQuadLayers5Mask296) (.leaf
    (sunMask% ["8z545/8z1220/1z206/1z4571/1z173/2z3119/1z492/"])))) (.node (.node (.leaf
    certificateQuadLayers5Mask297) (.leaf certificateQuadLayers5Mask298)) (.node (.leaf
    certificateQuadLayers5Mask299) (.leaf (sunMask%
    ["2z932/1z916/2z1679/2z439/1z2073/4z5723/"])))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers5Mask300) (.leaf certificateQuadLayers5Mask301)) (.node (.leaf
    certificateQuadLayers5Mask302) (.leaf certificateQuadLayers5Mask303))) (.node (.node (.leaf
    certificateQuadLayers5Mask304) (.leaf certificateQuadLayers5Mask305)) (.node (.leaf
    certificateQuadLayers5Mask306) (.leaf certificateQuadLayers5Mask307)))) (.node (.node (.node
    (.leaf certificateQuadLayers5Mask308) (.leaf certificateQuadLayers5Mask309)) (.node (.leaf
    certificateQuadLayers5Mask310) (.leaf certificateQuadLayers5Mask311))) (.node (.node (.leaf
    certificateQuadLayers5Mask312) (.leaf certificateQuadLayers5Mask313)) (.node (.leaf
    certificateQuadLayers5Mask314) (.leaf certificateQuadLayers5Mask315)))))) (.node (.node
    (.node (.node (.node (.leaf certificateQuadLayers5Mask316) (.leaf
    certificateQuadLayers5Mask317)) (.node (.leaf certificateQuadLayers5Mask318) (.leaf
    certificateQuadLayers5Mask319))) (.node (.node (.leaf certificateQuadLayers5Mask320) (.leaf
    certificateQuadLayers5Mask321)) (.node (.leaf certificateQuadLayers5Mask322) (.leaf
    certificateQuadLayers5Mask323)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask324)
    (.leaf certificateQuadLayers5Mask325)) (.node (.leaf certificateQuadLayers5Mask326) (.leaf
    certificateQuadLayers5Mask327))) (.node (.node (.leaf certificateQuadLayers5Mask328) (.leaf
    certificateQuadLayers5Mask329)) (.node (.leaf certificateQuadLayers5Mask330) (.leaf
    certificateQuadLayers5Mask331))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers5Mask332) (.leaf certificateQuadLayers5Mask333)) (.node (.leaf
    certificateQuadLayers5Mask334) (.leaf certificateQuadLayers5Mask335))) (.node (.node (.leaf
    certificateQuadLayers5Mask336) (.leaf certificateQuadLayers5Mask337)) (.node (.leaf
    certificateQuadLayers5Mask338) (.leaf certificateQuadLayers5Mask339)))) (.node (.node (.node
    (.leaf certificateQuadLayers5Mask340) (.leaf certificateQuadLayers5Mask341)) (.node (.leaf
    certificateQuadLayers5Mask342) (.leaf certificateQuadLayers5Mask343))) (.node (.node (.leaf
    certificateQuadLayers5Mask344) (.leaf certificateQuadLayers5Mask345)) (.node (.leaf
    certificateQuadLayers5Mask346) (.leaf certificateQuadLayers5Mask347))))))) (.node (.node
    (.node (.node (.node (.node (.leaf (sunMask%
    ["2z2353/1z1206/8z3369/1z2160/2z187/1z120/8z206/8z1034/8z1776/"])) (.leaf
    certificateQuadLayers5Mask348)) (.node (.leaf certificateQuadLayers5Mask349) (.leaf
    certificateQuadLayers5Mask350))) (.node (.node (.leaf certificateQuadLayers5Mask351) (.leaf
    certificateQuadLayers5Mask352)) (.node (.leaf (sunMask%
    ["1z3108/1z883/2z1766/2z1353/4z68/4z1485/1z36/8z2202/4z140/"])) (.leaf
    certificateQuadLayers5Mask353)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask354)
    (.leaf certificateQuadLayers5Mask355)) (.node (.leaf certificateQuadLayers5Mask356) (.leaf
    certificateQuadLayers5Mask357))) (.node (.node (.leaf certificateQuadLayers5Mask358) (.leaf
    certificateQuadLayers5Mask359)) (.node (.leaf certificateQuadLayers5Mask360) (.leaf
    certificateQuadLayers5Mask361))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers5Mask362) (.leaf certificateQuadLayers5Mask363)) (.node (.leaf
    certificateQuadLayers5Mask364) (.leaf certificateQuadLayers5Mask365))) (.node (.node (.leaf
    certificateQuadLayers5Mask366) (.leaf certificateQuadLayers5Mask367)) (.node (.leaf
    certificateQuadLayers5Mask368) (.leaf certificateQuadLayers5Mask369)))) (.node (.node (.node
    (.leaf (sunMask% ["8z206/8z1241/8z1415/2z396/1z656/8z2658/2z1721/1z4095/1z689/"])) (.leaf
    certificateQuadLayers5Mask370)) (.node (.leaf certificateQuadLayers5Mask371) (.leaf
    certificateQuadLayers5Mask372))) (.node (.node (.leaf (sunMask%
    ["8z1262/8z3012/4z3306/8z340/4z259/8z69/2z2538/4z472/"])) (.leaf
    certificateQuadLayers5Mask373)) (.node (.leaf certificateQuadLayers5Mask374) (.leaf (sunMask%
    ["4z895/2z954/4z9408/8z54/2z404/"]))))))) (.node (.node (.node (.node (.node (.leaf
    certificateQuadLayers5Mask375) (.leaf certificateQuadLayers5Mask376)) (.node (.leaf
    certificateQuadLayers5Mask377) (.leaf certificateQuadLayers5Mask378))) (.node (.node (.leaf
    (sunMask% ["2z83/8z398/8z14/8z1643/4z1015/2z3243/1z689/1z827/1z594/6z4163/"])) (.leaf
    certificateQuadLayers5Mask379)) (.node (.leaf certificateQuadLayers5Mask380) (.leaf
    certificateQuadLayers5Mask381)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask382)
    (.leaf certificateQuadLayers5Mask383)) (.node (.leaf certificateQuadLayers5Mask384) (.leaf
    certificateQuadLayers5Mask385))) (.node (.node (.leaf certificateQuadLayers5Mask386) (.leaf
    certificateQuadLayers5Mask387)) (.node (.leaf certificateQuadLayers5Mask388) (.leaf
    certificateQuadLayers5Mask389))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers5Mask390) (.leaf certificateQuadLayers5Mask391)) (.node (.leaf
    certificateQuadLayers5Mask392) (.leaf certificateQuadLayers5Mask393))) (.node (.node (.leaf
    certificateQuadLayers5Mask394) (.leaf certificateQuadLayers5Mask395)) (.node (.leaf
    certificateQuadLayers5Mask396) (.leaf certificateQuadLayers5Mask397)))) (.node (.node (.node
    (.leaf certificateQuadLayers5Mask398) (.leaf certificateQuadLayers5Mask399)) (.node (.leaf
    certificateQuadLayers5Mask400) (.leaf certificateQuadLayers5Mask401))) (.node (.node (.leaf
    certificateQuadLayers5Mask402) (.leaf certificateQuadLayers5Mask403)) (.node (.leaf
    certificateQuadLayers5Mask404) (.leaf certificateQuadLayers5Mask405)))))))) (.node (.node
    (.node (.node (.node (.node (.node (.leaf certificateQuadLayers5Mask406) (.leaf
    certificateQuadLayers5Mask407)) (.node (.leaf certificateQuadLayers5Mask408) (.leaf
    certificateQuadLayers5Mask409))) (.node (.node (.leaf certificateQuadLayers5Mask410) (.leaf
    certificateQuadLayers5Mask411)) (.node (.leaf certificateQuadLayers5Mask412) (.leaf
    certificateQuadLayers5Mask413)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask414)
    (.leaf certificateQuadLayers5Mask415)) (.node (.leaf certificateQuadLayers5Mask416) (.leaf
    certificateQuadLayers5Mask417))) (.node (.node (.leaf certificateQuadLayers5Mask418) (.leaf
    certificateQuadLayers5Mask419)) (.node (.leaf certificateQuadLayers5Mask420) (.leaf
    certificateQuadLayers5Mask421))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers5Mask422) (.leaf certificateQuadLayers5Mask423)) (.node (.leaf
    certificateQuadLayers5Mask424) (.leaf certificateQuadLayers5Mask425))) (.node (.node (.leaf
    certificateQuadLayers5Mask426) (.leaf certificateQuadLayers5Mask427)) (.node (.leaf
    certificateQuadLayers5Mask428) (.leaf certificateQuadLayers5Mask429)))) (.node (.node (.node
    (.leaf certificateQuadLayers5Mask430) (.leaf certificateQuadLayers5Mask431)) (.node (.leaf
    certificateQuadLayers5Mask432) (.leaf certificateQuadLayers5Mask433))) (.node (.node (.leaf
    certificateQuadLayers5Mask434) (.leaf certificateQuadLayers5Mask435)) (.node (.leaf
    certificateQuadLayers5Mask436) (.leaf certificateQuadLayers5Mask437)))))) (.node (.node
    (.node (.node (.node (.leaf certificateQuadLayers5Mask438) (.leaf
    certificateQuadLayers5Mask439)) (.node (.leaf certificateQuadLayers5Mask440) (.leaf
    certificateQuadLayers5Mask441))) (.node (.node (.leaf certificateQuadLayers5Mask442) (.leaf
    certificateQuadLayers5Mask443)) (.node (.leaf certificateQuadLayers5Mask444) (.leaf
    certificateQuadLayers5Mask445)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask446)
    (.leaf certificateQuadLayers5Mask447)) (.node (.leaf certificateQuadLayers5Mask448) (.leaf
    certificateQuadLayers5Mask449))) (.node (.node (.leaf certificateQuadLayers5Mask450) (.leaf
    certificateQuadLayers5Mask451)) (.node (.leaf certificateQuadLayers5Mask452) (.leaf
    certificateQuadLayers5Mask453))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers5Mask454) (.leaf certificateQuadLayers5Mask455)) (.node (.leaf
    certificateQuadLayers5Mask456) (.leaf (sunMask%
    ["4z5314/1z1243/1z620/2z1053/2z830/4z3282/4z138/2z168/"])))) (.node (.node (.leaf
    certificateQuadLayers5Mask457) (.leaf certificateQuadLayers5Mask458)) (.node (.leaf
    certificateQuadLayers5Mask459) (.leaf certificateQuadLayers5Mask460)))) (.node (.node (.node
    (.leaf certificateQuadLayers5Mask461) (.leaf certificateQuadLayers5Mask462)) (.node (.leaf
    certificateQuadLayers5Mask463) (.leaf certificateQuadLayers5Mask464))) (.node (.node (.leaf
    certificateQuadLayers5Mask465) (.leaf certificateQuadLayers5Mask466)) (.node (.leaf
    certificateQuadLayers5Mask467) (.leaf certificateQuadLayers5Mask468))))))) (.node (.node
    (.node (.node (.node (.node (.leaf certificateQuadLayers5Mask469) (.leaf
    certificateQuadLayers5Mask470)) (.node (.leaf certificateQuadLayers5Mask471) (.leaf
    certificateQuadLayers5Mask472))) (.node (.node (.leaf certificateQuadLayers5Mask473) (.leaf
    certificateQuadLayers5Mask474)) (.node (.leaf certificateQuadLayers5Mask475) (.leaf
    certificateQuadLayers5Mask476)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask477)
    (.leaf certificateQuadLayers5Mask478)) (.node (.leaf certificateQuadLayers5Mask479) (.leaf
    certificateQuadLayers5Mask480))) (.node (.node (.leaf certificateQuadLayers5Mask481) (.leaf
    certificateQuadLayers5Mask482)) (.node (.leaf certificateQuadLayers5Mask483) (.leaf
    certificateQuadLayers5Mask484))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers5Mask485) (.leaf certificateQuadLayers5Mask486)) (.node (.leaf
    certificateQuadLayers5Mask487) (.leaf certificateQuadLayers5Mask488))) (.node (.node (.leaf
    certificateQuadLayers5Mask489) (.leaf certificateQuadLayers5Mask490)) (.node (.leaf
    certificateQuadLayers5Mask491) (.leaf certificateQuadLayers5Mask492)))) (.node (.node (.node
    (.leaf certificateQuadLayers5Mask493) (.leaf certificateQuadLayers5Mask494)) (.node (.leaf
    certificateQuadLayers5Mask495) (.leaf certificateQuadLayers5Mask496))) (.node (.node (.leaf
    certificateQuadLayers5Mask497) (.leaf certificateQuadLayers5Mask498)) (.node (.leaf
    certificateQuadLayers5Mask499) (.leaf certificateQuadLayers5Mask500)))))) (.node (.node
    (.node (.node (.node (.leaf certificateQuadLayers5Mask501) (.leaf
    certificateQuadLayers5Mask502)) (.node (.leaf certificateQuadLayers5Mask503) (.leaf
    certificateQuadLayers5Mask504))) (.node (.node (.leaf certificateQuadLayers5Mask505) (.leaf
    certificateQuadLayers5Mask506)) (.node (.leaf certificateQuadLayers5Mask507) (.leaf
    certificateQuadLayers5Mask508)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask509)
    (.leaf certificateQuadLayers5Mask510)) (.node (.leaf certificateQuadLayers5Mask511) (.leaf
    certificateQuadLayers5Mask512))) (.node (.node (.leaf certificateQuadLayers5Mask513) (.leaf
    certificateQuadLayers5Mask514)) (.node (.leaf certificateQuadLayers5Mask515) (.leaf
    certificateQuadLayers5Mask516))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers5Mask517) (.leaf certificateQuadLayers5Mask518)) (.node (.leaf
    certificateQuadLayers5Mask519) (.leaf certificateQuadLayers5Mask520))) (.node (.node (.leaf
    certificateQuadLayers5Mask521) (.leaf certificateQuadLayers5Mask522)) (.node (.leaf
    certificateQuadLayers5Mask523) (.leaf certificateQuadLayers5Mask524)))) (.node (.node (.node
    (.leaf certificateQuadLayers5Mask525) (.leaf certificateQuadLayers5Mask526)) (.node (.leaf
    certificateQuadLayers5Mask527) (.leaf certificateQuadLayers5Mask528))) (.node (.node (.leaf
    certificateQuadLayers5Mask529) (.leaf certificateQuadLayers5Mask530)) (.node (.leaf
    certificateQuadLayers5Mask531) (.leaf certificateQuadLayers5Mask532))))))))) (.node (.node
    (.node (.node (.node (.node (.node (.node (.leaf certificateQuadLayers5Mask533) (.leaf
    certificateQuadLayers5Mask534)) (.node (.leaf certificateQuadLayers5Mask535) (.leaf
    certificateQuadLayers5Mask536))) (.node (.node (.leaf certificateQuadLayers5Mask537) (.leaf
    certificateQuadLayers5Mask538)) (.node (.leaf certificateQuadLayers5Mask539) (.leaf
    certificateQuadLayers5Mask540)))) (.node (.node (.node (.leaf certificateQuadLayers5Mask541)
    (.leaf certificateQuadLayers5Mask542)) (.node (.leaf certificateQuadLayers5Mask543) (.leaf
    certificateQuadLayers5Mask544))) (.node (.node (.leaf certificateQuadLayers5Mask545) (.leaf
    certificateQuadLayers5Mask546)) (.node (.leaf certificateQuadLayers5Mask547) (.leaf
    certificateQuadLayers5Mask548))))) (.node (.node (.node (.node (.leaf
    certificateQuadLayers5Mask549) (.leaf certificateQuadLayers5Mask550)) (.node (.leaf
    certificateQuadLayers5Mask551) (.leaf certificateQuadLayers5Mask552))) (.node (.node (.leaf
    certificateQuadLayers5Mask553) (.leaf certificateQuadLayers5Mask554)) (.node (.leaf
    certificateQuadLayers5Mask555) (.leaf certificateQuadLayers5Mask556)))) (.node (.node (.node
    (.leaf certificateQuadLayers5Mask557) (.leaf certificateQuadLayers5Mask558)) (.node (.leaf
    certificateQuadLayers5Mask559) (.leaf certificateQuadLayers5Mask560))) (.node (.node (.leaf
    certificateQuadLayers5Mask561) (.leaf certificateQuadLayers5Mask562)) (.node (.leaf
    certificateQuadLayers5Mask563) (.leaf certificateQuadLayers5Mask564)))))) (.leaf 0)) (.leaf
    0)) (.leaf 0)))

end Sun273568.Quad.Prune5
