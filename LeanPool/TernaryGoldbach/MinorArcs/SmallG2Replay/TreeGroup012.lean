/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup008
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup009
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup010
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup011
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-821995464852607709750566895`. -/
def branch6480 : Tr ℤ :=
  (Tr.node (-821995464852607709750566895) (Tr.node (0) (Tr.node (-289351851851851851851851852)
    (Tr.node (-249750249750249750249750249) .nil .nil) (Tr.node (0) branch6280 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4445 .nil))) (Tr.node (0) (Tr.node (-469924812030075187969924812)
    (Tr.node (-286368843069873997709049255) .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node
    (0) (Tr.node (-405186385737439222042139384) .nil .nil) (Tr.node (0) branch4905 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6481 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-684306569343065693430656934) (Tr.node (-477099236641221374045801526)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch5880 .nil)) (Tr.node
    (0) (Tr.node (-239463601532567049808429118) .nil .nil) (Tr.node (0) branch4907 .nil)))
    (Tr.node (0) (Tr.node (588512241054613935969868173) (Tr.node (297619047619047619047619047)
    .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-359884836852207293666026872) branch5682 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-160978750804893754024468770`. -/
def branch6482 : Tr ℤ :=
  (Tr.node (-160978750804893754024468770) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6483 : Tr ℤ :=
  (Tr.node (0) (Tr.node (912800687285223367697594502) (Tr.node (407608695652173913043478261)
    (Tr.node (205254515599343185550082101) .nil .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0)
    (Tr.node (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-534188034188034188034188035) (Tr.node (307125307125307125307125307) .nil .nil) (Tr.node (0)
    branch5493 .nil)) (Tr.node (0) (Tr.node (0) branch6482 .nil) (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6484 : Tr ℤ :=
  (Tr.node (0) (Tr.node (477430555555555555555555556) (Tr.node (389408099688473520249221183) .nil
    (Tr.node (0) branch5908 .nil)) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (216637781629116117850953206) .nil .nil) (Tr.node (0) branch5883 .nil)) (Tr.node (0) (Tr.node
    (341530054644808743169398907) .nil .nil) (Tr.node (0) branch4713 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6485 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555557) (Tr.node (0) (Tr.node
    (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (356125356125356125356125356) .nil .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333334) .nil (Tr.node (0) branch4959 .nil)) (Tr.node (0)
    (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4335 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6486 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3357707039316356787721858001) (Tr.node (0) (Tr.node
    (-1005552074631021999443052075) branch6477 branch5679) (Tr.node (0) branch6279 branch6479))
    (Tr.node (0) (Tr.node (-1097764737045866699268496448) branch6480 branch6282) (Tr.node (0)
    branch6284 branch6481))) (Tr.node (0) (Tr.node (-1818198147618338869712084534) (Tr.node
    (-1725777116402116402116402119) branch6286 branch6287) (Tr.node (0) branch6289 branch6483))
    (Tr.node (0) (Tr.node (-988791135322235800704700231) branch6484 branch6093) (Tr.node (0)
    branch6291 branch6485))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-735294117647058823529411765`. -/
def branch6487 : Tr ℤ :=
  (Tr.node (-735294117647058823529411765) (Tr.node (-570776255707762557077625571) (Tr.node
    (304878048780487804878048780) (Tr.node (-244259892525647288715192965) .nil .nil) (Tr.node (0)
    branch5760 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4584 .nil))) (Tr.node (0) (Tr.node
    (-422297297297297297297297297) (Tr.node (-279173646007816862088218872) .nil .nil) (Tr.node
    (0) branch5887 .nil)) (Tr.node (0) (Tr.node (-390930414386239249413604378) .nil .nil)
    (Tr.node (0) branch4914 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1081194196428571428571428573`. -/
def branch6488 : Tr ℤ :=
  (Tr.node (1081194196428571428571428573) (Tr.node (477430555555555555555555556) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) .nil .nil) (Tr.node (0) branch6293 .nil)) (Tr.node
    (0) (Tr.node (319284802043422733077905491) .nil .nil) (Tr.node (0) branch5309 .nil)))
    (Tr.node (0) (Tr.node (443262411347517730496453901) (Tr.node (217013888888888888888888888)
    .nil .nil) (Tr.node (0) branch5889 .nil)) (Tr.node (0) (Tr.node (359195402298850574712643678)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-159489633173843700159489633`. -/
def branch6489 : Tr ℤ :=
  (Tr.node (-159489633173843700159489633) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6490 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (411184210526315789473684211) (Tr.node
    (-269541778975741239892183288) .nil .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5108 .nil))) (Tr.node
    (0) (Tr.node (542534722222222222222222222) (Tr.node (297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (440917107583774250440917107) branch6489
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-125125125125125125125125125`. -/
def branch6491 : Tr ℤ :=
  (Tr.node (-125125125125125125125125125) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6492 : Tr ℤ :=
  (Tr.node (0) (Tr.node (922309027777777777777777779) (Tr.node (-469336670838548185231539424)
    .nil (Tr.node (0) branch5894 .nil)) (Tr.node (0) (Tr.node (-381388253241800152555301296) .nil
    .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0) (Tr.node (-488281250000000000000000000)
    (Tr.node (295159386068476977567886658) .nil .nil) (Tr.node (0) branch5501 .nil)) (Tr.node (0)
    (Tr.node (-328947368421052631578947368) branch6491 .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6493 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (-336021505376344086021505376)
    (Tr.node (236742424242424242424242424) .nil .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0)
    (Tr.node (-329163923633969716919025674) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (468750000000000000000000000) .nil (Tr.node (0) branch5896 .nil)) (Tr.node (0) .nil (Tr.node
    (0) branch4918 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `979662698412698412698412699`. -/
def branch6494 : Tr ℤ :=
  (Tr.node (979662698412698412698412699) (Tr.node (0) (Tr.node (-384615384615384615384615384)
    (Tr.node (218531468531468531468531468) .nil .nil) (Tr.node (0) branch6300 .nil)) (Tr.node (0)
    (Tr.node (252016129032258064516129032) .nil .nil) (Tr.node (0) branch5318 .nil))) (Tr.node
    (0) (Tr.node (520833333333333333333333333) (Tr.node (-220458553791887125220458553) .nil .nil)
    (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-161969549724651765468091998`. -/
def branch6495 : Tr ℤ :=
  (Tr.node (-161969549724651765468091998) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6496 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-691881918819188191881918820) (Tr.node (398089171974522292993630573)
    (Tr.node (-276701715550636413945766463) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) .nil .nil) (Tr.node (0) branch4923 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5508 .nil))
    (Tr.node (0) (Tr.node (344669117647058823529411764) branch6495 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2509473095993859399659970316`. -/
def branch6497 : Tr ℤ :=
  (Tr.node (-2509473095993859399659970316) (Tr.node (-1673718862255461105527447855) (Tr.node (0)
    (Tr.node (1230089836860670194003527338) branch6487 branch6097) (Tr.node (0) branch6488
    branch6490)) (Tr.node (0) (Tr.node (0) branch6295 branch6296) (Tr.node (0) branch6297
    branch6492))) (Tr.node (0) (Tr.node (2030756546897282690751181718) (Tr.node
    (1413690476190476190476190477) branch6493 branch6105) (Tr.node (0) branch6299 branch5899))
    (Tr.node (0) (Tr.node (-1252471897042183517866395949) branch6494 branch6302) (Tr.node (0)
    branch6303 branch6496))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `933969683969683969683969686`. -/
def branch6498 : Tr ℤ :=
  (Tr.node (933969683969683969683969686) (Tr.node (-522019741837509491268033410) (Tr.node
    (-394321766561514195583596215) (Tr.node (231481481481481481481481481) .nil .nil) (Tr.node (0)
    branch6307 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5322 .nil))) (Tr.node (0) (Tr.node
    (538793103448275862068965517) (Tr.node (254065040650406504065040650) .nil .nil) (Tr.node (0)
    branch5703 .nil)) (Tr.node (0) (Tr.node (390625000000000000000000000) .nil .nil) (Tr.node (0)
    branch4732 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `121124031007751937984496124`. -/
def branch6499 : Tr ℤ :=
  (Tr.node (121124031007751937984496124) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6500 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-672043010752688172043010754) (Tr.node (-434027777777777777777777777)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0)
    (Tr.node (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-545171339563862928348909658) (Tr.node (240384615384615384615384615) .nil .nil) (Tr.node (0)
    branch5515 .nil)) (Tr.node (0) (Tr.node (-279017857142857142857142857) branch6499 .nil)
    (Tr.node (0) branch4526 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6501 : Tr ℤ :=
  (Tr.node (0) (Tr.node (737847222222222222222222222) (Tr.node (-430539609644087256027554535)
    .nil (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil
    .nil) (Tr.node (0) branch5127 .nil))) (Tr.node (0) (Tr.node (-474254742547425474254742548)
    (Tr.node (292397660818713450292397660) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (332446808510638297872340425) .nil .nil) (Tr.node (0) branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-160720025715204114432658309`. -/
def branch6502 : Tr ℤ :=
  (Tr.node (-160720025715204114432658309) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6503 : Tr ℤ :=
  (Tr.node (0) (Tr.node (716145833333333333333333334) (Tr.node (-464684014869888475836431227)
    (Tr.node (238549618320610687022900763) .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4929 .nil))) (Tr.node (0) (Tr.node (566123188405797101449275362)
    (Tr.node (306372549019607843137254901) .nil .nil) (Tr.node (0) branch5518 .nil)) (Tr.node (0)
    (Tr.node (0) branch6502 .nil) (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-99206349206349206349206349`. -/
def branch6504 : Tr ℤ :=
  (Tr.node (-99206349206349206349206349) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6505 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-700815494393476044852191642) (Tr.node (-405844155844155844155844155)
    .nil (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (355618776671408250355618776) .nil
    .nil) (Tr.node (0) branch5130 .nil))) (Tr.node (0) (Tr.node (534188034188034188034188034)
    .nil (Tr.node (0) branch5521 .nil)) (Tr.node (0) (Tr.node (416666666666666666666666666)
    branch6504 .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-849132863021751910640799532`. -/
def branch6506 : Tr ℤ :=
  (Tr.node (-849132863021751910640799532) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) .nil .nil) (Tr.node (0) branch6316 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132 .nil)))
    (Tr.node (0) (Tr.node (578703703703703703703703703) (Tr.node (276854928017718715393133997)
    .nil .nil) (Tr.node (0) branch5116 .nil)) (Tr.node (0) (Tr.node (376506024096385542168674698)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6507 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-483870967741935483870967742) (Tr.node
    (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch5914 .nil)) (Tr.node (0)
    (Tr.node (372023809523809523809523809) .nil .nil) (Tr.node (0) branch4933 .nil))) (Tr.node
    (0) (Tr.node (522700119474313022700119475) (Tr.node (269687162891046386192017259) .nil .nil)
    (Tr.node (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch5130 .nil) (Tr.node (0)
    branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6508 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1384360810198130772293451721) (Tr.node
    (1269841269841269841269841272) branch6306 branch6110) (Tr.node (0) branch6498 branch6113))
    (Tr.node (0) (Tr.node (-1185914979018427294289363257) branch6309 branch5513) (Tr.node (0)
    branch6310 branch6500))) (Tr.node (0) (Tr.node (2174217831155478880103534723) (Tr.node
    (1273541824137062232300327541) branch6311 branch6501) (Tr.node (0) branch6313 branch6503))
    (Tr.node (0) (Tr.node (1509096980930862509809878237) branch6315 branch6505) (Tr.node (0)
    branch6506 branch6507))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-163025758069775024453863710`. -/
def branch6509 : Tr ℤ :=
  (Tr.node (-163025758069775024453863710) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `930059523809523809523809525`. -/
def branch6510 : Tr ℤ :=
  (Tr.node (930059523809523809523809525) (Tr.node (-575279421433267587113740960) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node
    (0) branch6509 .nil)) (Tr.node (0) (Tr.node (-326583932070542129327237099) .nil .nil)
    (Tr.node (0) branch4914 .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5325 .nil))
    (Tr.node (0) (Tr.node (-392156862745098039215686274) .nil .nil) (Tr.node (0) branch4936
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-923096511331805449452508277`. -/
def branch6511 : Tr ℤ :=
  (Tr.node (-923096511331805449452508277) (Tr.node (-607638888888888888888888889) (Tr.node
    (372023809523809523809523810) (Tr.node (189393939393939393939393939) .nil .nil) (Tr.node (0)
    branch6319 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0)
    branch4749 .nil))) (Tr.node (0) (Tr.node (488281250000000000000000000) (Tr.node
    (-220458553791887125220458553) .nil .nil) (Tr.node (0) branch5713 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4746 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `119731800766283524904214559`. -/
def branch6512 : Tr ℤ :=
  (Tr.node (119731800766283524904214559) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6513 : Tr ℤ :=
  (Tr.node (0) (Tr.node (670077972709551656920077973) (Tr.node (-416666666666666666666666666)
    (Tr.node (-270124257158292814694759589) .nil .nil) (Tr.node (0) branch6121 .nil)) (Tr.node
    (0) (Tr.node (-373412994772218073188946975) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (444613821138211382113821139) (Tr.node (234962406015037593984962406) .nil .nil) (Tr.node (0)
    branch5528 .nil)) (Tr.node (0) (Tr.node (384024577572964669738863287) branch6512 .nil)
    (Tr.node (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-161342368505969667634720877`. -/
def branch6514 : Tr ℤ :=
  (Tr.node (-161342368505969667634720877) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6515 : Tr ℤ :=
  (Tr.node (0) (Tr.node (791910331384015594541910332) (Tr.node (411184210526315789473684211)
    (Tr.node (-274876305662451896646509070) .nil .nil) (Tr.node (0) branch5921 .nil)) (Tr.node
    (0) (Tr.node (-262605042016806722689075630) .nil .nil) (Tr.node (0) branch4609 .nil)))
    (Tr.node (0) (Tr.node (578703703703703703703703704) .nil (Tr.node (0) branch5532 .nil))
    (Tr.node (0) (Tr.node (434027777777777777777777777) branch6514 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-163880694854146181579809898`. -/
def branch6516 : Tr ℤ :=
  (Tr.node (-163880694854146181579809898) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `787815126050420168067226893`. -/
def branch6517 : Tr ℤ :=
  (Tr.node (787815126050420168067226893) (Tr.node (0) (Tr.node (310945273631840796019900497)
    (Tr.node (-161082474226804123711340206) .nil .nil) (Tr.node (0) branch6516 .nil)) (Tr.node
    (0) (Tr.node (305250305250305250305250305) .nil .nil) (Tr.node (0) branch5340 .nil)))
    (Tr.node (0) (Tr.node (-502008032128514056224899598) (Tr.node (-282326369282891022021456804)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0)
    branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6518 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-263296471827277514481305950) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0) branch5142 .nil))) (Tr.node
    (0) (Tr.node (-471190091545503500269251482) .nil (Tr.node (0) branch5717 .nil)) (Tr.node (0)
    (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-160513643659711075441412520`. -/
def branch6519 : Tr ℤ :=
  (Tr.node (-160513643659711075441412520) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6520 : Tr ℤ :=
  (Tr.node (0) (Tr.node (885416666666666666666666667) (Tr.node (-462392108508014796547472256)
    (Tr.node (204248366013071895424836601) .nil .nil) (Tr.node (0) branch6128 .nil)) .nil)
    (Tr.node (0) (Tr.node (-525525525525525525525525525) (Tr.node (-248015873015873015873015873)
    .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node (0) (Tr.node (0) branch6519 .nil) (Tr.node
    (0) branch4542 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6521 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-692346424974823766364551864) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4817 .nil))) (Tr.node (0) (Tr.node (-482253086419753086419753086)
    (Tr.node (-310366232153941651148355058) .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node
    (0) (Tr.node (0) branch5265 .nil) (Tr.node (0) branch4545 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6522 : Tr ℤ :=
  (Tr.node (0) (Tr.node (637755102040816326530612247) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) .nil .nil) (Tr.node (0) branch5926 .nil)) (Tr.node (0)
    (Tr.node (370370370370370370370370370) .nil .nil) (Tr.node (0) branch4945 .nil))) (Tr.node
    (0) (Tr.node (-520833333333333333333333333) (Tr.node (242248062015503875968992248) .nil .nil)
    (Tr.node (0) branch4749 .nil)) (Tr.node (0) (Tr.node (-362318840579710144927536232) .nil
    .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4266490234437586210586553590`. -/
def branch6523 : Tr ℤ :=
  (Tr.node (4266490234437586210586553590) (Tr.node (-1617648444909166685143629407) (Tr.node (0)
    (Tr.node (0) branch6510 branch5712) (Tr.node (0) branch6511 branch6513)) (Tr.node (0)
    (Tr.node (-1019317983603697889412175130) branch6321 branch6124) (Tr.node (0) branch6323
    branch6515))) (Tr.node (0) (Tr.node (2034600153266951244395381838) (Tr.node
    (1295194003527336860670194008) branch6517 branch6518) (Tr.node (0) branch6326 branch6520))
    (Tr.node (0) (Tr.node (-1160540239487607908660540241) branch6328 branch6521) (Tr.node (0)
    branch6329 branch6522))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `122549019607843137254901960`. -/
def branch6524 : Tr ℤ :=
  (Tr.node (122549019607843137254901960) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `921201814058956916099773244`. -/
def branch6525 : Tr ℤ :=
  (Tr.node (921201814058956916099773244) (Tr.node (-584502338009352037408149633) (Tr.node
    (355113636363636363636363636) (Tr.node (227479526842584167424931756) .nil .nil) (Tr.node (0)
    branch6524 .nil)) (Tr.node (0) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch5344 .nil))) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (-281056773468240584598088813) .nil .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0)
    (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6526 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-632440476190476190476190477) (Tr.node (353107344632768361581920904)
    (Tr.node (-186011904761904761904761904) .nil .nil) (Tr.node (0) branch6134 .nil)) (Tr.node
    (0) (Tr.node (-358422939068100358422939068) .nil .nil) (Tr.node (0) branch5149 .nil)))
    (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node (-302846759539672925499697153)
    .nil .nil) (Tr.node (0) branch5725 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `133333333333333333333333333`. -/
def branch6527 : Tr ℤ :=
  (Tr.node (133333333333333333333333333) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6528 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-746471226927252985884907709) (Tr.node (-457875457875457875457875458)
    (Tr.node (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5151 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch4560 .nil))
    (Tr.node (0) (Tr.node (405844155844155844155844155) branch6527 .nil) (Tr.node (0) branch4551
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-921539250620883273944498436`. -/
def branch6529 : Tr ℤ :=
  (Tr.node (-921539250620883273944498436) (Tr.node (-651041666666666666666666667) (Tr.node
    (390625000000000000000000000) (Tr.node (-257864878803506962351727694) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (568181818181818181818181818) (Tr.node (247279920870425321463897131)
    .nil .nil) (Tr.node (0) branch5730 .nil)) (Tr.node (0) (Tr.node
    (-426985482493595217762596071) .nil .nil) (Tr.node (0) branch4759 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `141402714932126696832579185`. -/
def branch6530 : Tr ℤ :=
  (Tr.node (141402714932126696832579185) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6531 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) .nil .nil)
    (Tr.node (0) branch5933 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4951 .nil))) (Tr.node (0)
    (Tr.node (-549278091650973006905210296) (Tr.node (-321543408360128617363344051) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) branch6530 .nil) (Tr.node (0)
    branch4555 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6532 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-645539906103286384976525823) (Tr.node (-432525951557093425605536332)
    (Tr.node (250000000000000000000000000) .nil .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (271739130434782608695652173) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-456871345029239766081871345) (Tr.node (267094017094017094017094017) .nil .nil) (Tr.node (0)
    branch5733 .nil)) (Tr.node (0) (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-113636363636363636363636363`. -/
def branch6533 : Tr ℤ :=
  (Tr.node (-113636363636363636363636363) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6534 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) (Tr.node (0) branch6140 .nil)) (Tr.node (0)
    (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4955 .nil))) (Tr.node
    (0) (Tr.node (-533211456429006703229737965) .nil (Tr.node (0) branch5546 .nil)) (Tr.node (0)
    (Tr.node (450450450450450450450450450) branch6533 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-159286396941701178719337368`. -/
def branch6535 : Tr ℤ :=
  (Tr.node (-159286396941701178719337368) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6536 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-828598484848484848484848484) (Tr.node (-449101796407185628742514970)
    .nil (Tr.node (0) branch6143 .nil)) (Tr.node (0) (Tr.node (-371195248700816629547141796) .nil
    .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0) (Tr.node (462962962962962962962962963)
    (Tr.node (259605399792315680166147455) .nil .nil) (Tr.node (0) branch4966 .nil)) (Tr.node (0)
    (Tr.node (343406593406593406593406593) branch6535 .nil) (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6537 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795717592592592592592592595) (Tr.node (459558823529411764705882353)
    (Tr.node (268528464017185821697099892) .nil .nil) (Tr.node (0) branch5940 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (305250305250305250305250305) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-365141187925998052580331061) branch4914 .nil) (Tr.node (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6538 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2112846465486556635790725896) (Tr.node (-1171411668598658844672360437)
    (Tr.node (-996808143547273982056590755) branch6525 branch6526) (Tr.node (0) branch6333
    branch6528)) (Tr.node (0) (Tr.node (-1963368345632600018564930849) branch6335 branch6336)
    (Tr.node (0) branch6529 branch6531))) (Tr.node (0) (Tr.node (2458747152143133201091189045)
    (Tr.node (-831729998396665063331730003) branch6338 branch6532) (Tr.node (0) branch6339
    branch6534)) (Tr.node (0) (Tr.node (1583981853307511202248044356) branch6142 branch6536)
    (Tr.node (0) branch6145 branch6537))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `885076252723311546840958607`. -/
def branch6539 : Tr ℤ :=
  (Tr.node (885076252723311546840958607) (Tr.node (0) (Tr.node (339059674502712477396021700)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (271444082519001085776330076) .nil .nil) (Tr.node (0) branch5550 .nil))) (Tr.node (0)
    (Tr.node (446428571428571428571428572) .nil .nil) (Tr.node (0) (Tr.node
    (-274122807017543859649122807) .nil .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6540 : Tr ℤ :=
  (Tr.node (0) (Tr.node (835298742138364779874213837) (Tr.node (-452352231604342581423401689)
    (Tr.node (148809523809523809523809523) .nil .nil) (Tr.node (0) branch5169 .nil)) (Tr.node (0)
    (Tr.node (325520833333333333333333333) .nil .nil) (Tr.node (0) branch5159 .nil))) (Tr.node
    (0) (Tr.node (543478260869565217391304348) (Tr.node (300480769230769230769230769) .nil .nil)
    (Tr.node (0) branch5552 .nil)) (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0)
    branch4564 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6541 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-657894736842105263157894738) (Tr.node (0) (Tr.node
    (251004016064257028112449799) .nil .nil) (Tr.node (0) branch5946 .nil)) (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) (Tr.node (0) branch4966 .nil))) (Tr.node (0)
    (Tr.node (506365740740740740740740742) (Tr.node (-208333333333333333333333333) .nil .nil)
    (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (394944707740916271721958925) .nil .nil)
    (Tr.node (0) branch4568 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `91374269005847953216374269`. -/
def branch6542 : Tr ℤ :=
  (Tr.node (91374269005847953216374269) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `732774170274170274170274171`. -/
def branch6543 : Tr ℤ :=
  (Tr.node (732774170274170274170274171) (Tr.node (631313131313131313131313131) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) .nil .nil) (Tr.node (0) branch6542 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5364 .nil))) (Tr.node (0) (Tr.node (500000000000000000000000000)
    (Tr.node (234741784037558685446009389) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0)
    (Tr.node (-396510705789056304520222045) .nil .nil) (Tr.node (0) branch4968 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6544 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-427594070695553021664766248) (Tr.node
    (-171703296703296703296703296) .nil .nil) (Tr.node (0) branch6153 .nil)) (Tr.node (0)
    (Tr.node (-359971202303815694744420446) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (437937937937937937937937938) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) (Tr.node (0) branch4589
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6545 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-761351052048726467331118495) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) .nil .nil) (Tr.node (0) branch6156 .nil)) (Tr.node (0)
    (Tr.node (282805429864253393665158371) .nil .nil) (Tr.node (0) branch4597 .nil))) (Tr.node
    (0) (Tr.node (-482253086419753086419753086) (Tr.node (303030303030303030303030303) .nil .nil)
    (Tr.node (0) branch5557 .nil)) (Tr.node (0) (Tr.node (-467726847521047708138447146)
    branch5648 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-842044134727061556329849015`. -/
def branch6546 : Tr ℤ :=
  (Tr.node (-842044134727061556329849015) (Tr.node (676406926406926406926406926) (Tr.node
    (320512820512820512820512821) .nil (Tr.node (0) branch6049 .nil)) (Tr.node (0) (Tr.node
    (-336700336700336700336700336) .nil .nil) (Tr.node (0) branch5367 .nil))) (Tr.node (0)
    (Tr.node (-523012552301255230125523013) .nil (Tr.node (0) branch5705 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `119047619047619047619047619`. -/
def branch6547 : Tr ℤ :=
  (Tr.node (119047619047619047619047619) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6548 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (443262411347517730496453900)
    (Tr.node (257997936016511867905056759) .nil .nil) (Tr.node (0) branch6159 .nil)) (Tr.node (0)
    (Tr.node (-368459837877671333824613117) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (450102880658436213991769548) .nil (Tr.node (0) branch5559 .nil)) (Tr.node (0) (Tr.node
    (434027777777777777777777777) branch6547 .nil) (Tr.node (0) branch4573 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `156250000000000000000000000`. -/
def branch6549 : Tr ℤ :=
  (Tr.node (156250000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6550 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (418526785714285714285714286) .nil
    (Tr.node (0) branch5952 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil
    .nil) (Tr.node (0) branch4973 .nil))) (Tr.node (0) (Tr.node (-555555555555555555555555556)
    (Tr.node (304878048780487804878048780) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (361271676300578034682080924) branch6549 .nil) (Tr.node (0) branch4576 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6551 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2454993797153008036002999703) (Tr.node (0) (Tr.node
    (1209372637944066515495086926) branch6539 branch6148) (Tr.node (0) branch6342 branch6540))
    (Tr.node (0) (Tr.node (1361911723753829016986911725) branch6344 branch6345) (Tr.node (0)
    branch6346 branch6541))) (Tr.node (0) (Tr.node (-1412217071283895523495155089) (Tr.node
    (1131572420634920634920634923) branch6543 branch6544) (Tr.node (0) branch6347 branch6545))
    (Tr.node (0) (Tr.node (0) branch6546 branch6548) (Tr.node (0) branch6349 branch6550))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-163345311989545900032669062`. -/
def branch6552 : Tr ℤ :=
  (Tr.node (-163345311989545900032669062) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `952743902439024390243902440`. -/
def branch6553 : Tr ℤ :=
  (Tr.node (952743902439024390243902440) (Tr.node (-434027777777777777777777779) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) .nil .nil) (Tr.node (0) branch6552 .nil)) (Tr.node
    (0) (Tr.node (-327868852459016393442622950) .nil .nil) (Tr.node (0) branch5370 .nil)))
    (Tr.node (0) (Tr.node (462962962962962962962962963) (Tr.node (210437710437710437710437710)
    .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (378787878787878787878787878)
    .nil .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6554 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444446) (Tr.node (403225806451612903225806452)
    (Tr.node (239463601532567049808429118) .nil .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5167 .nil))) (Tr.node (0) (Tr.node (496031746031746031746031746)
    (Tr.node (251762336354481369587109768) .nil .nil) (Tr.node (0) branch5752 .nil)) (Tr.node (0)
    (Tr.node (-438212094653812445223488168) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `119961612284069097888675623`. -/
def branch6555 : Tr ℤ :=
  (Tr.node (119961612284069097888675623) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6556 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-741639697950377562028047467) (Tr.node (456204379562043795620437956)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch6163 .nil)) (Tr.node
    (0) (Tr.node (-283446712018140589569160997) .nil .nil) (Tr.node (0) branch5169 .nil)))
    (Tr.node (0) (Tr.node (-516224188790560471976401181) .nil .nil) (Tr.node (0) (Tr.node
    (-464252553389043639740018570) branch6555 .nil) (Tr.node (0) branch4580 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `134625740441572428648357565`. -/
def branch6557 : Tr ℤ :=
  (Tr.node (134625740441572428648357565) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6558 : Tr ℤ :=
  (Tr.node (0) (Tr.node (781250000000000000000000001) (Tr.node (446428571428571428571428572) .nil
    (Tr.node (0) branch5961 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4979 .nil))) (Tr.node (0)
    (Tr.node (-578703703703703703703703703) (Tr.node (293427230046948356807511737) .nil .nil)
    (Tr.node (0) branch5565 .nil)) (Tr.node (0) (Tr.node (-358851674641148325358851675)
    branch6557 .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `949694113756613756613756617`. -/
def branch6559 : Tr ℤ :=
  (Tr.node (949694113756613756613756617) (Tr.node (0) (Tr.node (334224598930481283422459893)
    (Tr.node (-202922077922077922077922077) .nil .nil) (Tr.node (0) branch6358 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5378 .nil))) (Tr.node (0) (Tr.node (-496031746031746031746031746)
    (Tr.node (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5757 .nil)) (Tr.node (0)
    (Tr.node (-420521446593776282590412111) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-160823415889353489868124798`. -/
def branch6560 : Tr ℤ :=
  (Tr.node (-160823415889353489868124798) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6561 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-465838509316770186335403726) (Tr.node
    (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (-379650721336370539104024297) .nil .nil) (Tr.node (0) branch4573 .nil))) (Tr.node
    (0) (Tr.node (-531268973891924711596842745) (Tr.node (-243664717348927875243664717) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch6560 .nil) (Tr.node
    (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6562 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (390625000000000000000000000) .nil
    .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0) branch5178
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-311526479750778816199376947) .nil .nil) (Tr.node
    (0) branch5568 .nil)) (Tr.node (0) (Tr.node (-347222222222222222222222222) branch6213 .nil)
    (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-106292517006802721088435374`. -/
def branch6563 : Tr ℤ :=
  (Tr.node (-106292517006802721088435374) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6564 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-718390804597701149425287359) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) .nil .nil) (Tr.node (0) branch5967 .nil)) (Tr.node
    (0) (Tr.node (339673913043478260869565217) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-564152159896840747904577692) (Tr.node (-223214285714285714285714285) .nil .nil) (Tr.node
    (0) branch5285 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0) branch4593
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6565 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2028891624246098064857132674) (Tr.node (-2627924141424689670303705398)
    (Tr.node (-979768688102021435354768689) branch6553 branch6554) (Tr.node (0) branch6353
    branch6556)) (Tr.node (0) (Tr.node (0) branch6165 branch6354) (Tr.node (0) branch5960
    branch6558))) (Tr.node (0) (Tr.node (-1465970426321969316076976121) (Tr.node
    (1256492180205415499533146597) branch6357 branch6168) (Tr.node (0) branch6559 branch6561))
    (Tr.node (0) (Tr.node (-1096766399970061297292418577) branch5965 branch6562) (Tr.node (0)
    branch6360 branch6564))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6566 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-519652305366591080876795164) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5741 .nil)) (Tr.node (0)
    (Tr.node (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (468750000000000000000000000) (Tr.node (-205592105263157894736842105) .nil .nil) (Tr.node (0)
    branch4796 .nil)) (Tr.node (0) (Tr.node (-413564929693961952026468155) .nil .nil) (Tr.node
    (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-159795461808884627676573985`. -/
def branch6567 : Tr ℤ :=
  (Tr.node (-159795461808884627676573985) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6568 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (-270416441319632233639805300) .nil .nil) (Tr.node (0) branch6176 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch5184 .nil))) (Tr.node (0) (Tr.node (548245614035087719298245614) .nil
    (Tr.node (0) branch5575 .nil)) (Tr.node (0) (Tr.node (-462534690101757631822386679)
    branch6567 .nil) (Tr.node (0) branch4597 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `147754137115839243498817966`. -/
def branch6569 : Tr ℤ :=
  (Tr.node (147754137115839243498817966) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6570 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-819830246913580246913580248) (Tr.node (393081761006289308176100629)
    (Tr.node (-179597701149425287356321839) .nil .nil) (Tr.node (0) branch4878 .nil)) (Tr.node
    (0) (Tr.node (-383141762452107279693486590) .nil .nil) (Tr.node (0) branch4990 .nil)))
    (Tr.node (0) (Tr.node (511695906432748538011695907) (Tr.node (-320307495195387572069186418)
    .nil .nil) (Tr.node (0) branch5580 .nil)) (Tr.node (0) (Tr.node (0) branch6569 .nil) (Tr.node
    (0) branch4601 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6571 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-182748538011695906432748538) .nil .nil)
    (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node (307503075030750307503075030) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (434027777777777777777777779) (Tr.node
    (-310752019888129272840273461) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) branch6063 .nil) (Tr.node (0) branch4606 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1345486111111111111111111114`. -/
def branch6572 : Tr ℤ :=
  (Tr.node (-1345486111111111111111111114) (Tr.node (659282700421940928270042195) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) .nil .nil) (Tr.node (0) branch6375 .nil)) (Tr.node
    (0) (Tr.node (-352858151023288637967537050) .nil .nil) (Tr.node (0) branch5192 .nil)))
    (Tr.node (0) (Tr.node (-577812018489984591679506933) (Tr.node (-186011904761904761904761904)
    .nil .nil) (Tr.node (0) branch5770 .nil)) (Tr.node (0) (Tr.node (393081761006289308176100628)
    .nil .nil) (Tr.node (0) branch4798 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `158127767235926628716002530`. -/
def branch6573 : Tr ℤ :=
  (Tr.node (158127767235926628716002530) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6574 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-482625482625482625482625483) (Tr.node
    (256937307297019527235354573) .nil .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node
    (290697674418604651162790697) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (598659003831417624521072797) (Tr.node (-323624595469255663430420711) .nil .nil) (Tr.node (0)
    branch5275 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6573 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2951766810184844340471172449`. -/
def branch6575 : Tr ℤ :=
  (Tr.node (-2951766810184844340471172449) (Tr.node (0) (Tr.node (-1226137623875389341686663942)
    (Tr.node (-947379640561458743276925099) branch6362 branch6175) (Tr.node (0) branch6566
    branch6568)) (Tr.node (0) (Tr.node (1510830026455026455026455029) branch6365 branch6366)
    (Tr.node (0) branch6368 branch6570))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1371941137566137566137566140) branch6370 branch5583) (Tr.node (0) branch6372 branch6183))
    (Tr.node (0) (Tr.node (1604743128865935883479743133) branch6374 branch6571) (Tr.node (0)
    branch6572 branch6574))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-163559044815178279358848544`. -/
def branch6576 : Tr ℤ :=
  (Tr.node (-163559044815178279358848544) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `704887218045112781954887218`. -/
def branch6577 : Tr ℤ :=
  (Tr.node (704887218045112781954887218) (Tr.node (627510040160642570281124498) (Tr.node
    (-371655104063429137760158573) (Tr.node (-153186274509803921568627450) .nil .nil) (Tr.node
    (0) branch6576 .nil)) (Tr.node (0) (Tr.node (-328731097961867192636423405) .nil .nil)
    (Tr.node (0) branch5392 .nil))) (Tr.node (0) (Tr.node (-355113636363636363636363636) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5983 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6578 : Tr ℤ :=
  (Tr.node (0) (Tr.node (561683006535947712418300655) (Tr.node (425170068027210884353741496)
    (Tr.node (242954324586977648202137998) .nil .nil) (Tr.node (0) branch6187 .nil)) (Tr.node (0)
    (Tr.node (298685782556750298685782556) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-466666666666666666666666667) (Tr.node (-197784810126582278481012658) .nil .nil) (Tr.node
    (0) branch5773 .nil)) (Tr.node (0) (Tr.node (-439753737906772207563764291) .nil .nil)
    (Tr.node (0) branch4801 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6579 : Tr ℤ :=
  (Tr.node (0) (Tr.node (820707070707070707070707072) (Tr.node (477099236641221374045801526)
    (Tr.node (-276395798783858485351022664) .nil .nil) (Tr.node (0) branch4966 .nil)) (Tr.node
    (0) (Tr.node (-385505011565150346954510408) .nil .nil) (Tr.node (0) branch4764 .nil)))
    (Tr.node (0) (Tr.node (479714912280701754385964913) .nil (Tr.node (0) branch5595 .nil))
    (Tr.node (0) (Tr.node (-360230547550432276657060518) branch5760 .nil) (Tr.node (0) branch4611
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `140765765765765765765765765`. -/
def branch6580 : Tr ℤ :=
  (Tr.node (140765765765765765765765765) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6581 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-792964244521337946943483276) (Tr.node (-468164794007490636704119850)
    (Tr.node (264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5003 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-318674314850223072020395156) .nil
    .nil) (Tr.node (0) branch5598 .nil)) (Tr.node (0) (Tr.node (-473036896877956480605487228)
    branch6580 .nil) (Tr.node (0) branch4616 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1178075396825396825396825398`. -/
def branch6582 : Tr ℤ :=
  (Tr.node (-1178075396825396825396825398) (Tr.node (-527033730158730158730158731) (Tr.node
    (365497076023391812865497076) .nil (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) .nil .nil) (Tr.node (0) branch5399 .nil))) (Tr.node (0)
    (Tr.node (-531914893617021276595744681) (Tr.node (-289184499710815500289184499) .nil .nil)
    (Tr.node (0) branch5990 .nil)) (Tr.node (0) (Tr.node (307881773399014778325123152) .nil .nil)
    (Tr.node (0) branch4810 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `135501355013550135501355013`. -/
def branch6583 : Tr ℤ :=
  (Tr.node (135501355013550135501355013) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6584 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (462962962962962962962962963) (Tr.node
    (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch4813 .nil)) (Tr.node (0)
    (Tr.node (360750360750360750360750360) .nil .nil) (Tr.node (0) branch4501 .nil))) (Tr.node
    (0) (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (365497076023391812865497076) branch6583 .nil) (Tr.node (0) branch4401 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6585 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3485133587041698372712565801) (Tr.node (-1219224389765951042414089435)
    (Tr.node (0) branch6577 branch6578) (Tr.node (0) branch6379 branch6189)) (Tr.node (0)
    (Tr.node (1627468193052074631021999446) branch6380 branch6191) (Tr.node (0) branch6381
    branch6579))) (Tr.node (0) (Tr.node (2651050064782376467661787228) (Tr.node
    (-848879070528555064637538867) branch6384 branch6385) (Tr.node (0) branch6387 branch6581))
    (Tr.node (0) (Tr.node (1657048634844687476266423639) branch6582 branch6195) (Tr.node (0)
    branch6389 branch6584))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3855425847369477212137689899`. -/
def branch6586 : Tr ℤ :=
  (Tr.node (3855425847369477212137689899) (Tr.node (-5162578289667347748184662261) (Tr.node
    (-4399005748697398420315215990) (Tr.node (5072305738162199676801334615) branch6401
    branch6412) (Tr.node (0) branch6427 branch6440)) (Tr.node (0) (Tr.node
    (-3818082823566364497273621782) branch6452 branch6465) (Tr.node (0) branch6475 branch6486)))
    (Tr.node (0) (Tr.node (-4817813860530445616204619805) (Tr.node
    (-2957601023243912768132312059) branch6497 branch6508) (Tr.node (0) branch6523 branch6538))
    (Tr.node (0) (Tr.node (0) branch6551 branch6565) (Tr.node (0) branch6575 branch6585))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6587 : Tr ℤ :=
  (Tr.node (0) (Tr.node (545634920634920634920634922) (Tr.node (0) (Tr.node
    (238095238095238095238095238) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (295508274231678486997635933) .nil .nil) (Tr.node (0) branch5008 .nil))) (Tr.node (0)
    (Tr.node (-455729166666666666666666667) (Tr.node (225225225225225225225225225) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4621 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6588 : Tr ℤ :=
  (Tr.node (0) (Tr.node (603070175438596491228070176) (Tr.node (395569620253164556962025317) .nil
    .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch5013
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) (Tr.node
    (0) branch4560 .nil)) (Tr.node (0) (Tr.node (-446428571428571428571428571) branch6325 .nil)
    (Tr.node (0) branch4408 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `897266313932980599647266316`. -/
def branch6589 : Tr ℤ :=
  (Tr.node (897266313932980599647266316) (Tr.node (636990407673860911270983215) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) .nil .nil) (Tr.node (0)
    branch6203 .nil)) (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node
    (0) branch5212 .nil))) (Tr.node (0) (Tr.node (520833333333333333333333333) (Tr.node
    (-294811320754716981132075471) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch6569 .nil)
    (Tr.node (0) branch4626 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6590 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (239463601532567049808429118) .nil .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) (Tr.node
    (366568914956011730205278592) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-536151960784313725490196079) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4703 .nil)) (Tr.node (0) (Tr.node (-355113636363636363636363636) branch6396 .nil)
    (Tr.node (0) branch4411 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-157035175879396984924623115`. -/
def branch6591 : Tr ℤ :=
  (Tr.node (-157035175879396984924623115) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6592 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-426136363636363636363636364) .nil (Tr.node (0) branch5999
    .nil)) (Tr.node (0) .nil (Tr.node (0) branch5016 .nil))) (Tr.node (0) (Tr.node
    (441919191919191919191919192) (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0)
    branch5607 .nil)) (Tr.node (0) (Tr.node (329815303430079155672823218) branch6591 .nil)
    (Tr.node (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-96006144393241167434715821`. -/
def branch6593 : Tr ℤ :=
  (Tr.node (-96006144393241167434715821) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6594 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-530478395061728395061728397) (Tr.node (-365497076023391812865497076)
    (Tr.node (211505922165820642978003384) .nil .nil) (Tr.node (0) branch6206 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-190548780487804878048780487) .nil .nil) (Tr.node (0) branch4415 .nil)) (Tr.node (0)
    (Tr.node (-416666666666666666666666666) branch6593 .nil) (Tr.node (0) branch4629 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6595 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-753837719298245614035087720) (Tr.node (400641025641025641025641026)
    (Tr.node (251509054325955734406438631) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5018 .nil))) (Tr.node (0) (Tr.node (557040998217468805704099822)
    (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch5338 .nil)) (Tr.node
    (0) (Tr.node (-349813432835820895522388060) branch5856 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6596 : Tr ℤ :=
  (Tr.node (0) (Tr.node (616039426523297491039426524) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6003 .nil)) (Tr.node (0)
    (Tr.node (-367647058823529411764705882) .nil .nil) (Tr.node (0) branch5020 .nil))) (Tr.node
    (0) (Tr.node (0) .nil (Tr.node (0) branch5409 .nil)) (Tr.node (0) (Tr.node
    (-452898550724637681159420289) branch6176 .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `151515151515151515151515151`. -/
def branch6597 : Tr ℤ :=
  (Tr.node (151515151515151515151515151) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1085364701436130007558578988`. -/
def branch6598 : Tr ℤ :=
  (Tr.node (1085364701436130007558578988) (Tr.node (530478395061728395061728397) (Tr.node
    (-411184210526315789473684211) .nil (Tr.node (0) branch6209 .nil)) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) .nil .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (-520833333333333333333333333) (Tr.node (-297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch5611 .nil)) (Tr.node (0) (Tr.node (356125356125356125356125356) branch6597
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2243319121583722889868472028`. -/
def branch6599 : Tr ℤ :=
  (Tr.node (-2243319121583722889868472028) (Tr.node (0) (Tr.node (-1128197802745500113921166555)
    (Tr.node (-1455026455026455026455026457) branch6392 branch6587) (Tr.node (0) branch6393
    branch6395)) (Tr.node (0) (Tr.node (-966228505291005291005291009) branch6202 branch6588)
    (Tr.node (0) branch6589 branch6590))) (Tr.node (0) (Tr.node (1937965713515831695531419230)
    (Tr.node (-874698837868480725623582769) branch6398 branch6592) (Tr.node (0) branch6594
    branch6595)) (Tr.node (0) (Tr.node (1556867670720009901296451009) branch6208 branch6596)
    (Tr.node (0) branch6598 branch6211))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6600 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-609485815602836879432624115) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) .nil .nil) (Tr.node (0) branch6006 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch5025 .nil))) (Tr.node (0) (Tr.node (493680884676145339652448657) (Tr.node
    (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0)
    (Tr.node (-437062937062937062937062937) branch5464 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6601 : Tr ℤ :=
  (Tr.node (0) (Tr.node (810185185185185185185185185) (Tr.node (0) (Tr.node
    (225225225225225225225225225) .nil .nil) (Tr.node (0) branch6009 .nil)) (Tr.node (0) (Tr.node
    (-374251497005988023952095808) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (548245614035087719298245614) (Tr.node (235404896421845574387947269) .nil .nil) (Tr.node (0)
    branch5415 .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) .nil .nil) (Tr.node (0)
    branch4421 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-799162257495590828924162259`. -/
def branch6602 : Tr ℤ :=
  (Tr.node (-799162257495590828924162259) (Tr.node (578703703703703703703703704) (Tr.node
    (332446808510638297872340425) (Tr.node (-187687687687687687687687687) .nil .nil) (Tr.node (0)
    branch5869 .nil)) (Tr.node (0) (Tr.node (250501002004008016032064128) .nil .nil) (Tr.node (0)
    branch4448 .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (274122807017543859649122807) .nil .nil) (Tr.node (0) branch5799 .nil)) (Tr.node (0) (Tr.node
    (386996904024767801857585139) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6603 : Tr ℤ :=
  (Tr.node (0) (Tr.node (769927536231884057971014494) (Tr.node (416666666666666666666666667)
    (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch6011 .nil)) (Tr.node
    (0) (Tr.node (304136253041362530413625304) .nil .nil) (Tr.node (0) branch5029 .nil)))
    (Tr.node (0) (Tr.node (441919191919191919191919192) (Tr.node (289351851851851851851851851)
    .nil .nil) (Tr.node (0) branch5417 .nil)) (Tr.node (0) (Tr.node (0) branch5157 .nil) (Tr.node
    (0) branch4423 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-101461038961038961038961038`. -/
def branch6604 : Tr ℤ :=
  (Tr.node (-101461038961038961038961038) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1098078120136943666355431065`. -/
def branch6605 : Tr ℤ :=
  (Tr.node (1098078120136943666355431065) (Tr.node (635162601626016260162601626) (Tr.node
    (407166123778501628664495114) .nil (Tr.node (0) branch6217 .nil)) (Tr.node (0) (Tr.node
    (304878048780487804878048780) .nil .nil) (Tr.node (0) branch5221 .nil))) (Tr.node (0)
    (Tr.node (-564759036144578313253012048) .nil (Tr.node (0) branch4867 .nil)) (Tr.node (0)
    (Tr.node (-425170068027210884353741496) branch6604 .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-112612612612612612612612612`. -/
def branch6606 : Tr ℤ :=
  (Tr.node (-112612612612612612612612612) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6607 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-636574074074074074074074074) (Tr.node (-372023809523809523809523809)
    (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0) branch6014 .nil)) (Tr.node (0)
    (Tr.node (-361271676300578034682080924) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-473484848484848484848484849) (Tr.node (228519195612431444241316270) .nil .nil) (Tr.node (0)
    branch4968 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687830) branch6606 .nil)
    (Tr.node (0) branch4638 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `893829754123871770930594464`. -/
def branch6608 : Tr ℤ :=
  (Tr.node (893829754123871770930594464) (Tr.node (0) (Tr.node (-400641025641025641025641026)
    (Tr.node (-255102040816326530612244897) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) .nil .nil) (Tr.node (0) branch5226 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-293427230046948356807511737) .nil .nil) (Tr.node (0) branch5221
    .nil)) (Tr.node (0) (Tr.node (-419463087248322147651006711) branch5265 .nil) (Tr.node (0)
    branch4640 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1060267857142857142857142859`. -/
def branch6609 : Tr ℤ :=
  (Tr.node (-1060267857142857142857142859) (Tr.node (-502558479532163742690058480) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) (Tr.node (0) branch6220 .nil)) (Tr.node (0)
    (Tr.node (308641975308641975308641975) .nil .nil) (Tr.node (0) branch5228 .nil))) (Tr.node
    (0) (Tr.node (-526685393258426966292134832) (Tr.node (-198412698412698412698412698) .nil
    .nil) (Tr.node (0) branch5805 .nil)) (Tr.node (0) (Tr.node (-408496732026143790849673202)
    .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `129802699896157840083073727`. -/
def branch6610 : Tr ℤ :=
  (Tr.node (129802699896157840083073727) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-842889239028944911297852478`. -/
def branch6611 : Tr ℤ :=
  (Tr.node (-842889239028944911297852478) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (-161498708010335917312661498) .nil .nil) (Tr.node (0) branch6222 .nil)) (Tr.node
    (0) (Tr.node (333333333333333333333333333) .nil .nil) (Tr.node (0) branch4528 .nil)))
    (Tr.node (0) (Tr.node (-411184210526315789473684211) (Tr.node (-299043062200956937799043062)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (322997416020671834625322997) branch6610 .nil)
    (Tr.node (0) branch4644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6612 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1913788333983366995833811748) (Tr.node (1911838466114781904255588468)
    (Tr.node (-955274470899470899470899473) branch6403 branch6600) (Tr.node (0) branch6404
    branch6601)) (Tr.node (0) (Tr.node (0) branch6602 branch6603) (Tr.node (0) branch6605
    branch6405))) (Tr.node (0) (Tr.node (-1376422508497685767235352778) (Tr.node (0) branch6219
    branch6607) (Tr.node (0) branch6608 branch6016)) (Tr.node (0) (Tr.node
    (1591816617662482324136459477) branch6609 branch6408) (Tr.node (0) branch6611 branch6411))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6613 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-614872685185185185185185186) (Tr.node (-420403587443946188340807175)
    (Tr.node (195618153364632237871674491) .nil .nil) (Tr.node (0) branch6020 .nil)) (Tr.node (0)
    (Tr.node (310945273631840796019900497) .nil .nil) (Tr.node (0) branch5037 .nil))) (Tr.node
    (0) (Tr.node (434027777777777777777777779) (Tr.node (-301204819277108433734939759) .nil .nil)
    (Tr.node (0) branch5621 .nil)) (Tr.node (0) (Tr.node (0) branch5436 .nil) (Tr.node (0)
    branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `128998968008255933952528379`. -/
def branch6614 : Tr ℤ :=
  (Tr.node (128998968008255933952528379) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-768213268213268213268213270`. -/
def branch6615 : Tr ℤ :=
  (Tr.node (-768213268213268213268213270) (Tr.node (-556229773462783171521035600) (Tr.node
    (-405844155844155844155844156) (Tr.node (-198412698412698412698412698) .nil .nil) (Tr.node
    (0) branch6229 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5234 .nil))) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (277777777777777777777777777) .nil .nil) (Tr.node (0)
    branch5626 .nil)) (Tr.node (0) (Tr.node (369822485207100591715976331) branch6614 .nil)
    (Tr.node (0) branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-157232704402515723270440251`. -/
def branch6616 : Tr ℤ :=
  (Tr.node (-157232704402515723270440251) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6617 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-629578754578754578754578756) (Tr.node (400641025641025641025641026)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6026 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778)
    (Tr.node (287356321839080459770114942) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node (0)
    (Tr.node (422297297297297297297297297) branch6616 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `142857142857142857142857142`. -/
def branch6618 : Tr ℤ :=
  (Tr.node (142857142857142857142857142) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6619 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-398936170212765957446808510) (Tr.node
    (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-344352617079889807162534435) .nil .nil) (Tr.node (0) branch5239 .nil))) (Tr.node (0)
    (Tr.node (-548245614035087719298245614) (Tr.node (243664717348927875243664717) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (313283208020050125313283208) branch6618 .nil) (Tr.node (0)
    branch4654 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6620 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-763888888888888888888888890) (Tr.node (461254612546125461254612546)
    (Tr.node (-272331154684095860566448801) .nil .nil) (Tr.node (0) branch6028 .nil)) (Tr.node
    (0) (Tr.node (-377643504531722054380664652) .nil .nil) (Tr.node (0) branch4844 .nil)))
    (Tr.node (0) (Tr.node (476579520697167755991285404) .nil (Tr.node (0) branch5285 .nil))
    (Tr.node (0) (Tr.node (-252016129032258064516129032) branch5839 .nil) (Tr.node (0) branch4441
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `939849624060150375939849624`. -/
def branch6621 : Tr ℤ :=
  (Tr.node (939849624060150375939849624) (Tr.node (-498188405797101449275362321) (Tr.node
    (367647058823529411764705883) (Tr.node (231910946196660482374768089) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 .nil)) (Tr.node (0) (Tr.node
    (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `116713352007469654528478057`. -/
def branch6622 : Tr ℤ :=
  (Tr.node (116713352007469654528478057) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6623 : Tr ℤ :=
  (Tr.node (0) (Tr.node (639619883040935672514619883) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-575153374233128834355828221) (Tr.node (223613595706618962432915921) .nil .nil) (Tr.node (0)
    branch5630 .nil)) (Tr.node (0) (Tr.node (396825396825396825396825396) branch6622 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2069653380219726720799018273`. -/
def branch6624 : Tr ℤ :=
  (Tr.node (-2069653380219726720799018273) (Tr.node (2499474208461416460065834935) (Tr.node
    (1669959260876658537477250931) (Tr.node (1252480158730158730158730160) branch6414 branch6613)
    (Tr.node (0) branch6415 branch6417)) (Tr.node (0) (Tr.node (1462093573988735279057859707)
    branch6227 branch6228) (Tr.node (0) branch6615 branch6419))) (Tr.node (0) (Tr.node
    (1955148074448192627892351594) (Tr.node (1215653559403559403559403563) branch6420 branch6617)
    (Tr.node (0) branch6619 branch6620)) (Tr.node (0) (Tr.node (-995748442078081967278643179)
    branch6621 branch6424) (Tr.node (0) branch6623 branch6426))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-622072599531615925058548011`. -/
def branch6625 : Tr ℤ :=
  (Tr.node (-622072599531615925058548011) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch6243 .nil)) (Tr.node (0)
    (Tr.node (299760191846522781774580335) .nil .nil) (Tr.node (0) branch5244 .nil))) (Tr.node
    (0) (Tr.node (-496031746031746031746031746) (Tr.node (-280898876404494382022471910) .nil
    .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4851 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-158428390367553865652724968`. -/
def branch6626 : Tr ℤ :=
  (Tr.node (-158428390367553865652724968) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6627 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047619) (Tr.node (405844155844155844155844156) .nil
    (Tr.node (0) branch6037 .nil)) .nil) (Tr.node (0) (Tr.node (523450586264656616415410385)
    (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0)
    (Tr.node (375375375375375375375375375) branch6626 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1099812610229276895943562612`. -/
def branch6628 : Tr ℤ :=
  (Tr.node (1099812610229276895943562612) (Tr.node (655864197530864197530864198) (Tr.node
    (-409388646288209606986899564) .nil (Tr.node (0) branch6237 .nil)) (Tr.node (0) (Tr.node
    (291375291375291375291375291) .nil .nil) (Tr.node (0) branch5249 .nil))) (Tr.node (0)
    (Tr.node (-568181818181818181818181818) (Tr.node (-234962406015037593984962406) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch5856 .nil) (Tr.node (0)
    branch4662 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-157629255989911727616645649`. -/
def branch6629 : Tr ℤ :=
  (Tr.node (-157629255989911727616645649) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6630 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (359195402298850574712643678) (Tr.node
    (-182215743440233236151603498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0)
    (Tr.node (-476579520697167755991285404) (Tr.node (-305623471882640586797066014) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch6629 .nil) (Tr.node (0)
    branch4452 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6631 : Tr ℤ :=
  (Tr.node (0) (Tr.node (707304526748971193415637861) (Tr.node (-466417910447761194029850747)
    (Tr.node (-210437710437710437710437710) .nil .nil) (Tr.node (0) branch6040 .nil)) (Tr.node
    (0) (Tr.node (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859 .nil)))
    (Tr.node (0) (Tr.node (-563063063063063063063063063) (Tr.node (277777777777777777777777777)
    .nil .nil) (Tr.node (0) branch5278 .nil)) (Tr.node (0) (Tr.node (326655052264808362369337979)
    branch6046 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-868431337181337181337181340`. -/
def branch6632 : Tr ℤ :=
  (Tr.node (-868431337181337181337181340) (Tr.node (0) (Tr.node (363372093023255813953488372)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) .nil .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5642
    .nil)) (Tr.node (0) (Tr.node (-432525951557093425605536332) branch6597 .nil) (Tr.node (0)
    branch4668 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6633 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3164597786114370522027489188) (Tr.node (-1148884521125607713044045815)
    (Tr.node (-1600735780423280423280423283) branch6625 branch6035) (Tr.node (0) branch6429
    branch6431)) (Tr.node (0) (Tr.node (-1071627481401917492143056054) branch6235 branch6627)
    (Tr.node (0) branch6628 branch6433))) (Tr.node (0) (Tr.node (-1597333063527704938315588916)
    (Tr.node (-823412698412698412698412701) branch6241 branch6630) (Tr.node (0) branch6435
    branch6631)) (Tr.node (0) (Tr.node (0) branch6244 branch6437) (Tr.node (0) branch6632
    branch6439))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6634 : Tr ℤ :=
  (Tr.node (0) (Tr.node (662878787878787878787878788) (Tr.node (-419463087248322147651006711)
    (Tr.node (-198412698412698412698412698) .nil .nil) (Tr.node (0) branch6046 .nil)) (Tr.node
    (0) (Tr.node (266524520255863539445628997) .nil .nil) (Tr.node (0) branch5025 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-300842358604091456077015643) .nil .nil) (Tr.node (0)
    branch5223 .nil)) (Tr.node (0) (Tr.node (0) branch4759 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-762322472848788638262322475`. -/
def branch6635 : Tr ℤ :=
  (Tr.node (-762322472848788638262322475) (Tr.node (0) (Tr.node (325520833333333333333333333)
    (Tr.node (189107413010590015128593040) .nil .nil) (Tr.node (0) branch6247 .nil)) (Tr.node (0)
    (Tr.node (-340136054421768707482993197) .nil .nil) (Tr.node (0) branch5259 .nil))) (Tr.node
    (0) (Tr.node (504032258064516129032258064) (Tr.node (-231481481481481481481481481) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6636 : Tr ℤ :=
  (Tr.node (0) (Tr.node (756766381766381766381766382) (Tr.node (-435034802784222737819025522)
    .nil .nil) (Tr.node (0) (Tr.node (350140056022408963585434173) .nil .nil) (Tr.node (0)
    branch4977 .nil))) (Tr.node (0) (Tr.node (419061302681992337164750958) (Tr.node
    (-306748466257668711656441717) .nil .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0)
    (Tr.node (-277777777777777777777777777) branch6273 .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `116063138347260909935004642`. -/
def branch6637 : Tr ℤ :=
  (Tr.node (116063138347260909935004642) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6638 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553542673107890499194847021) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) .nil .nil) (Tr.node (0) branch6251 .nil)) .nil)
    (Tr.node (0) (Tr.node (515109890109890109890109890) (Tr.node (221238938053097345132743362)
    .nil .nil) (Tr.node (0) branch5648 .nil)) (Tr.node (0) (Tr.node (396825396825396825396825396)
    branch6637 .nil) (Tr.node (0) branch4672 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-154035736290819470117067159`. -/
def branch6639 : Tr ℤ :=
  (Tr.node (-154035736290819470117067159) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-832421091041780696953110749`. -/
def branch6640 : Tr ℤ :=
  (Tr.node (-832421091041780696953110749) (Tr.node (-532945736434108527131782947) (Tr.node
    (347222222222222222222222222) (Tr.node (-254323499491353001017293997) .nil .nil) (Tr.node (0)
    branch6254 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4732 .nil))) (Tr.node (0) (Tr.node
    (545851528384279475982532751) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch6639 .nil)
    (Tr.node (0) branch4677 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1002846790890269151138716358`. -/
def branch6641 : Tr ℤ :=
  (Tr.node (1002846790890269151138716358) (Tr.node (454695767195767195767195768) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch6256 .nil)) (Tr.node (0) (Tr.node (-336473755047106325706594885) .nil .nil)
    (Tr.node (0) branch5265 .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) .nil
    (Tr.node (0) branch5844 .nil)) (Tr.node (0) (Tr.node (-406504065040650406504065040) .nil
    .nil) (Tr.node (0) branch4874 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-155569383945239576851275668`. -/
def branch6642 : Tr ℤ :=
  (Tr.node (-155569383945239576851275668) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-953987815783590431477755423`. -/
def branch6643 : Tr ℤ :=
  (Tr.node (-953987815783590431477755423) (Tr.node (-675154320987654320987654321) (Tr.node
    (385802469135802469135802469) (Tr.node (193798449612403100775193798) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-351617440225035161744022503) .nil .nil) (Tr.node (0) branch5068
    .nil))) (Tr.node (0) (Tr.node (-573394495412844036697247706) (Tr.node
    (-224014336917562724014336917) .nil .nil) (Tr.node (0) branch5653 .nil)) (Tr.node (0)
    (Tr.node (0) branch6642 .nil) (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6644 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1345828369748984259644211236) (Tr.node (1742397683422119512345076258)
    (Tr.node (-909785210380448475686570927) branch6442 branch6634) (Tr.node (0) branch6635
    branch6444)) (Tr.node (0) (Tr.node (1405423280423280423280423283) branch6249 branch6636)
    (Tr.node (0) branch6638 branch6446))) (Tr.node (0) (Tr.node (2033874829107098585348289307)
    (Tr.node (1260188760188760188760188764) branch6447 branch6448) (Tr.node (0) branch6640
    branch6449)) (Tr.node (0) (Tr.node (1611967200988582567529935955) branch6641 branch6451)
    (Tr.node (0) branch6643 branch5848))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-617015098722415795586527297`. -/
def branch6645 : Tr ℤ :=
  (Tr.node (-617015098722415795586527297) (Tr.node (540123456790123456790123457) (Tr.node
    (-369822485207100591715976331) .nil (Tr.node (0) branch6453 .nil)) (Tr.node (0) .nil (Tr.node
    (0) branch5269 .nil))) (Tr.node (0) (Tr.node (-408496732026143790849673202) (Tr.node
    (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5392 .nil)) (Tr.node (0) (Tr.node
    (-393700787401574803149606299) .nil .nil) (Tr.node (0) branch4878 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-156739811912225705329153605`. -/
def branch6646 : Tr ℤ :=
  (Tr.node (-156739811912225705329153605) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6647 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (-183823529411764705882352941) .nil .nil) (Tr.node (0) branch6058 .nil)) (Tr.node (0)
    (Tr.node (-270562770562770562770562770) .nil .nil) (Tr.node (0) branch4501 .nil))) (Tr.node
    (0) (Tr.node (-462962962962962962962962963) (Tr.node (-302297460701330108827085852) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (328083989501312335958005249) branch6646 .nil) (Tr.node (0)
    branch4682 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6648 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-739247311827956989247311829) (Tr.node (434027777777777777777777778)
    (Tr.node (-270855904658721560130010834) .nil .nil) (Tr.node (0) branch6060 .nil)) (Tr.node
    (0) (Tr.node (-244140625000000000000000000) .nil .nil) (Tr.node (0) branch4528 .nil)))
    (Tr.node (0) (Tr.node (-496031746031746031746031746) .nil (Tr.node (0) branch5461 .nil))
    (Tr.node (0) (Tr.node (289351851851851851851851852) branch5265 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `948060675883256528417818742`. -/
def branch6649 : Tr ℤ :=
  (Tr.node (948060675883256528417818742) (Tr.node (663481953290870488322717622) (Tr.node
    (352443609022556390977443609) (Tr.node (-162760416666666666666666666) .nil .nil) (Tr.node (0)
    branch4895 .nil)) (Tr.node (0) (Tr.node (320512820512820512820512820) .nil .nil) (Tr.node (0)
    branch4867 .nil))) (Tr.node (0) (Tr.node (-516528925619834710743801653) (Tr.node
    (-285714285714285714285714285) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4880
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-98736176935229067930489731`. -/
def branch6650 : Tr ℤ :=
  (Tr.node (-98736176935229067930489731) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6651 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-670077972709551656920077973) (Tr.node (438596491228070175438596491)
    (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0) branch6063 .nil)) (Tr.node (0)
    (Tr.node (-366032210834553440702781844) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch4651 .nil)) (Tr.node (0) (Tr.node (393081761006289308176100628) branch6650 .nil)
    (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1018931878306878306878306879`. -/
def branch6652 : Tr ℤ :=
  (Tr.node (1018931878306878306878306879) (Tr.node (-564449917898193760262725781) (Tr.node
    (339673913043478260869565217) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) .nil .nil) (Tr.node (0) branch5275
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) .nil .nil) (Tr.node
    (0) branch5660 .nil)) (Tr.node (0) (Tr.node (-425894378194207836456558773) branch5449 .nil)
    (Tr.node (0) branch4686 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6653 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539683) (Tr.node (411184210526315789473684211)
    (Tr.node (230627306273062730627306273) .nil .nil) (Tr.node (0) branch6065 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5076 .nil))) (Tr.node (0) (Tr.node (508130081300813008130081300) .nil
    (Tr.node (0) branch5663 .nil)) (Tr.node (0) (Tr.node (-444049733570159857904085257)
    branch5422 .nil) (Tr.node (0) branch4482 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6654 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-637755102040816326530612247) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4885 .nil))) (Tr.node
    (0) (Tr.node (461497890295358649789029536) (Tr.node (238095238095238095238095238) .nil .nil)
    (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node (322164948453608247422680413) .nil .nil)
    (Tr.node (0) branch4485 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `979662698412698412698412700`. -/
def branch6655 : Tr ℤ :=
  (Tr.node (979662698412698412698412700) (Tr.node (-504772393538913362701908958) (Tr.node
    (-388198757763975155279503106) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) .nil .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-473484848484848484848484848) (Tr.node
    (-288350634371395617070357554) .nil .nil) (Tr.node (0) branch5856 .nil)) (Tr.node (0)
    (Tr.node (357142857142857142857142857) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `116931711880261927034611786`. -/
def branch6656 : Tr ℤ :=
  (Tr.node (116931711880261927034611786) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1128747795414462081128747799`. -/
def branch6657 : Tr ℤ :=
  (Tr.node (1128747795414462081128747799) (Tr.node (545634920634920634920634922) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch6070 .nil)) (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-451496388028895768833849330) .nil (Tr.node (0) branch5667 .nil))
    (Tr.node (0) (Tr.node (359195402298850574712643678) branch6656 .nil) (Tr.node (0) branch4691
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6658 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1918221816060177432629270090) (Tr.node (-1255676133843775169311231694)
    (Tr.node (1230089836860670194003527340) branch6645 branch6647) (Tr.node (0) branch6261
    branch6648)) (Tr.node (0) (Tr.node (0) branch6649 branch6651) (Tr.node (0) branch6652
    branch6458))) (Tr.node (0) (Tr.node (0) (Tr.node (1215691137566137566137566140) branch6264
    branch6653) (Tr.node (0) branch6460 branch6654)) (Tr.node (0) (Tr.node
    (-1081098308541917564473955454) branch6655 branch6462) (Tr.node (0) branch6657 branch6464))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-607142857142857142857142859`. -/
def branch6659 : Tr ℤ :=
  (Tr.node (-607142857142857142857142859) (Tr.node (616370808678500986193293885) (Tr.node
    (-274122807017543859649122807) (Tr.node (183553597650513950073421439) .nil .nil) (Tr.node (0)
    branch6466 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node
    (0) branch5474 .nil))) (Tr.node (0) (Tr.node (-492125984251968503937007874) (Tr.node
    (-279955207166853303471444568) .nil .nil) (Tr.node (0) branch5859 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4891 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `117370892018779342723004694`. -/
def branch6660 : Tr ℤ :=
  (Tr.node (117370892018779342723004694) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6661 : Tr ℤ :=
  (Tr.node (0) (Tr.node (685307017543859649122807018) (Tr.node (420875420875420875420875420)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-356633380884450784593437945) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (400641025641025641025641026) (Tr.node (165343915343915343915343915) .nil .nil) (Tr.node (0)
    branch5344 .nil)) (Tr.node (0) (Tr.node (416666666666666666666666666) branch6660 .nil)
    (Tr.node (0) branch4694 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `959913286302175191064079954`. -/
def branch6662 : Tr ℤ :=
  (Tr.node (959913286302175191064079954) (Tr.node (-518476621417797888386123681) (Tr.node
    (-393081761006289308176100629) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) .nil .nil) (Tr.node (0) branch5285
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) (Tr.node (0) branch4696
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-158127767235926628716002530`. -/
def branch6663 : Tr ℤ :=
  (Tr.node (-158127767235926628716002530) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6664 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-662331406551059730250481697) (Tr.node (0) (Tr.node
    (257201646090534979423868312) .nil .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5084 .nil))) (Tr.node (0)
    (Tr.node (518242122719734660033167496) (Tr.node (-307503075030750307503075030) .nil .nil)
    (Tr.node (0) branch5479 .nil)) (Tr.node (0) (Tr.node (420875420875420875420875420) branch6663
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-154990700557966522008679479`. -/
def branch6665 : Tr ℤ :=
  (Tr.node (-154990700557966522008679479) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-879651102865388579674293961`. -/
def branch6666 : Tr ℤ :=
  (Tr.node (-879651102865388579674293961) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (192604006163328197226502311) .nil .nil) (Tr.node (0) branch6270 .nil)) (Tr.node (0)
    (Tr.node (336021505376344086021505376) .nil .nil) (Tr.node (0) branch5288 .nil))) (Tr.node
    (0) (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-263713080168776371308016877) branch6665 .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6667 : Tr ℤ :=
  (Tr.node (0) (Tr.node (731749311294765840220385675) (Tr.node (-429061784897025171624713959)
    (Tr.node (144675925925925925925925925) .nil .nil) (Tr.node (0) branch6079 .nil)) (Tr.node (0)
    (Tr.node (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4730 .nil))) (Tr.node
    (0) (Tr.node (-446428571428571428571428572) .nil (Tr.node (0) branch5672 .nil)) (Tr.node (0)
    (Tr.node (0) branch5436 .nil) (Tr.node (0) branch4701 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `115633672525439407955596669`. -/
def branch6668 : Tr ℤ :=
  (Tr.node (115633672525439407955596669) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `982490949596212754107490951`. -/
def branch6669 : Tr ℤ :=
  (Tr.node (982490949596212754107490951) (Tr.node (502558479532163742690058480) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) (Tr.node (0) branch6273 .nil)) (Tr.node
    (0) (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4686 .nil)))
    (Tr.node (0) (Tr.node (520833333333333333333333333) .nil (Tr.node (0) branch5275 .nil))
    (Tr.node (0) (Tr.node (-325520833333333333333333333) branch6668 .nil) (Tr.node (0) branch4703
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6670 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-462962962962962962962962963)
    (Tr.node (257731958762886597938144329) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch4897 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-351782363977485928705440900) branch6174 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `930059523809523809523809525`. -/
def branch6671 : Tr ℤ :=
  (Tr.node (930059523809523809523809525) (Tr.node (-588037634408602150537634408) (Tr.node
    (337230215827338129496402878) .nil (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node
    (-337381916329284750337381916) .nil .nil) (Tr.node (0) branch5292 .nil))) (Tr.node (0)
    (Tr.node (-525210084033613445378151261) .nil (Tr.node (0) branch5869 .nil)) (Tr.node (0)
    (Tr.node (-284090909090909090909090909) .nil .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6672 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-581641285956006768189509306) (Tr.node (-413907284768211920529801324)
    (Tr.node (243664717348927875243664717) .nil .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4452 .nil))) (Tr.node (0) (Tr.node (480030721966205837173579109)
    (Tr.node (-298685782556750298685782556) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node
    (0) (Tr.node (408496732026143790849673202) .nil .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3121679556205161834052755884`. -/
def branch6673 : Tr ℤ :=
  (Tr.node (-3121679556205161834052755884) (Tr.node (2658182611413240464521418339) (Tr.node
    (1886973149765547426366139819) (Tr.node (0) branch6659 branch6661) (Tr.node (0) branch6662
    branch6469)) (Tr.node (0) (Tr.node (-1146384479717813051146384483) branch6268 branch6664)
    (Tr.node (0) branch6666 branch6471))) (Tr.node (0) (Tr.node (-1310878579521605492605097883)
    (Tr.node (-924210092842168313866427078) branch6272 branch6667) (Tr.node (0) branch6669
    branch6670)) (Tr.node (0) (Tr.node (0) branch6671 branch6084) (Tr.node (0) branch6672
    branch6474))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6674 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-619369369369369369369369371) (Tr.node (405844155844155844155844156)
    (Tr.node (253036437246963562753036437) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) .nil .nil) (Tr.node (0) branch4813 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-303030303030303030303030303) .nil .nil) (Tr.node (0) branch5678
    .nil)) (Tr.node (0) (Tr.node (0) branch5380 .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `150060024009603841536614645`. -/
def branch6675 : Tr ℤ :=
  (Tr.node (150060024009603841536614645) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `959913286302175191064079955`. -/
def branch6676 : Tr ℤ :=
  (Tr.node (959913286302175191064079955) (Tr.node (0) (Tr.node (378024193548387096774193548)
    (Tr.node (-175070028011204481792717086) .nil .nil) (Tr.node (0) branch6278 .nil)) (Tr.node
    (0) (Tr.node (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5297 .nil)))
    (Tr.node (0) (Tr.node (473484848484848484848484849) (Tr.node (277777777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch6675 .nil) (Tr.node (0) branch4710 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6677 : Tr ℤ :=
  (Tr.node (0) (Tr.node (682043650793650793650793652) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch6070 .nil)) (Tr.node (0)
    (Tr.node (-375939849624060150375939849) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-518979833926453143534994070) (Tr.node (-205592105263157894736842105) .nil .nil) (Tr.node
    (0) branch5223 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947369) branch6478 .nil)
    (Tr.node (0) branch4501 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6678 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-441176470588235294117647059) (Tr.node
    (200000000000000000000000000) .nil .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0) (Tr.node
    (320512820512820512820512820) .nil .nil) (Tr.node (0) branch4942 .nil))) (Tr.node (0)
    (Tr.node (-491021324354657687991021325) (Tr.node (257201646090534979423868312) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch5768 .nil) (Tr.node (0)
    branch4503 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `118259224219489120151371807`. -/
def branch6679 : Tr ℤ :=
  (Tr.node (118259224219489120151371807) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6680 : Tr ℤ :=
  (Tr.node (0) (Tr.node (714869281045751633986928105) (Tr.node (432525951557093425605536332)
    (Tr.node (-264550264550264550264550264) .nil .nil) (Tr.node (0) branch6090 .nil)) (Tr.node
    (0) (Tr.node (-277777777777777777777777777) .nil .nil) (Tr.node (0) branch5098 .nil)))
    (Tr.node (0) (Tr.node (450102880658436213991769548) .nil (Tr.node (0) branch5682 .nil))
    (Tr.node (0) (Tr.node (-445632798573975044563279857) branch6679 .nil) (Tr.node (0) branch4505
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `958994708994708994708994710`. -/
def branch6681 : Tr ℤ :=
  (Tr.node (958994708994708994708994710) (Tr.node (620039682539682539682539683) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) .nil .nil) (Tr.node (0) branch6288 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5304 .nil))) (Tr.node (0) (Tr.node (555555555555555555555555555)
    (Tr.node (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch5684 .nil)) (Tr.node
    (0) (Tr.node (-421585160202360876897133220) branch6174 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6682 : Tr ℤ :=
  (Tr.node (0) (Tr.node (805412371134020618556701032) (Tr.node (407608695652173913043478261)
    (Tr.node (205254515599343185550082101) .nil .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0)
    (Tr.node (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-534188034188034188034188035) (Tr.node (307125307125307125307125307) .nil .nil) (Tr.node (0)
    branch5493 .nil)) (Tr.node (0) (Tr.node (0) branch6482 .nil) (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `147928994082840236686390532`. -/
def branch6683 : Tr ℤ :=
  (Tr.node (147928994082840236686390532) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1062552213868003341687552214`. -/
def branch6684 : Tr ℤ :=
  (Tr.node (1062552213868003341687552214) (Tr.node (686369509043927648578811370) (Tr.node
    (347222222222222222222222222) .nil (Tr.node (0) branch6094 .nil)) (Tr.node (0) (Tr.node
    (-354609929078014184397163120) .nil .nil) (Tr.node (0) branch4808 .nil))) (Tr.node (0)
    (Tr.node (-454309449636552440290758049) (Tr.node (-300120048019207683073229291) .nil .nil)
    (Tr.node (0) branch5687 .nil)) (Tr.node (0) (Tr.node (324675324675324675324675324) branch6683
    .nil) (Tr.node (0) branch4715 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6685 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3327243551191578340362765481) (Tr.node (0) (Tr.node
    (-1005552074631021999443052075) branch6477 branch6674) (Tr.node (0) branch6676 branch6677))
    (Tr.node (0) (Tr.node (-1206649754467469486724942441) branch6480 branch6678) (Tr.node (0)
    branch6284 branch6481))) (Tr.node (0) (Tr.node (-1790687143216578165430371849) (Tr.node
    (-1725777116402116402116402119) branch6286 branch6680) (Tr.node (0) branch6681 branch6682))
    (Tr.node (0) (Tr.node (-988791135322235800704700231) branch6484 branch6093) (Tr.node (0)
    branch6684 branch6485))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-156298843388558924663957486`. -/
def branch6686 : Tr ℤ :=
  (Tr.node (-156298843388558924663957486) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6687 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-418994413407821229050279330) (Tr.node
    (195312500000000000000000000) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node
    (340136054421768707482993197) .nil .nil) (Tr.node (0) branch5106 .nil))) (Tr.node (0)
    (Tr.node (-456442357850808555033907147) .nil .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) branch6686 .nil) (Tr.node (0) branch4718 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `972687251984126984126984129`. -/
def branch6688 : Tr ℤ :=
  (Tr.node (972687251984126984126984129) (Tr.node (477430555555555555555555556) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) .nil .nil) (Tr.node (0) branch6293 .nil)) (Tr.node
    (0) (Tr.node (319284802043422733077905491) .nil .nil) (Tr.node (0) branch5309 .nil)))
    (Tr.node (0) (Tr.node (443262411347517730496453901) (Tr.node (217013888888888888888888888)
    .nil .nil) (Tr.node (0) branch5889 .nil)) (Tr.node (0) (Tr.node (359195402298850574712643678)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6689 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-652896486229819563152896486) (Tr.node (0) .nil (Tr.node (0) branch6101
    .nil)) (Tr.node (0) (Tr.node (-363636363636363636363636363) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-480505216913783635365183966) (Tr.node (229779411764705882352941176) .nil .nil)
    (Tr.node (0) branch5691 .nil)) (Tr.node (0) (Tr.node (-446827524575513851653261840)
    branch4905 .nil) (Tr.node (0) branch4514 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-753718678246980133772586606`. -/
def branch6690 : Tr ℤ :=
  (Tr.node (-753718678246980133772586606) (Tr.node (-552208835341365461847389559) (Tr.node
    (378787878787878787878787879) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-294985250737463126843657817) .nil .nil) (Tr.node (0) branch5693 .nil))
    (Tr.node (0) (Tr.node (-315656565656565656565656565) branch5436 .nil) (Tr.node (0) branch4722
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6691 : Tr ℤ :=
  (Tr.node (0) (Tr.node (813802083333333333333333335) (Tr.node (-469336670838548185231539424)
    .nil (Tr.node (0) branch5894 .nil)) (Tr.node (0) (Tr.node (-381388253241800152555301296) .nil
    .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0) (Tr.node (-488281250000000000000000000)
    (Tr.node (295159386068476977567886658) .nil .nil) (Tr.node (0) branch5501 .nil)) (Tr.node (0)
    (Tr.node (-328947368421052631578947368) branch6491 .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6692 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-624432334241598546775658492) (Tr.node (372023809523809523809523810)
    (Tr.node (218722659667541557305336832) .nil .nil) (Tr.node (0) branch6104 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node (-496031746031746031746031746)
    (Tr.node (292397660818713450292397660) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-440528634361233480176211453) branch6098 .nil) (Tr.node (0) branch4724 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `149521531100478468899521531`. -/
def branch6693 : Tr ℤ :=
  (Tr.node (149521531100478468899521531) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-827664399092970521541950115`. -/
def branch6694 : Tr ℤ :=
  (Tr.node (-827664399092970521541950115) (Tr.node (-620039682539682539682539683) (Tr.node
    (-297619047619047619047619047) .nil (Tr.node (0) branch6298 .nil)) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) (Tr.node (0) branch5316 .nil))) (Tr.node (0)
    (Tr.node (-545851528384279475982532751) (Tr.node (267094017094017094017094017) .nil .nil)
    (Tr.node (0) branch5695 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    branch6693 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6695 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil) (Tr.node (0) branch5114
    .nil))) (Tr.node (0) (Tr.node (-521765056648777579010137150) (Tr.node
    (-196540880503144654088050314) .nil .nil) (Tr.node (0) branch4929 .nil)) (Tr.node (0)
    (Tr.node (-350140056022408963585434174) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-158679784195493494128847984`. -/
def branch6696 : Tr ℤ :=
  (Tr.node (-158679784195493494128847984) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6697 : Tr ℤ :=
  (Tr.node (0) (Tr.node (790550595238095238095238096) (Tr.node (-442739079102715466351829988)
    (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch5856 .nil)) (Tr.node
    (0) (Tr.node (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch5116 .nil)))
    (Tr.node (0) (Tr.node (-493513818386914833615341230) (Tr.node (-309597523219814241486068111)
    .nil .nil) (Tr.node (0) branch5506 .nil)) (Tr.node (0) (Tr.node (0) branch6696 .nil) (Tr.node
    (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `116604477611940298507462686`. -/
def branch6698 : Tr ℤ :=
  (Tr.node (116604477611940298507462686) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1384755291005291005291005293`. -/
def branch6699 : Tr ℤ :=
  (Tr.node (-1384755291005291005291005293) (Tr.node (-574352548036758563074352548) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) (Tr.node (0)
    branch5887 .nil)) (Tr.node (0) (Tr.node (292397660818713450292397660) .nil .nil) (Tr.node (0)
    branch4966 .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778) .nil (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (-428449014567266495287060839) branch6698 .nil)
    (Tr.node (0) branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2605551317072080477881048537`. -/
def branch6700 : Tr ℤ :=
  (Tr.node (-2605551317072080477881048537) (Tr.node (-1589713485911375084022071511) (Tr.node (0)
    (Tr.node (1230089836860670194003527338) branch6487 branch6687) (Tr.node (0) branch6688
    branch6490)) (Tr.node (0) (Tr.node (0) branch6295 branch6689) (Tr.node (0) branch6690
    branch6691))) (Tr.node (0) (Tr.node (2030756546897282690751181718) (Tr.node
    (1281415343915343915343915345) branch6493 branch6692) (Tr.node (0) branch6694 branch6695))
    (Tr.node (0) (Tr.node (-1101778708374311305690386305) branch6494 branch6697) (Tr.node (0)
    branch6699 branch6496))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `562169312169312169312169314`. -/
def branch6701 : Tr ℤ :=
  (Tr.node (562169312169312169312169314) (Tr.node (-612745098039215686274509803) (Tr.node
    (-369458128078817733990147783) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    .nil .nil) (Tr.node (0) branch5511 .nil))) (Tr.node (0) (Tr.node
    (469924812030075187969924812) (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch5903 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6702 : Tr ℤ :=
  (Tr.node (0) (Tr.node (675154320987654320987654322) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) .nil .nil) (Tr.node (0) branch6109 .nil)) (Tr.node (0)
    (Tr.node (-357398141529664045746962115) .nil .nil) (Tr.node (0) branch5120 .nil))) (Tr.node
    (0) (Tr.node (425170068027210884353741497) (Tr.node (226449275362318840579710144) .nil .nil)
    (Tr.node (0) branch5701 .nil)) (Tr.node (0) (Tr.node (363901018922852983988355167) .nil .nil)
    (Tr.node (0) branch4730 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-158277936055713833491611269`. -/
def branch6703 : Tr ℤ :=
  (Tr.node (-158277936055713833491611269) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6704 : Tr ℤ :=
  (Tr.node (0) (Tr.node (754830917874396135265700483) (Tr.node (-438596491228070175438596491)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0)
    branch4560 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil
    .nil) (Tr.node (0) branch5508 .nil)) (Tr.node (0) (Tr.node (-450045004500450045004500450)
    branch6703 .nil) (Tr.node (0) branch4524 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `129198966408268733850129198`. -/
def branch6705 : Tr ℤ :=
  (Tr.node (129198966408268733850129198) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1036029942279942279942279945`. -/
def branch6706 : Tr ℤ :=
  (Tr.node (1036029942279942279942279945) (Tr.node (651041666666666666666666667) (Tr.node
    (372023809523809523809523810) (Tr.node (137061403508771929824561403) .nil .nil) (Tr.node (0)
    branch5499 .nil)) (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil .nil) (Tr.node
    (0) branch5327 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296384113811499703615886188) .nil
    .nil) (Tr.node (0) branch5705 .nil)) (Tr.node (0) (Tr.node (0) branch6705 .nil) (Tr.node (0)
    branch4735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `137665198237885462555066079`. -/
def branch6707 : Tr ℤ :=
  (Tr.node (137665198237885462555066079) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6708 : Tr ℤ :=
  (Tr.node (0) (Tr.node (737847222222222222222222222) (Tr.node (-430539609644087256027554535)
    .nil (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil
    .nil) (Tr.node (0) branch5127 .nil))) (Tr.node (0) (Tr.node (-474254742547425474254742548)
    (Tr.node (292397660818713450292397660) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (332446808510638297872340425) branch6707 .nil) (Tr.node (0) branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6709 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) (Tr.node
    (-255232261357835630423685553) .nil .nil) (Tr.node (0) branch6312 .nil)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-182748538011695906432748538) .nil .nil) (Tr.node (0)
    branch4878 .nil)) (Tr.node (0) (Tr.node (-419815281276238455079764903) branch6176 .nil)
    (Tr.node (0) branch4739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6710 : Tr ℤ :=
  (Tr.node (0) (Tr.node (585937500000000000000000001) (Tr.node (-464684014869888475836431227)
    (Tr.node (238549618320610687022900763) .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4929 .nil))) (Tr.node (0) (Tr.node (566123188405797101449275362)
    (Tr.node (306372549019607843137254901) .nil .nil) (Tr.node (0) branch5518 .nil)) (Tr.node (0)
    (Tr.node (0) branch6502 .nil) (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-849132863021751910640799532`. -/
def branch6711 : Tr ℤ :=
  (Tr.node (-849132863021751910640799532) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) .nil .nil) (Tr.node (0) branch6316 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132 .nil)))
    (Tr.node (0) (Tr.node (482253086419753086419753086) (Tr.node (276854928017718715393133997)
    .nil .nil) (Tr.node (0) branch5116 .nil)) (Tr.node (0) (Tr.node (376506024096385542168674698)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6712 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1232845658682979257141936570) (Tr.node
    (1269841269841269841269841272) branch6701 branch6702) (Tr.node (0) branch6498 branch6113))
    (Tr.node (0) (Tr.node (-1034674809629437578620881709) branch6309 branch6704) (Tr.node (0)
    branch6706 branch6500))) (Tr.node (0) (Tr.node (2050209894647542372167026787) (Tr.node
    (1149533887629125724363819605) branch6311 branch6708) (Tr.node (0) branch6709 branch6710))
    (Tr.node (0) (Tr.node (1509096980930862509809878237) branch6315 branch6505) (Tr.node (0)
    branch6711 branch6507))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-156494522691705790297339593`. -/
def branch6713 : Tr ℤ :=
  (Tr.node (-156494522691705790297339593) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6714 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-604661389621811785400175903) (Tr.node (388198757763975155279503106)
    (Tr.node (228102189781021897810218978) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (192901234567901234567901234) .nil .nil) (Tr.node (0) branch5135 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (289351851851851851851851851) .nil .nil) (Tr.node (0) branch5711 .nil))
    (Tr.node (0) (Tr.node (-435919790758500435919790758) branch6713 .nil) (Tr.node (0) branch4744
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-774552245140480434598081658`. -/
def branch6715 : Tr ℤ :=
  (Tr.node (-774552245140480434598081658) (Tr.node (-607638888888888888888888889) (Tr.node
    (372023809523809523809523810) (Tr.node (189393939393939393939393939) .nil .nil) (Tr.node (0)
    branch6319 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0)
    branch4749 .nil))) (Tr.node (0) (Tr.node (488281250000000000000000000) (Tr.node
    (-220458553791887125220458553) .nil .nil) (Tr.node (0) branch5713 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4746 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6716 : Tr ℤ :=
  (Tr.node (0) (Tr.node (670077972709551656920077973) (Tr.node (-416666666666666666666666666)
    (Tr.node (-270124257158292814694759589) .nil .nil) (Tr.node (0) branch6121 .nil)) (Tr.node
    (0) (Tr.node (-373412994772218073188946975) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (444613821138211382113821139) (Tr.node (234962406015037593984962406) .nil .nil) (Tr.node (0)
    branch5528 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466) branch6512 .nil)
    (Tr.node (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6717 : Tr ℤ :=
  (Tr.node (0) (Tr.node (791910331384015594541910332) (Tr.node (411184210526315789473684211)
    (Tr.node (-274876305662451896646509070) .nil .nil) (Tr.node (0) branch5921 .nil)) (Tr.node
    (0) (Tr.node (-262605042016806722689075630) .nil .nil) (Tr.node (0) branch4609 .nil)))
    (Tr.node (0) (Tr.node (578703703703703703703703704) .nil (Tr.node (0) branch5532 .nil))
    (Tr.node (0) (Tr.node (325520833333333333333333333) branch6514 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-108885017421602787456445993`. -/
def branch6718 : Tr ℤ :=
  (Tr.node (-108885017421602787456445993) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6719 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-263296471827277514481305950) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0) branch5142 .nil))) (Tr.node
    (0) (Tr.node (-471190091545503500269251482) .nil (Tr.node (0) branch5717 .nil)) (Tr.node (0)
    (Tr.node (-347222222222222222222222222) branch6718 .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `128402670775552131484334874`. -/
def branch6720 : Tr ℤ :=
  (Tr.node (128402670775552131484334874) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `841187169312169312169312172`. -/
def branch6721 : Tr ℤ :=
  (Tr.node (841187169312169312169312172) (Tr.node (-536690085870413739266198283) (Tr.node
    (-399361022364217252396166134) .nil (Tr.node (0) branch6325 .nil)) (Tr.node (0) (Tr.node
    (258264462809917355371900826) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (372023809523809523809523809) (Tr.node (-292911540714704159343878148) .nil .nil) (Tr.node (0)
    branch5719 .nil)) (Tr.node (0) (Tr.node (-418410041841004184100418410) branch6720 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-155714730613516038617253192`. -/
def branch6722 : Tr ℤ :=
  (Tr.node (-155714730613516038617253192) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-824697384949183510334589473`. -/
def branch6723 : Tr ℤ :=
  (Tr.node (-824697384949183510334589473) (Tr.node (670770202020202020202020202) (Tr.node (0)
    .nil (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node (-352360817477096546863988724) .nil
    .nil) (Tr.node (0) branch5146 .nil))) (Tr.node (0) (Tr.node (-576036866359447004608294931)
    (Tr.node (280583613916947250280583613) .nil .nil) (Tr.node (0) branch5721 .nil)) (Tr.node (0)
    (Tr.node (0) branch6722 .nil) (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4249034571820633271052968896`. -/
def branch6724 : Tr ℤ :=
  (Tr.node (4249034571820633271052968896) (Tr.node (-1746249267954434174855563563) (Tr.node (0)
    (Tr.node (0) branch6510 branch6714) (Tr.node (0) branch6715 branch6716)) (Tr.node (0)
    (Tr.node (-1133786848072562358276643994) branch6321 branch6124) (Tr.node (0) branch6323
    branch6717))) (Tr.node (0) (Tr.node (2034600153266951244395381838) (Tr.node
    (1295194003527336860670194008) branch6517 branch6719) (Tr.node (0) branch6721 branch6520))
    (Tr.node (0) (Tr.node (-1009025087972456393509025090) branch6328 branch6521) (Tr.node (0)
    branch6723 branch6522))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `799724651765468091998704245`. -/
def branch6725 : Tr ℤ :=
  (Tr.node (799724651765468091998704245) (Tr.node (-584502338009352037408149633) (Tr.node
    (355113636363636363636363636) (Tr.node (227479526842584167424931756) .nil .nil) (Tr.node (0)
    branch6524 .nil)) (Tr.node (0) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch5344 .nil))) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (-281056773468240584598088813) .nil .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0)
    (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-156887354879196736743018512`. -/
def branch6726 : Tr ℤ :=
  (Tr.node (-156887354879196736743018512) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6727 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-632440476190476190476190477) (Tr.node (353107344632768361581920904)
    (Tr.node (-186011904761904761904761904) .nil .nil) (Tr.node (0) branch6134 .nil)) (Tr.node
    (0) (Tr.node (-358422939068100358422939068) .nil .nil) (Tr.node (0) branch5149 .nil)))
    (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node (-302846759539672925499697153)
    .nil .nil) (Tr.node (0) branch5725 .nil)) (Tr.node (0) (Tr.node (0) branch6726 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6728 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-746471226927252985884907709) (Tr.node (-457875457875457875457875458)
    (Tr.node (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5151 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch4560 .nil))
    (Tr.node (0) (Tr.node (304383116883116883116883117) branch6527 .nil) (Tr.node (0) branch4551
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-818099751749040848566914920`. -/
def branch6729 : Tr ℤ :=
  (Tr.node (-818099751749040848566914920) (Tr.node (667735042735042735042735043) (Tr.node
    (360576923076923076923076923) .nil (Tr.node (0) branch6334 .nil)) (Tr.node (0) (Tr.node
    (306372549019607843137254901) .nil .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (250000000000000000000000000) .nil .nil) (Tr.node (0) branch5930 .nil))
    (Tr.node (0) (Tr.node (303398058252427184466019417) .nil .nil) (Tr.node (0) branch4949
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `150693188667872212176009644`. -/
def branch6730 : Tr ℤ :=
  (Tr.node (150693188667872212176009644) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-921539250620883273944498436`. -/
def branch6731 : Tr ℤ :=
  (Tr.node (-921539250620883273944498436) (Tr.node (-651041666666666666666666667) (Tr.node
    (390625000000000000000000000) (Tr.node (-257864878803506962351727694) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (568181818181818181818181818) (Tr.node (247279920870425321463897131)
    .nil .nil) (Tr.node (0) branch5730 .nil)) (Tr.node (0) (Tr.node
    (-426985482493595217762596071) branch6730 .nil) (Tr.node (0) branch4759 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `148544266191325014854426619`. -/
def branch6732 : Tr ℤ :=
  (Tr.node (148544266191325014854426619) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6733 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-645539906103286384976525823) (Tr.node (-432525951557093425605536332)
    (Tr.node (250000000000000000000000000) .nil .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (271739130434782608695652173) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-456871345029239766081871345) (Tr.node (267094017094017094017094017) .nil .nil) (Tr.node (0)
    branch5733 .nil)) (Tr.node (0) (Tr.node (370370370370370370370370370) branch6732 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-154559505409582689335394126`. -/
def branch6734 : Tr ℤ :=
  (Tr.node (-154559505409582689335394126) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6735 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-402792696025778732545649839) (Tr.node
    (191717791411042944785276073) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node
    (288350634371395617070357554) .nil .nil) (Tr.node (0) branch5354 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (284090909090909090909090909) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6734 .nil) (Tr.node (0)
    branch4762 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6736 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047620) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) (Tr.node (0) branch6140 .nil)) (Tr.node (0)
    (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4955 .nil))) (Tr.node
    (0) (Tr.node (-533211456429006703229737965) .nil (Tr.node (0) branch5546 .nil)) (Tr.node (0)
    (Tr.node (337837837837837837837837838) branch6533 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-885225885225885225885225886`. -/
def branch6737 : Tr ℤ :=
  (Tr.node (-885225885225885225885225886) (Tr.node (471536351165980795610425242) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288850375505488157134604274) .nil .nil) (Tr.node (0) branch5938
    .nil)) (Tr.node (0) (Tr.node (-410172272354388843314191960) .nil .nil) (Tr.node (0)
    branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `84005376344086021505376344`. -/
def branch6738 : Tr ℤ :=
  (Tr.node (84005376344086021505376344) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6739 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-592161929371231696813092163) (Tr.node (416666666666666666666666666)
    (Tr.node (216450216450216450216450216) .nil .nil) (Tr.node (0) branch4938 .nil)) (Tr.node (0)
    (Tr.node (-279017857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (484496124031007751937984496) (Tr.node (-204248366013071895424836601) .nil .nil) (Tr.node (0)
    branch5736 .nil)) (Tr.node (0) (Tr.node (-432900432900432900432900432) branch6738 .nil)
    (Tr.node (0) branch4766 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6740 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1961606296097566920122244348) (Tr.node (-1171411668598658844672360437)
    (Tr.node (-996808143547273982056590755) branch6725 branch6727) (Tr.node (0) branch6333
    branch6728)) (Tr.node (0) (Tr.node (-1963368345632600018564930849) branch6729 branch6336)
    (Tr.node (0) branch6731 branch6531))) (Tr.node (0) (Tr.node (2458747152143133201091189045)
    (Tr.node (-831729998396665063331730003) branch6338 branch6733) (Tr.node (0) branch6735
    branch6736)) (Tr.node (0) (Tr.node (1583981853307511202248044356) branch6737 branch6536)
    (Tr.node (0) branch6739 branch6537))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `117260787992495309568480300`. -/
def branch6741 : Tr ℤ :=
  (Tr.node (117260787992495309568480300) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6742 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-601487314085739282589676292) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) (Tr.node (0) branch6147 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5157 .nil))) (Tr.node (0) (Tr.node (428921568627450980392156863)
    .nil (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node (-435161009573542210617928633)
    branch6741 .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `859788359788359788359788361`. -/
def branch6743 : Tr ℤ :=
  (Tr.node (859788359788359788359788361) (Tr.node (569661458333333333333333334) (Tr.node
    (-391849529780564263322884013) (Tr.node (237416904083570750237416904) .nil .nil) (Tr.node (0)
    branch6341 .nil)) (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node
    (0) branch5359 .nil))) (Tr.node (0) (Tr.node (534188034188034188034188034) (Tr.node
    (-289855072463768115942028985) .nil .nil) (Tr.node (0) branch4724 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-157977883096366508688783570`. -/
def branch6744 : Tr ℤ :=
  (Tr.node (-157977883096366508688783570) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6745 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (-435540069686411149825783972)
    (Tr.node (-265251989389920424403183023) .nil .nil) (Tr.node (0) branch6151 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5162 .nil))) (Tr.node (0) (Tr.node (-465029761904761904761904762)
    (Tr.node (-306936771025168815224063842) .nil .nil) (Tr.node (0) branch5741 .nil)) (Tr.node
    (0) (Tr.node (-347222222222222222222222222) branch6744 .nil) (Tr.node (0) branch4566 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-763320190071782428470326561`. -/
def branch6746 : Tr ℤ :=
  (Tr.node (-763320190071782428470326561) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch6159
    .nil)) (Tr.node (0) .nil (Tr.node (0) branch5362 .nil))) (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (245821042281219272369714847) .nil .nil) (Tr.node (0)
    branch5743 .nil)) (Tr.node (0) (Tr.node (317258883248730964467005076) branch6425 .nil)
    (Tr.node (0) branch4773 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6747 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-657894736842105263157894738) (Tr.node (0) (Tr.node
    (251004016064257028112449799) .nil .nil) (Tr.node (0) branch5946 .nil)) (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) (Tr.node (0) branch4966 .nil))) (Tr.node (0)
    (Tr.node (506365740740740740740740742) (Tr.node (-208333333333333333333333333) .nil .nil)
    (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil)
    (Tr.node (0) branch4568 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-157183275699465576862621817`. -/
def branch6748 : Tr ℤ :=
  (Tr.node (-157183275699465576862621817) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6749 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-427594070695553021664766248) (Tr.node
    (-171703296703296703296703296) .nil .nil) (Tr.node (0) branch6153 .nil)) (Tr.node (0)
    (Tr.node (-359971202303815694744420446) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (437937937937937937937937938) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6748 .nil) (Tr.node (0) branch4589
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6750 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-761351052048726467331118495) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) .nil .nil) (Tr.node (0) branch6156 .nil)) (Tr.node (0)
    (Tr.node (282805429864253393665158371) .nil .nil) (Tr.node (0) branch4597 .nil))) (Tr.node
    (0) (Tr.node (-482253086419753086419753086) (Tr.node (303030303030303030303030303) .nil .nil)
    (Tr.node (0) branch5557 .nil)) (Tr.node (0) (Tr.node (-350795135640785781103835360)
    branch5648 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-842044134727061556329849015`. -/
def branch6751 : Tr ℤ :=
  (Tr.node (-842044134727061556329849015) (Tr.node (574945887445887445887445888) (Tr.node
    (320512820512820512820512821) .nil (Tr.node (0) branch6049 .nil)) (Tr.node (0) (Tr.node
    (-336700336700336700336700336) .nil .nil) (Tr.node (0) branch5367 .nil))) (Tr.node (0)
    (Tr.node (-523012552301255230125523013) .nil (Tr.node (0) branch5705 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-812999549701677361251829340`. -/
def branch6752 : Tr ℤ :=
  (Tr.node (-812999549701677361251829340) (Tr.node (528033794162826420890937021) (Tr.node
    (390625000000000000000000000) (Tr.node (215331610680447889750215331) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) (Tr.node (0) branch5164
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node
    (0) branch5288 .nil)) (Tr.node (0) (Tr.node (402576489533011272141706924) .nil .nil) (Tr.node
    (0) branch4779 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6753 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2345344674345990492143350581) (Tr.node (0) (Tr.node
    (1209372637944066515495086926) branch6539 branch6742) (Tr.node (0) branch6743 branch6540))
    (Tr.node (0) (Tr.node (1361911723753829016986911725) branch6344 branch6745) (Tr.node (0)
    branch6746 branch6747))) (Tr.node (0) (Tr.node (-1107745933479424385690683952) (Tr.node
    (1131572420634920634920634923) branch6543 branch6749) (Tr.node (0) branch6347 branch6750))
    (Tr.node (0) (Tr.node (0) branch6751 branch6548) (Tr.node (0) branch6752 branch6550))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `843858885017421602787456447`. -/
def branch6754 : Tr ℤ :=
  (Tr.node (843858885017421602787456447) (Tr.node (-434027777777777777777777779) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) .nil .nil) (Tr.node (0) branch6552 .nil)) (Tr.node
    (0) (Tr.node (-327868852459016393442622950) .nil .nil) (Tr.node (0) branch5370 .nil)))
    (Tr.node (0) (Tr.node (462962962962962962962962963) (Tr.node (210437710437710437710437710)
    .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (378787878787878787878787878)
    .nil .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6755 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444446) (Tr.node (403225806451612903225806452)
    (Tr.node (239463601532567049808429118) .nil .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5167 .nil))) (Tr.node (0) (Tr.node (496031746031746031746031746)
    (Tr.node (251762336354481369587109768) .nil .nil) (Tr.node (0) branch5752 .nil)) (Tr.node (0)
    (Tr.node (-438212094653812445223488168) branch5695 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6756 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-741639697950377562028047467) (Tr.node (456204379562043795620437956)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch6163 .nil)) (Tr.node
    (0) (Tr.node (-283446712018140589569160997) .nil .nil) (Tr.node (0) branch5169 .nil)))
    (Tr.node (0) (Tr.node (-516224188790560471976401181) .nil .nil) (Tr.node (0) (Tr.node
    (-348189415041782729805013928) branch6555 .nil) (Tr.node (0) branch4580 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6757 : Tr ℤ :=
  (Tr.node (0) (Tr.node (776681286549707602339181287) (Tr.node (-325520833333333333333333333)
    .nil (Tr.node (0) branch6166 .nil)) (Tr.node (0) (Tr.node (-366300366300366300366300366) .nil
    .nil) (Tr.node (0) branch5171 .nil))) (Tr.node (0) (Tr.node (-488553880513679508654383026)
    (Tr.node (269396551724137931034482758) .nil .nil) (Tr.node (0) branch4914 .nil)) (Tr.node (0)
    (Tr.node (337837837837837837837837837) branch5157 .nil) (Tr.node (0) branch4582 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6758 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-565843621399176954732510289) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-349895031490552834149755073) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-567322239031770045385779123) (Tr.node (222419928825622775800711743) .nil .nil) (Tr.node (0)
    branch5754 .nil)) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch5921 .nil)
    (Tr.node (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-154464009885696632684584491`. -/
def branch6759 : Tr ℤ :=
  (Tr.node (-154464009885696632684584491) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `949694113756613756613756617`. -/
def branch6760 : Tr ℤ :=
  (Tr.node (949694113756613756613756617) (Tr.node (0) (Tr.node (334224598930481283422459893)
    (Tr.node (-202922077922077922077922077) .nil .nil) (Tr.node (0) branch6358 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5378 .nil))) (Tr.node (0) (Tr.node (-496031746031746031746031746)
    (Tr.node (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5757 .nil)) (Tr.node (0)
    (Tr.node (-420521446593776282590412111) branch6759 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1048430735930735930735930737`. -/
def branch6761 : Tr ℤ :=
  (Tr.node (1048430735930735930735930737) (Tr.node (572344322344322344322344323) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-338524035206499661475964793) .nil .nil) (Tr.node (0) branch5380
    .nil))) (Tr.node (0) (Tr.node (487012987012987012987012987) .nil (Tr.node (0) branch5964
    .nil)) (Tr.node (0) (Tr.node (-409500409500409500409500409) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1093413188320595728003135414`. -/
def branch6762 : Tr ℤ :=
  (Tr.node (1093413188320595728003135414) (Tr.node (-685307017543859649122807018) (Tr.node
    (-416204217536071032186459489) (Tr.node (194704049844236760124610591) .nil .nil) (Tr.node (0)
    branch6170 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0) (Tr.node
    (-452196382428940568475452197) (Tr.node (289351851851851851851851851) .nil .nil) (Tr.node (0)
    branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch6159 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6763 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2002206372086162360617630966) (Tr.node (-2543918765080603648798329054)
    (Tr.node (-979768688102021435354768689) branch6754 branch6755) (Tr.node (0) branch6353
    branch6756)) (Tr.node (0) (Tr.node (0) branch6165 branch6757) (Tr.node (0) branch6758
    branch6558))) (Tr.node (0) (Tr.node (-1428432888784431778539438583) (Tr.node
    (1256492180205415499533146597) branch6357 branch6168) (Tr.node (0) branch6760 branch6561))
    (Tr.node (0) (Tr.node (-945800216395182070239278481) branch6761 branch6562) (Tr.node (0)
    branch6762 branch6564))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `744047619047619047619047622`. -/
def branch6764 : Tr ℤ :=
  (Tr.node (744047619047619047619047622) (Tr.node (-577557755775577557755775578) (Tr.node
    (347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5572
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node
    (0) branch5970 .nil)) (Tr.node (0) (Tr.node (326797385620915032679738562) .nil .nil) (Tr.node
    (0) branch4987 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `130412102243088158581116327`. -/
def branch6765 : Tr ℤ :=
  (Tr.node (130412102243088158581116327) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6766 : Tr ℤ :=
  (Tr.node (0) (Tr.node (702711640211640211640211641) (Tr.node (-421822272215973003374578178)
    .nil (Tr.node (0) branch6174 .nil)) (Tr.node (0) (Tr.node (-356887937187723054960742326) .nil
    .nil) (Tr.node (0) branch5182 .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778)
    (Tr.node (-301750150875075437537718768) .nil .nil) (Tr.node (0) branch5764 .nil)) (Tr.node
    (0) (Tr.node (-284090909090909090909090909) branch6765 .nil) (Tr.node (0) branch4789 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6767 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (-270416441319632233639805300) .nil .nil) (Tr.node (0) branch6176 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch5184 .nil))) (Tr.node (0) (Tr.node (548245614035087719298245614) .nil
    (Tr.node (0) branch5575 .nil)) (Tr.node (0) (Tr.node (-346901017576318223866790010)
    branch6567 .nil) (Tr.node (0) branch4597 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-795479482115426815887645382`. -/
def branch6768 : Tr ℤ :=
  (Tr.node (-795479482115426815887645382) (Tr.node (0) (Tr.node (347222222222222222222222222)
    (Tr.node (-171703296703296703296703296) .nil .nil) (Tr.node (0) branch6364 .nil)) (Tr.node
    (0) (Tr.node (321750321750321750321750321) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil) (Tr.node (0) branch4675
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-155038759689922480620155038`. -/
def branch6769 : Tr ℤ :=
  (Tr.node (-155038759689922480620155038) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1064334784092848608977641238`. -/
def branch6770 : Tr ℤ :=
  (Tr.node (1064334784092848608977641238) (Tr.node (520833333333333333333333334) (Tr.node
    (355113636363636363636363636) (Tr.node (-257069408740359897172236503) .nil .nil) (Tr.node (0)
    branch6367 .nil)) (Tr.node (0) (Tr.node (-217013888888888888888888888) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (563063063063063063063063063) (Tr.node (270562770562770562770562770)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (392464678178963893249607535) branch6769 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-157381177211205539817437834`. -/
def branch6771 : Tr ℤ :=
  (Tr.node (-157381177211205539817437834) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6772 : Tr ℤ :=
  (Tr.node (0) (Tr.node (701121794871794871794871795) (Tr.node (357142857142857142857142857)
    (Tr.node (-263574064312071692145492883) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5190 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (286368843069873997709049255) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (424448217317487266553480475) branch6771 .nil) (Tr.node (0) branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-154273372415921012033323048`. -/
def branch6773 : Tr ℤ :=
  (Tr.node (-154273372415921012033323048) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-709119939889170658401427635`. -/
def branch6774 : Tr ℤ :=
  (Tr.node (-709119939889170658401427635) (Tr.node (623532863849765258215962442) (Tr.node
    (-400213447171824973319103522) (Tr.node (191131498470948012232415902) .nil .nil) (Tr.node (0)
    branch6371 .nil)) (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil .nil) (Tr.node
    (0) branch4584 .nil))) (Tr.node (0) (Tr.node (-550660792951541850220264317) (Tr.node
    (256147540983606557377049180) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node
    (0) branch6773 .nil) (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6775 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604940) (Tr.node (0) (Tr.node
    (227066303360581289736603088) .nil .nil) (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (237642585551330798479087452) .nil .nil) (Tr.node (0)
    branch4732 .nil)) (Tr.node (0) (Tr.node (-352112676056338028169014085) .nil .nil) (Tr.node
    (0) branch4604 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-858801231935560293769248995`. -/
def branch6776 : Tr ℤ :=
  (Tr.node (-858801231935560293769248995) (Tr.node (454695767195767195767195768) (Tr.node
    (357142857142857142857142857) (Tr.node (208855472013366750208855472) .nil .nil) (Tr.node (0)
    branch6373 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5389 .nil))) (Tr.node (0) (Tr.node (0)
    (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0) branch5979 .nil)) (Tr.node (0)
    (Tr.node (390625000000000000000000000) .nil .nil) (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1345486111111111111111111114`. -/
def branch6777 : Tr ℤ :=
  (Tr.node (-1345486111111111111111111114) (Tr.node (659282700421940928270042195) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) .nil .nil) (Tr.node (0) branch6375 .nil)) (Tr.node
    (0) (Tr.node (-352858151023288637967537050) .nil .nil) (Tr.node (0) branch5192 .nil)))
    (Tr.node (0) (Tr.node (-449409347714432460195172059) (Tr.node (-186011904761904761904761904)
    .nil .nil) (Tr.node (0) branch5770 .nil)) (Tr.node (0) (Tr.node (393081761006289308176100628)
    .nil .nil) (Tr.node (0) branch4798 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3026406613349006809759200732`. -/
def branch6778 : Tr ℤ :=
  (Tr.node (-3026406613349006809759200732) (Tr.node (0) (Tr.node (-1335786746682406885546313064)
    (Tr.node (-947379640561458743276925099) branch6764 branch6766) (Tr.node (0) branch6566
    branch6767)) (Tr.node (0) (Tr.node (1510830026455026455026455029) branch6768 branch6366)
    (Tr.node (0) branch6770 branch6570))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1241732804232804232804232807) branch6370 branch6772) (Tr.node (0) branch6774 branch6775))
    (Tr.node (0) (Tr.node (1604743128865935883479743133) branch6776 branch6571) (Tr.node (0)
    branch6777 branch6574))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-107388316151202749140893470`. -/
def branch6779 : Tr ℤ :=
  (Tr.node (-107388316151202749140893470) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6780 : Tr ℤ :=
  (Tr.node (0) (Tr.node (561683006535947712418300655) (Tr.node (425170068027210884353741496)
    (Tr.node (242954324586977648202137998) .nil .nil) (Tr.node (0) branch6187 .nil)) (Tr.node (0)
    (Tr.node (298685782556750298685782556) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-466666666666666666666666667) (Tr.node (-197784810126582278481012658) .nil .nil) (Tr.node
    (0) branch5773 .nil)) (Tr.node (0) (Tr.node (-439753737906772207563764291) branch6779 .nil)
    (Tr.node (0) branch4801 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-818312258990225091920007177`. -/
def branch6781 : Tr ℤ :=
  (Tr.node (-818312258990225091920007177) (Tr.node (598659003831417624521072798) (Tr.node
    (-396825396825396825396825397) (Tr.node (244140625000000000000000000) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) .nil (Tr.node (0) branch5775 .nil)) (Tr.node (0) (Tr.node (0) branch5958 .nil) (Tr.node
    (0) branch4803 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-121477162293488824101068999`. -/
def branch6782 : Tr ℤ :=
  (Tr.node (-121477162293488824101068999) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6783 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-680019782393669634025717113) (Tr.node (-441696113074204946996466431)
    (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch6190 .nil)) (Tr.node
    (0) (Tr.node (275330396475770925110132158) .nil .nil) (Tr.node (0) branch4501 .nil)))
    (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node (298685782556750298685782556)
    .nil .nil) (Tr.node (0) branch5593 .nil)) (Tr.node (0) (Tr.node (0) branch6782 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `135869565217391304347826086`. -/
def branch6784 : Tr ℤ :=
  (Tr.node (135869565217391304347826086) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6785 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) .nil .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil
    .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node (525210084033613445378151261)
    (Tr.node (-297441998810232004759071980) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) branch6784 .nil) (Tr.node (0) branch4806 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-157778479015462290943515304`. -/
def branch6786 : Tr ℤ :=
  (Tr.node (-157778479015462290943515304) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6787 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-759548611111111111111111111) (Tr.node (-334821428571428571428571429)
    (Tr.node (198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-363108206245461147421931735) .nil .nil) (Tr.node (0) branch5199 .nil))) (Tr.node (0)
    (Tr.node (-478927203065134099616858239) (Tr.node (254841997961264016309887869) .nil .nil)
    (Tr.node (0) branch5252 .nil)) (Tr.node (0) (Tr.node (0) branch6786 .nil) (Tr.node (0)
    branch4613 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-96450617283950617283950617`. -/
def branch6788 : Tr ℤ :=
  (Tr.node (-96450617283950617283950617) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1037073780129335684891240449`. -/
def branch6789 : Tr ℤ :=
  (Tr.node (1037073780129335684891240449) (Tr.node (0) (Tr.node (403225806451612903225806451)
    (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch6386 .nil)) (Tr.node
    (0) (Tr.node (334224598930481283422459893) .nil .nil) (Tr.node (0) branch5095 .nil)))
    (Tr.node (0) (Tr.node (462962962962962962962962963) .nil (Tr.node (0) branch5779 .nil))
    (Tr.node (0) (Tr.node (400641025641025641025641025) branch6788 .nil) (Tr.node (0) branch4808
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6790 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-648788927335640138408304499) (Tr.node (-468164794007490636704119850)
    (Tr.node (264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5003 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-318674314850223072020395156) .nil
    .nil) (Tr.node (0) branch5598 .nil)) (Tr.node (0) (Tr.node (-354777672658467360454115421)
    branch6580 .nil) (Tr.node (0) branch4616 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `151240169388989715668481548`. -/
def branch6791 : Tr ℤ :=
  (Tr.node (151240169388989715668481548) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-888627414790205487879906487`. -/
def branch6792 : Tr ℤ :=
  (Tr.node (-888627414790205487879906487) (Tr.node (-595238095238095238095238096) (Tr.node
    (381097560975609756097560975) (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0)
    branch6196 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4878 .nil))) (Tr.node (0) (Tr.node
    (-420026881720430107526881720) (Tr.node (-300300300300300300300300300) .nil .nil) (Tr.node
    (0) branch5297 .nil)) (Tr.node (0) (Tr.node (360750360750360750360750360) branch6791 .nil)
    (Tr.node (0) branch4813 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6793 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3269238326446051179127227887) (Tr.node (-1190641528049836024978543789)
    (Tr.node (0) branch6577 branch6780) (Tr.node (0) branch6781 branch6189)) (Tr.node (0)
    (Tr.node (1627468193052074631021999446) branch6380 branch6783) (Tr.node (0) branch6785
    branch6579))) (Tr.node (0) (Tr.node (2529572902488887643560718229) (Tr.node
    (-956267386679757813778432337) branch6384 branch6787) (Tr.node (0) branch6789 branch6790))
    (Tr.node (0) (Tr.node (1657048634844687476266423639) branch6582 branch6195) (Tr.node (0)
    branch6792 branch6584))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3533380194697712417838932402`. -/
def branch6794 : Tr ℤ :=
  (Tr.node (3533380194697712417838932402) (Tr.node (-5073567380053698030709761356) (Tr.node
    (-4496950804880307637570766008) (Tr.node (4865118175893864845657554790) branch6599
    branch6612) (Tr.node (0) branch6624 branch6633)) (Tr.node (0) (Tr.node
    (-4002295680808513428809041690) branch6644 branch6658) (Tr.node (0) branch6673 branch6685)))
    (Tr.node (0) (Tr.node (-4730480665012257254220831551) (Tr.node
    (-3009839082236922841934558789) branch6700 branch6712) (Tr.node (0) branch6724 branch6740))
    (Tr.node (0) (Tr.node (0) branch6753 branch6763) (Tr.node (0) branch6778 branch6793))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `723938223938223938223938226`. -/
def branch6795 : Tr ℤ :=
  (Tr.node (723938223938223938223938226) (Tr.node (-542534722222222222222222222) (Tr.node
    (347222222222222222222222222) .nil (Tr.node (0) branch4413 .nil)) (Tr.node (0) (Tr.node
    (313283208020050125313283208) .nil .nil) (Tr.node (0) branch4474 .nil))) (Tr.node (0)
    (Tr.node (405844155844155844155844156) (Tr.node (-279017857142857142857142857) .nil .nil)
    (Tr.node (0) branch5784 .nil)) (Tr.node (0) (Tr.node (292740046838407494145199063) .nil .nil)
    (Tr.node (0) branch4817 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-754381613756613756613756617`. -/
def branch6796 : Tr ℤ :=
  (Tr.node (-754381613756613756613756617) (Tr.node (578703703703703703703703704) (Tr.node
    (367647058823529411764705883) (Tr.node (-252016129032258064516129032) .nil .nil) (Tr.node (0)
    branch6200 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4413 .nil))) (Tr.node (0) (Tr.node
    (-459558823529411764705882352) (Tr.node (240847784200385356454720616) .nil .nil) (Tr.node (0)
    branch5786 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687830) branch6402 .nil)
    (Tr.node (0) branch4623 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `984071869488536155202821871`. -/
def branch6797 : Tr ℤ :=
  (Tr.node (984071869488536155202821871) (Tr.node (636990407673860911270983215) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) .nil .nil) (Tr.node (0)
    branch6203 .nil)) (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node
    (0) branch5212 .nil))) (Tr.node (0) (Tr.node (520833333333333333333333333) (Tr.node
    (-294811320754716981132075471) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch6569 .nil)
    (Tr.node (0) branch4626 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-632440476190476190476190478`. -/
def branch6798 : Tr ℤ :=
  (Tr.node (-632440476190476190476190478) (Tr.node (-588037634408602150537634409) (Tr.node
    (-279017857142857142857142857) (Tr.node (231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch5214
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) .nil .nil) (Tr.node
    (0) branch5244 .nil)) (Tr.node (0) (Tr.node (0) branch5449 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6799 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-616776315789473684210526317) (Tr.node (400641025641025641025641026)
    (Tr.node (251509054325955734406438631) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5018 .nil))) (Tr.node (0) (Tr.node (557040998217468805704099822)
    (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch5338 .nil)) (Tr.node
    (0) (Tr.node (-349813432835820895522388060) branch5856 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `133262260127931769722814498`. -/
def branch6800 : Tr ℤ :=
  (Tr.node (133262260127931769722814498) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `933012093726379440665154952`. -/
def branch6801 : Tr ℤ :=
  (Tr.node (933012093726379440665154952) (Tr.node (0) (Tr.node (-384221311475409836065573770)
    (Tr.node (-177556818181818181818181818) .nil .nil) (Tr.node (0) branch4528 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5216 .nil))) (Tr.node (0) (Tr.node (-520833333333333333333333333)
    (Tr.node (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (304136253041362530413625304) branch6800 .nil) (Tr.node (0) branch4820 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6802 : Tr ℤ :=
  (Tr.node (0) (Tr.node (616039426523297491039426524) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6003 .nil)) (Tr.node (0)
    (Tr.node (-367647058823529411764705882) .nil .nil) (Tr.node (0) branch5020 .nil))) (Tr.node
    (0) (Tr.node (0) .nil (Tr.node (0) branch5409 .nil)) (Tr.node (0) (Tr.node
    (-339673913043478260869565217) branch6176 .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `961356764928193499622071052`. -/
def branch6803 : Tr ℤ :=
  (Tr.node (961356764928193499622071052) (Tr.node (530478395061728395061728397) (Tr.node
    (-411184210526315789473684211) .nil (Tr.node (0) branch6209 .nil)) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) .nil .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (-434027777777777777777777778) (Tr.node (-297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch5611 .nil)) (Tr.node (0) (Tr.node (356125356125356125356125356) branch6597
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2322791617772020964958999949`. -/
def branch6804 : Tr ℤ :=
  (Tr.node (-2322791617772020964958999949) (Tr.node (0) (Tr.node (-1128197802745500113921166555)
    (Tr.node (-1455026455026455026455026457) branch6795 branch6587) (Tr.node (0) branch6796
    branch6395)) (Tr.node (0) (Tr.node (-1074735449735449735449735453) branch6202 branch6588)
    (Tr.node (0) branch6797 branch6590))) (Tr.node (0) (Tr.node (2024771269071387251086974785)
    (Tr.node (-874698837868480725623582769) branch6798 branch6592) (Tr.node (0) branch6594
    branch6799)) (Tr.node (0) (Tr.node (1446638393824066338686221733) branch6801 branch6802)
    (Tr.node (0) branch6803 branch6211))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `112917795844625112917795844`. -/
def branch6805 : Tr ℤ :=
  (Tr.node (112917795844625112917795844) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6806 : Tr ℤ :=
  (Tr.node (0) (Tr.node (540123456790123456790123457) (Tr.node (368731563421828908554572271)
    (Tr.node (-245098039215686274509803921) .nil .nil) (Tr.node (0) branch6402 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0)
    (Tr.node (-198412698412698412698412698) .nil .nil) (Tr.node (0) branch5796 .nil)) (Tr.node
    (0) (Tr.node (-393081761006289308176100628) branch6805 .nil) (Tr.node (0) branch4826 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-787180814354727398205659079`. -/
def branch6807 : Tr ℤ :=
  (Tr.node (-787180814354727398205659079) (Tr.node (602324263038548752834467121) (Tr.node
    (359195402298850574712643678) .nil (Tr.node (0) branch6213 .nil)) (Tr.node (0) (Tr.node
    (-341530054644808743169398907) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (496031746031746031746031746) (Tr.node (274725274725274725274725274) .nil .nil) (Tr.node (0)
    branch5265 .nil)) (Tr.node (0) (Tr.node (217013888888888888888888888) branch6049 .nil)
    (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-799162257495590828924162259`. -/
def branch6808 : Tr ℤ :=
  (Tr.node (-799162257495590828924162259) (Tr.node (454695767195767195767195768) (Tr.node
    (332446808510638297872340425) (Tr.node (-187687687687687687687687687) .nil .nil) (Tr.node (0)
    branch5869 .nil)) (Tr.node (0) (Tr.node (250501002004008016032064128) .nil .nil) (Tr.node (0)
    branch4448 .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (274122807017543859649122807) .nil .nil) (Tr.node (0) branch5799 .nil)) (Tr.node (0) (Tr.node
    (386996904024767801857585139) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1098078120136943666355431065`. -/
def branch6809 : Tr ℤ :=
  (Tr.node (1098078120136943666355431065) (Tr.node (635162601626016260162601626) (Tr.node
    (407166123778501628664495114) .nil (Tr.node (0) branch6217 .nil)) (Tr.node (0) (Tr.node
    (304878048780487804878048780) .nil .nil) (Tr.node (0) branch5221 .nil))) (Tr.node (0)
    (Tr.node (-439257028112449799196787149) .nil (Tr.node (0) branch4867 .nil)) (Tr.node (0)
    (Tr.node (-425170068027210884353741496) branch6604 .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-151331719128329297820823244`. -/
def branch6810 : Tr ℤ :=
  (Tr.node (-151331719128329297820823244) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-654248768472906403940886700`. -/
def branch6811 : Tr ℤ :=
  (Tr.node (-654248768472906403940886700) (Tr.node (0) (Tr.node (-375000000000000000000000000)
    (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node
    (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch5223 .nil)))
    (Tr.node (0) (Tr.node (-504032258064516129032258064) (Tr.node (-204248366013071895424836601)
    .nil .nil) (Tr.node (0) branch5801 .nil)) (Tr.node (0) (Tr.node (0) branch6810 .nil) (Tr.node
    (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6812 : Tr ℤ :=
  (Tr.node (0) (Tr.node (789141414141414141414141415) (Tr.node (-347222222222222222222222222)
    .nil (Tr.node (0) branch4715 .nil)) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil
    .nil) (Tr.node (0) branch4829 .nil))) (Tr.node (0) (Tr.node (-528381642512077294685990339)
    (Tr.node (301932367149758454106280193) .nil .nil) (Tr.node (0) branch5422 .nil)) (Tr.node (0)
    (Tr.node (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6813 : Tr ℤ :=
  (Tr.node (0) (Tr.node (789141414141414141414141415) (Tr.node (422297297297297297297297298)
    (Tr.node (-268240343347639484978540772) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (534188034188034188034188035) (Tr.node (258799171842650103519668737) .nil .nil)
    (Tr.node (0) branch5425 .nil)) (Tr.node (0) (Tr.node (298566878980891719745222930) branch6407
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6814 : Tr ℤ :=
  (Tr.node (0) (Tr.node (651041666666666666666666670) (Tr.node (-434027777777777777777777777)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5808 .nil)) (Tr.node (0)
    (Tr.node (0) branch6156 .nil) (Tr.node (0) branch4834 .nil))) (Tr.node (0) (Tr.node
    (-560897435897435897435897436) .nil (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node
    (-363372093023255813953488372) branch6410 .nil) (Tr.node (0) branch4429 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6815 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1764978810173843186310002225) (Tr.node (1802189343307764360395939346)
    (Tr.node (-955274470899470899470899473) branch6806 branch6600) (Tr.node (0) branch6807
    branch6601)) (Tr.node (0) (Tr.node (0) branch6808 branch6603) (Tr.node (0) branch6809
    branch6405))) (Tr.node (0) (Tr.node (-1227612984688161957711543255) (Tr.node (0) branch6811
    branch6607) (Tr.node (0) branch6608 branch6812)) (Tr.node (0) (Tr.node
    (1591816617662482324136459477) branch6609 branch6813) (Tr.node (0) branch6611 branch6814))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-602324263038548752834467122`. -/
def branch6816 : Tr ℤ :=
  (Tr.node (-602324263038548752834467122) (Tr.node (-520833333333333333333333333) (Tr.node
    (-367647058823529411764705883) (Tr.node (237191650853889943074003795) .nil .nil) (Tr.node (0)
    branch6413 .nil)) (Tr.node (0) (Tr.node (244618395303326810176125244) .nil .nil) (Tr.node (0)
    branch5278 .nil))) (Tr.node (0) (Tr.node (490196078431372549019607843) .nil (Tr.node (0)
    branch5811 .nil)) (Tr.node (0) (Tr.node (-391849529780564263322884012) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-110229276895943562610229276`. -/
def branch6817 : Tr ℤ :=
  (Tr.node (-110229276895943562610229276) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6818 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-516141141141141141141141143) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) (Tr.node (0) branch6225 .nil)) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch5020 .nil))) (Tr.node (0)
    (Tr.node (-535714285714285714285714286) .nil (Tr.node (0) branch5501 .nil)) (Tr.node (0)
    (Tr.node (-412541254125412541254125412) branch6817 .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6819 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-725210970464135021097046414) (Tr.node (376506024096385542168674699)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0)
    branch4705 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (315656565656565656565656565) branch6416 .nil) (Tr.node (0)
    branch4433 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-784632034632034632034632035`. -/
def branch6820 : Tr ℤ :=
  (Tr.node (-784632034632034632034632035) (Tr.node (556865828092243186582809224) (Tr.node (0)
    .nil (Tr.node (0) branch5221 .nil)) (Tr.node (0) (Tr.node (-333333333333333333333333333) .nil
    .nil) .nil)) (Tr.node (0) (Tr.node (-390625000000000000000000000) (Tr.node
    (-284738041002277904328018223) .nil .nil) (Tr.node (0) branch5813 .nil)) (Tr.node (0)
    (Tr.node (301204819277108433734939759) branch5449 .nil) (Tr.node (0) branch4837 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6821 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047620) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) .nil .nil) (Tr.node (0) branch6023 .nil)) (Tr.node (0)
    (Tr.node (336927223719676549865229110) .nil .nil) (Tr.node (0) branch5041 .nil))) (Tr.node
    (0) (Tr.node (450102880658436213991769548) (Tr.node (162760416666666666666666666) .nil .nil)
    (Tr.node (0) branch5624 .nil)) (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil)
    (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-868373524623524623524623526`. -/
def branch6822 : Tr ℤ :=
  (Tr.node (-868373524623524623524623526) (Tr.node (-556229773462783171521035600) (Tr.node
    (-405844155844155844155844156) (Tr.node (-198412698412698412698412698) .nil .nil) (Tr.node
    (0) branch6229 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5234 .nil))) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (277777777777777777777777777) .nil .nil) (Tr.node (0)
    branch5626 .nil)) (Tr.node (0) (Tr.node (369822485207100591715976331) branch6614 .nil)
    (Tr.node (0) branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6823 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-625000000000000000000000002) (Tr.node (461254612546125461254612546)
    (Tr.node (-272331154684095860566448801) .nil .nil) (Tr.node (0) branch6028 .nil)) (Tr.node
    (0) (Tr.node (-377643504531722054380664652) .nil .nil) (Tr.node (0) branch4844 .nil)))
    (Tr.node (0) (Tr.node (476579520697167755991285404) .nil (Tr.node (0) branch5285 .nil))
    (Tr.node (0) (Tr.node (-252016129032258064516129032) branch5839 .nil) (Tr.node (0) branch4441
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-152625152625152625152625152`. -/
def branch6824 : Tr ℤ :=
  (Tr.node (-152625152625152625152625152) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `939849624060150375939849624`. -/
def branch6825 : Tr ℤ :=
  (Tr.node (939849624060150375939849624) (Tr.node (-498188405797101449275362321) (Tr.node
    (367647058823529411764705883) (Tr.node (231910946196660482374768089) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 .nil)) (Tr.node (0) (Tr.node
    (338753387533875338753387533) branch6824 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6826 : Tr ℤ :=
  (Tr.node (0) (Tr.node (639619883040935672514619883) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-447341513292433537832310839) (Tr.node (223613595706618962432915921) .nil .nil) (Tr.node (0)
    branch5630 .nil)) (Tr.node (0) (Tr.node (396825396825396825396825396) branch6622 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-149700598802395209580838323`. -/
def branch6827 : Tr ℤ :=
  (Tr.node (-149700598802395209580838323) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6828 : Tr ℤ :=
  (Tr.node (0) (Tr.node (835905349794238683127572017) (Tr.node (-480769230769230769230769231)
    (Tr.node (-277161862527716186252771618) .nil .nil) (Tr.node (0) branch5822 .nil)) (Tr.node
    (0) (Tr.node (0) branch6827 .nil) (Tr.node (0) branch4848 .nil))) (Tr.node (0) (Tr.node
    (595238095238095238095238095) (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0)
    branch5212 .nil)) (Tr.node (0) (Tr.node (340909090909090909090909091) branch6425 .nil)
    (Tr.node (0) branch4445 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2066434663155436215864650160`. -/
def branch6829 : Tr ℤ :=
  (Tr.node (-2066434663155436215864650160) (Tr.node (2595924825745367077349785552) (Tr.node
    (1766409878160609154761201548) (Tr.node (1252480158730158730158730160) branch6816 branch6613)
    (Tr.node (0) branch6818 branch6819)) (Tr.node (0) (Tr.node (1462093573988735279057859707)
    branch6820 branch6821) (Tr.node (0) branch6822 branch6419))) (Tr.node (0) (Tr.node
    (2041953630003748183447907149) (Tr.node (1097282347282347282347282351) branch6420 branch6617)
    (Tr.node (0) branch6619 branch6823)) (Tr.node (0) (Tr.node (-995748442078081967278643179)
    branch6825 branch6424) (Tr.node (0) branch6826 branch6828))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-622072599531615925058548011`. -/
def branch6830 : Tr ℤ :=
  (Tr.node (-622072599531615925058548011) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch6243 .nil)) (Tr.node (0)
    (Tr.node (299760191846522781774580335) .nil .nil) (Tr.node (0) branch5244 .nil))) (Tr.node
    (0) (Tr.node (-496031746031746031746031746) (Tr.node (-280898876404494382022471910) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (0) branch6618 .nil) (Tr.node (0) branch4851 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `134408602150537634408602150`. -/
def branch6831 : Tr ℤ :=
  (Tr.node (134408602150537634408602150) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-804673721340388007054673723`. -/
def branch6832 : Tr ℤ :=
  (Tr.node (-804673721340388007054673723) (Tr.node (481442577030812324929971990) (Tr.node
    (328947368421052631578947369) (Tr.node (-253549695740365111561866125) .nil .nil) (Tr.node (0)
    branch6233 .nil)) (Tr.node (0) (Tr.node (-223214285714285714285714285) .nil .nil) (Tr.node
    (0) branch5246 .nil))) (Tr.node (0) (Tr.node (541125541125541125541125541) (Tr.node
    (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5636 .nil)) (Tr.node (0) (Tr.node
    (396825396825396825396825396) branch6831 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-104166666666666666666666666`. -/
def branch6833 : Tr ℤ :=
  (Tr.node (-104166666666666666666666666) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6834 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-482253086419753086419753087) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node
    (0) (Tr.node (316455696202531645569620253) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-517955801104972375690607735) (Tr.node (-178062678062678062678062678) .nil .nil) (Tr.node
    (0) branch4813 .nil)) (Tr.node (0) (Tr.node (353107344632768361581920903) branch6833 .nil)
    (Tr.node (0) branch4854 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6835 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047619) (Tr.node (405844155844155844155844156) .nil
    (Tr.node (0) branch6037 .nil)) .nil) (Tr.node (0) (Tr.node (523450586264656616415410385)
    (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0)
    (Tr.node (281531531531531531531531532) branch6626 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1099812610229276895943562612`. -/
def branch6836 : Tr ℤ :=
  (Tr.node (1099812610229276895943562612) (Tr.node (655864197530864197530864198) (Tr.node
    (-409388646288209606986899564) .nil (Tr.node (0) branch6237 .nil)) (Tr.node (0) (Tr.node
    (291375291375291375291375291) .nil .nil) (Tr.node (0) branch5249 .nil))) (Tr.node (0)
    (Tr.node (-441919191919191919191919192) (Tr.node (-234962406015037593984962406) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch5856 .nil) (Tr.node (0)
    branch4662 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6837 : Tr ℤ :=
  (Tr.node (0) (Tr.node (625000000000000000000000002) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) .nil .nil) (Tr.node (0) branch5037 .nil)) (Tr.node (0)
    (Tr.node (365497076023391812865497076) branch6325 .nil) (Tr.node (0) branch4856 .nil)))
    (Tr.node (0) (Tr.node (-548245614035087719298245614) (Tr.node (-224014336917562724014336917)
    .nil .nil) (Tr.node (0) branch4834 .nil)) (Tr.node (0) (Tr.node
    (-359195402298850574712643678) .nil .nil) (Tr.node (0) branch4450 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-151515151515151515151515151`. -/
def branch6838 : Tr ℤ :=
  (Tr.node (-151515151515151515151515151) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063493`. -/
def branch6839 : Tr ℤ :=
  (Tr.node (-992063492063492063492063493) (Tr.node (-602617079889807162534435262) (Tr.node
    (343406593406593406593406593) (Tr.node (216262975778546712802768166) .nil .nil) (Tr.node (0)
    branch6240 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5066 .nil))) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (-283446712018140589569160997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-399361022364217252396166134) branch6838 .nil) (Tr.node (0) branch4651
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `127420998980632008154943934`. -/
def branch6840 : Tr ℤ :=
  (Tr.node (127420998980632008154943934) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `799162257495590828924162259`. -/
def branch6841 : Tr ℤ :=
  (Tr.node (799162257495590828924162259) (Tr.node (-591856060606060606060606060) (Tr.node
    (372023809523809523809523810) .nil (Tr.node (0) branch6243 .nil)) (Tr.node (0) (Tr.node
    (313283208020050125313283208) .nil .nil) (Tr.node (0) branch5254 .nil))) (Tr.node (0)
    (Tr.node (440140845070422535211267606) (Tr.node (-288683602771362586605080831) .nil .nil)
    (Tr.node (0) branch5436 .nil)) (Tr.node (0) (Tr.node (0) branch6840 .nil) (Tr.node (0)
    branch4666 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6842 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-707304526748971193415637861) (Tr.node (448028673835125448028673835)
    (Tr.node (-268817204301075268817204301) .nil .nil) (Tr.node (0) branch5532 .nil)) .nil)
    (Tr.node (0) (Tr.node (470430107526881720430107528) (Tr.node (233644859813084112149532710)
    .nil .nil) (Tr.node (0) branch5447 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947369)
    branch6300 .nil) (Tr.node (0) branch4456 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `112511251125112511251125112`. -/
def branch6843 : Tr ℤ :=
  (Tr.node (112511251125112511251125112) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6844 : Tr ℤ :=
  (Tr.node (0) (Tr.node (897988505747126436781609196) (Tr.node (-485751295336787564766839378)
    .nil (Tr.node (0) branch5832 .nil)) (Tr.node (0) (Tr.node (365497076023391812865497076)
    branch6843 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node
    (-565245478036175710594315246) (Tr.node (-324675324675324675324675324) .nil .nil) (Tr.node
    (0) branch5449 .nil)) (Tr.node (0) (Tr.node (-301932367149758454106280193) branch6438 .nil)
    (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6845 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3058305269107567800939053814) (Tr.node (-1263353385594472181908514679)
    (Tr.node (-1513930224867724867724867728) branch6830 branch6035) (Tr.node (0) branch6832
    branch6431)) (Tr.node (0) (Tr.node (-1177919998408720213231491428) branch6834 branch6835)
    (Tr.node (0) branch6836 branch6837))) (Tr.node (0) (Tr.node (-1705840007972149382760033360)
    (Tr.node (-927579365079365079365079367) branch6839 branch6630) (Tr.node (0) branch6435
    branch6631)) (Tr.node (0) (Tr.node (0) branch6841 branch6842) (Tr.node (0) branch6632
    branch6844))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-762322472848788638262322475`. -/
def branch6846 : Tr ℤ :=
  (Tr.node (-762322472848788638262322475) (Tr.node (0) (Tr.node (325520833333333333333333333)
    (Tr.node (189107413010590015128593040) .nil .nil) (Tr.node (0) branch6247 .nil)) (Tr.node (0)
    (Tr.node (-340136054421768707482993197) .nil .nil) (Tr.node (0) branch5259 .nil))) (Tr.node
    (0) (Tr.node (504032258064516129032258064) (Tr.node (-231481481481481481481481481) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (308641975308641975308641975) branch6217 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6847 : Tr ℤ :=
  (Tr.node (0) (Tr.node (813802083333333333333333334) (Tr.node (-390625000000000000000000000)
    (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch6049 .nil)) (Tr.node (0)
    (Tr.node (-372578241430700447093889716) .nil .nil) (Tr.node (0) branch4878 .nil))) (Tr.node
    (0) (Tr.node (479714912280701754385964913) .nil .nil) (Tr.node (0) (Tr.node
    (318877551020408163265306122) branch6443 .nil) (Tr.node (0) branch4462 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `132696390658174097664543524`. -/
def branch6848 : Tr ℤ :=
  (Tr.node (132696390658174097664543524) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-777563277563277563277563279`. -/
def branch6849 : Tr ℤ :=
  (Tr.node (-777563277563277563277563279) (Tr.node (542534722222222222222222223) (Tr.node
    (-378787878787878787878787879) (Tr.node (-248262164846077457795431976) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) .nil .nil) (Tr.node (0) branch5261
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) .nil .nil) (Tr.node
    (0) branch5837 .nil)) (Tr.node (0) (Tr.node (385802469135802469135802469) branch6848 .nil)
    (Tr.node (0) branch4867 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6850 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553542673107890499194847021) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) .nil .nil) (Tr.node (0) branch6251 .nil)) .nil)
    (Tr.node (0) (Tr.node (400641025641025641025641026) (Tr.node (221238938053097345132743362)
    .nil .nil) (Tr.node (0) branch5648 .nil)) (Tr.node (0) (Tr.node (396825396825396825396825396)
    branch6637 .nil) (Tr.node (0) branch4672 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-151057401812688821752265861`. -/
def branch6851 : Tr ℤ :=
  (Tr.node (-151057401812688821752265861) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6852 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-542534722222222222222222222) (Tr.node (-372763419483101391650099403)
    .nil (Tr.node (0) branch5130 .nil)) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil
    .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node (-500000000000000000000000000)
    (Tr.node (-281848928974069898534385569) .nil .nil) (Tr.node (0) branch5841 .nil)) (Tr.node
    (0) (Tr.node (0) branch6851 .nil) (Tr.node (0) branch4870 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-688742930122240467068053278`. -/
def branch6853 : Tr ℤ :=
  (Tr.node (-688742930122240467068053278) (Tr.node (-532945736434108527131782947) (Tr.node
    (347222222222222222222222222) (Tr.node (-254323499491353001017293997) .nil .nil) (Tr.node (0)
    branch6254 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4732 .nil))) (Tr.node (0) (Tr.node
    (545851528384279475982532751) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch6639 .nil)
    (Tr.node (0) branch4677 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1002846790890269151138716358`. -/
def branch6854 : Tr ℤ :=
  (Tr.node (1002846790890269151138716358) (Tr.node (454695767195767195767195768) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch6256 .nil)) (Tr.node (0) (Tr.node (-336473755047106325706594885) .nil .nil)
    (Tr.node (0) branch5265 .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) .nil
    (Tr.node (0) branch5844 .nil)) (Tr.node (0) (Tr.node (-406504065040650406504065040)
    branch6470 .nil) (Tr.node (0) branch4874 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6855 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (416666666666666666666666667)
    (Tr.node (-267379679144385026737967914) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) (Tr.node (0) branch5066 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-340290381125226860254083485) branch6450 .nil) (Tr.node (0) branch4471 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-807274200760116253073999555`. -/
def branch6856 : Tr ℤ :=
  (Tr.node (-807274200760116253073999555) (Tr.node (-675154320987654320987654321) (Tr.node
    (385802469135802469135802469) (Tr.node (193798449612403100775193798) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-351617440225035161744022503) .nil .nil) (Tr.node (0) branch5068
    .nil))) (Tr.node (0) (Tr.node (-445973496432212028542303772) (Tr.node
    (-224014336917562724014336917) .nil .nil) (Tr.node (0) branch5653 .nil)) (Tr.node (0)
    (Tr.node (0) branch6642 .nil) (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6857 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) (Tr.node
    (263713080168776371308016877) .nil .nil) (Tr.node (0) branch5847 .nil)) (Tr.node (0) (Tr.node
    (357142857142857142857142857) branch5464 .nil) .nil)) (Tr.node (0) (Tr.node
    (-554499366286438529784537389) (Tr.node (241779497098646034816247582) .nil .nil) (Tr.node (0)
    branch5458 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4474 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6858 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1309278662146645078357661528) (Tr.node (1632168406526175949734846982)
    (Tr.node (-909785210380448475686570927) branch6442 branch6634) (Tr.node (0) branch6846
    branch6847)) (Tr.node (0) (Tr.node (1501873897707231040564373900) branch6849 branch6636)
    (Tr.node (0) branch6850 branch6446))) (Tr.node (0) (Tr.node (1913218458450727928977632937)
    (Tr.node (1260188760188760188760188764) branch6852 branch6448) (Tr.node (0) branch6853
    branch6449)) (Tr.node (0) (Tr.node (1493595988867370446317814743) branch6854 branch6855)
    (Tr.node (0) branch6856 branch6857))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `125502008032128514056224899`. -/
def branch6859 : Tr ℤ :=
  (Tr.node (125502008032128514056224899) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-617015098722415795586527297`. -/
def branch6860 : Tr ℤ :=
  (Tr.node (-617015098722415795586527297) (Tr.node (540123456790123456790123457) (Tr.node
    (-369822485207100591715976331) .nil (Tr.node (0) branch6453 .nil)) (Tr.node (0) .nil (Tr.node
    (0) branch5269 .nil))) (Tr.node (0) (Tr.node (-408496732026143790849673202) (Tr.node
    (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5392 .nil)) (Tr.node (0) (Tr.node
    (-393700787401574803149606299) branch6859 .nil) (Tr.node (0) branch4878 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-152160681679853925745587340`. -/
def branch6861 : Tr ℤ :=
  (Tr.node (-152160681679853925745587340) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `948060675883256528417818742`. -/
def branch6862 : Tr ℤ :=
  (Tr.node (948060675883256528417818742) (Tr.node (563959660297239915074309979) (Tr.node
    (352443609022556390977443609) (Tr.node (-162760416666666666666666666) .nil .nil) (Tr.node (0)
    branch4895 .nil)) (Tr.node (0) (Tr.node (320512820512820512820512820) .nil .nil) (Tr.node (0)
    branch4867 .nil))) (Tr.node (0) (Tr.node (-516528925619834710743801653) (Tr.node
    (-285714285714285714285714285) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch6861 .nil)
    (Tr.node (0) branch4880 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6863 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-670077972709551656920077973) (Tr.node (438596491228070175438596491)
    (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0) branch6063 .nil)) (Tr.node (0)
    (Tr.node (-366032210834553440702781844) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch4651 .nil)) (Tr.node (0) (Tr.node (294811320754716981132075471) branch6650 .nil)
    (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6864 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-474683544303797468354430380)
    .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) branch6470 .nil) (Tr.node (0)
    branch4882 .nil))) (Tr.node (0) (Tr.node (496031746031746031746031747) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5464 .nil)) (Tr.node (0)
    (Tr.node (-330687830687830687830687830) branch5157 .nil) (Tr.node (0) branch4480 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6865 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-600137174211248285322359398) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) .nil .nil) (Tr.node (0) branch6263 .nil)) (Tr.node (0)
    (Tr.node (-331125827814569536423841059) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-505390835579514824797843666) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch5682 .nil)) (Tr.node (0) (Tr.node (378787878787878787878787878) branch6176 .nil)
    (Tr.node (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `979662698412698412698412700`. -/
def branch6866 : Tr ℤ :=
  (Tr.node (979662698412698412698412700) (Tr.node (-504772393538913362701908958) (Tr.node
    (-388198757763975155279503106) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) .nil .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-473484848484848484848484848) (Tr.node
    (-288350634371395617070357554) .nil .nil) (Tr.node (0) branch5856 .nil)) (Tr.node (0)
    (Tr.node (357142857142857142857142857) branch6425 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6867 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-715648854961832061068702291) (Tr.node (-372023809523809523809523810)
    (Tr.node (231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (291375291375291375291375291) branch5449 .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-324254215304798962386511024) .nil .nil) (Tr.node (0) branch5471
    .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch5930 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6868 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2036593028181389553841391302) (Tr.node (-1106333242565400019968340416)
    (Tr.node (1230089836860670194003527340) branch6860 branch6647) (Tr.node (0) branch6261
    branch6648)) (Tr.node (0) (Tr.node (0) branch6862 branch6863) (Tr.node (0) branch6652
    branch6864))) (Tr.node (0) (Tr.node (0) (Tr.node (1302496693121693121693121695) branch6865
    branch6653) (Tr.node (0) branch6460 branch6654)) (Tr.node (0) (Tr.node
    (-932288784732393754950145931) branch6866 branch6462) (Tr.node (0) branch6657 branch6867))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-120656370656370656370656370`. -/
def branch6869 : Tr ℤ :=
  (Tr.node (-120656370656370656370656370) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-607142857142857142857142859`. -/
def branch6870 : Tr ℤ :=
  (Tr.node (-607142857142857142857142859) (Tr.node (616370808678500986193293885) (Tr.node
    (-274122807017543859649122807) (Tr.node (183553597650513950073421439) .nil .nil) (Tr.node (0)
    branch6466 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node
    (0) branch5474 .nil))) (Tr.node (0) (Tr.node (-492125984251968503937007874) (Tr.node
    (-279955207166853303471444568) .nil .nil) (Tr.node (0) branch5859 .nil)) (Tr.node (0)
    (Tr.node (0) branch6869 .nil) (Tr.node (0) branch4891 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `127811860940695296523517382`. -/
def branch6871 : Tr ℤ :=
  (Tr.node (127811860940695296523517382) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `959913286302175191064079954`. -/
def branch6872 : Tr ℤ :=
  (Tr.node (959913286302175191064079954) (Tr.node (-518476621417797888386123681) (Tr.node
    (-393081761006289308176100629) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) .nil .nil) (Tr.node (0) branch5285
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) branch6871 .nil) (Tr.node (0) branch4696
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1000330687830687830687830688`. -/
def branch6873 : Tr ℤ :=
  (Tr.node (-1000330687830687830687830688) (Tr.node (-483473980309423347398030944) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) .nil .nil) (Tr.node (0) branch6267 .nil)) (Tr.node
    (0) (Tr.node (277777777777777777777777777) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-513698630136986301369863013) (Tr.node (-186011904761904761904761904) .nil .nil) (Tr.node
    (0) branch5411 .nil)) (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) (Tr.node
    (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6874 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-662331406551059730250481697) (Tr.node (0) (Tr.node
    (257201646090534979423868312) .nil .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5084 .nil))) (Tr.node (0)
    (Tr.node (518242122719734660033167496) (Tr.node (-307503075030750307503075030) .nil .nil)
    (Tr.node (0) branch5479 .nil)) (Tr.node (0) (Tr.node (315656565656565656565656565) branch6663
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `138427464008859357696566998`. -/
def branch6875 : Tr ℤ :=
  (Tr.node (138427464008859357696566998) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-648656898656898656898656899`. -/
def branch6876 : Tr ℤ :=
  (Tr.node (-648656898656898656898656899) (Tr.node (540123456790123456790123457) (Tr.node
    (-374251497005988023952095808) (Tr.node (-246791707798617966436327739) .nil .nil) (Tr.node
    (0) branch5760 .nil)) (Tr.node (0) (Tr.node (247524752475247524752475247) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-434027777777777777777777777) (Tr.node (-282485875706214689265536723)
    .nil .nil) (Tr.node (0) branch5867 .nil)) (Tr.node (0) (Tr.node (330687830687830687830687830)
    branch6875 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6877 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604939) (Tr.node (-462962962962962962962962963)
    (Tr.node (257731958762886597938144329) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch4897 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-351782363977485928705440900) branch6174 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-152718387293830177153329260`. -/
def branch6878 : Tr ℤ :=
  (Tr.node (-152718387293830177153329260) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `930059523809523809523809525`. -/
def branch6879 : Tr ℤ :=
  (Tr.node (930059523809523809523809525) (Tr.node (-588037634408602150537634408) (Tr.node
    (337230215827338129496402878) .nil (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node
    (-337381916329284750337381916) .nil .nil) (Tr.node (0) branch5292 .nil))) (Tr.node (0)
    (Tr.node (-525210084033613445378151261) .nil (Tr.node (0) branch5869 .nil)) (Tr.node (0)
    (Tr.node (-284090909090909090909090909) branch6878 .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6880 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-694444444444444444444444446) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch6083 .nil)) (Tr.node (0)
    (Tr.node (-369276218611521418020679468) .nil .nil) (Tr.node (0) branch5089 .nil))) (Tr.node
    (0) (Tr.node (-497724687144482366325369739) (Tr.node (-219298245614035087719298245) .nil
    .nil) (Tr.node (0) branch4891 .nil)) (Tr.node (0) (Tr.node (284090909090909090909090909) .nil
    .nil) (Tr.node (0) branch4495 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2748338696872923191469285716`. -/
def branch6881 : Tr ℤ :=
  (Tr.node (-2748338696872923191469285716) (Tr.node (2552963756194385245666199484) (Tr.node
    (1973778705321102981921695374) (Tr.node (0) branch6870 branch6661) (Tr.node (0) branch6872
    branch6469)) (Tr.node (0) (Tr.node (-1000185649308456326000185653) branch6873 branch6874)
    (Tr.node (0) branch6666 branch6471))) (Tr.node (0) (Tr.node (-1162069055712081683081288360)
    (Tr.node (-776804432464809823300389343) branch6876 branch6667) (Tr.node (0) branch6669
    branch6877)) (Tr.node (0) (Tr.node (0) branch6879 branch6880) (Tr.node (0) branch6672
    branch6474))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-152346130408287629494210847`. -/
def branch6882 : Tr ℤ :=
  (Tr.node (-152346130408287629494210847) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-821995464852607709750566895`. -/
def branch6883 : Tr ℤ :=
  (Tr.node (-821995464852607709750566895) (Tr.node (0) (Tr.node (-289351851851851851851851852)
    (Tr.node (-249750249750249750249750249) .nil .nil) (Tr.node (0) branch6280 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4445 .nil))) (Tr.node (0) (Tr.node (-469924812030075187969924812)
    (Tr.node (-286368843069873997709049255) .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node
    (0) (Tr.node (-405186385737439222042139384) branch6882 .nil) (Tr.node (0) branch4905 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1036605118237771298995788795`. -/
def branch6884 : Tr ℤ :=
  (Tr.node (1036605118237771298995788795) (Tr.node (516141141141141141141141143) (Tr.node (0)
    .nil (Tr.node (0) branch6283 .nil)) (Tr.node (0) (Tr.node (-350631136044880785413744740) .nil
    .nil) (Tr.node (0) branch5095 .nil))) (Tr.node (0) (Tr.node (473484848484848484848484849)
    (Tr.node (-208333333333333333333333333) .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node
    (0) (Tr.node (-427350427350427350427350427) .nil .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-149432157800358637178720860`. -/
def branch6885 : Tr ℤ :=
  (Tr.node (-149432157800358637178720860) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6886 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-684306569343065693430656934) (Tr.node (-477099236641221374045801526)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch5880 .nil)) (Tr.node
    (0) (Tr.node (-239463601532567049808429118) branch6885 .nil) (Tr.node (0) branch4907 .nil)))
    (Tr.node (0) (Tr.node (588512241054613935969868173) (Tr.node (297619047619047619047619047)
    .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-359884836852207293666026872) branch5682 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `767668178382464096749811037`. -/
def branch6887 : Tr ℤ :=
  (Tr.node (767668178382464096749811037) (Tr.node (0) (Tr.node (-377263581488933601609657948)
    (Tr.node (-154320987654320987654320987) .nil .nil) (Tr.node (0) branch5265 .nil)) (Tr.node
    (0) (Tr.node (-332005312084993359893758300) .nil .nil) (Tr.node (0) branch5302 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (262605042016806722689075630) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (0) branch6367 .nil) (Tr.node (0) branch4909 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-100160256410256410256410256`. -/
def branch6888 : Tr ℤ :=
  (Tr.node (-100160256410256410256410256) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6889 : Tr ℤ :=
  (Tr.node (0) (Tr.node (477430555555555555555555556) (Tr.node (389408099688473520249221183) .nil
    (Tr.node (0) branch5908 .nil)) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (216637781629116117850953206) .nil .nil) (Tr.node (0) branch5883 .nil)) (Tr.node (0) (Tr.node
    (341530054644808743169398907) branch6888 .nil) (Tr.node (0) branch4713 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6890 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-711697722567287784679089028) (Tr.node (-449640287769784172661870504)
    (Tr.node (224014336917562724014336917) .nil .nil) (Tr.node (0) branch6046 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5102 .nil))) (Tr.node (0) (Tr.node (434027777777777777777777777)
    (Tr.node (-312109862671660424469413233) .nil .nil) (Tr.node (0) branch5278 .nil)) (Tr.node
    (0) (Tr.node (-344036697247706422018348624) .nil .nil) (Tr.node (0) branch4510 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-150150150150150150150150150`. -/
def branch6891 : Tr ℤ :=
  (Tr.node (-150150150150150150150150150) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6892 : Tr ℤ :=
  (Tr.node (0) (Tr.node (753586691086691086691086693) (Tr.node (0) (Tr.node
    (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (356125356125356125356125356) branch6891 .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333334) .nil (Tr.node (0) branch4959 .nil)) (Tr.node (0)
    (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4335 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6893 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3315187224031084513202271654) (Tr.node (0) (Tr.node
    (-859353244221665274296853245) branch6477 branch6674) (Tr.node (0) branch6676 branch6677))
    (Tr.node (0) (Tr.node (-1061469731238665770116347784) branch6883 branch6678) (Tr.node (0)
    branch6884 branch6886))) (Tr.node (0) (Tr.node (-1790687143216578165430371849) (Tr.node
    (-1725777116402116402116402119) branch6887 branch6680) (Tr.node (0) branch6681 branch6682))
    (Tr.node (0) (Tr.node (-1094009990541091019559919086) branch6889 branch6890) (Tr.node (0)
    branch6684 branch6892))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-150285542530808536218815749`. -/
def branch6894 : Tr ℤ :=
  (Tr.node (-150285542530808536218815749) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-595238095238095238095238096`. -/
def branch6895 : Tr ℤ :=
  (Tr.node (-595238095238095238095238096) (Tr.node (-570776255707762557077625571) (Tr.node
    (304878048780487804878048780) (Tr.node (-244259892525647288715192965) .nil .nil) (Tr.node (0)
    branch5760 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4584 .nil))) (Tr.node (0) (Tr.node
    (-422297297297297297297297297) (Tr.node (-279173646007816862088218872) .nil .nil) (Tr.node
    (0) branch5887 .nil)) (Tr.node (0) (Tr.node (-390930414386239249413604378) branch6894 .nil)
    (Tr.node (0) branch4914 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6896 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (411184210526315789473684211) (Tr.node
    (-269541778975741239892183288) .nil .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5108 .nil))) (Tr.node
    (0) (Tr.node (542534722222222222222222222) (Tr.node (297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (330687830687830687830687831) branch6489
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `138888888888888888888888888`. -/
def branch6897 : Tr ℤ :=
  (Tr.node (138888888888888888888888888) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `870811287477954144620811289`. -/
def branch6898 : Tr ℤ :=
  (Tr.node (870811287477954144620811289) (Tr.node (-491898148148148148148148149) (Tr.node
    (330105633802816901408450704) (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4955 .nil)) (Tr.node (0) (Tr.node (276854928017718715393133997) .nil .nil) (Tr.node (0)
    branch5312 .nil))) (Tr.node (0) (Tr.node (469924812030075187969924812) (Tr.node
    (-284252416145537237066515065) .nil .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0)
    (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-851989118498552460816611763`. -/
def branch6899 : Tr ℤ :=
  (Tr.node (-851989118498552460816611763) (Tr.node (-552208835341365461847389559) (Tr.node
    (378787878787878787878787879) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-294985250737463126843657817) .nil .nil) (Tr.node (0) branch5693 .nil))
    (Tr.node (0) (Tr.node (-315656565656565656565656565) branch5436 .nil) (Tr.node (0) branch4722
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `113224637681159420289855072`. -/
def branch6900 : Tr ℤ :=
  (Tr.node (113224637681159420289855072) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6901 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (-336021505376344086021505376)
    (Tr.node (236742424242424242424242424) .nil .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0)
    (Tr.node (-329163923633969716919025674) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (468750000000000000000000000) .nil (Tr.node (0) branch5896 .nil)) (Tr.node (0) (Tr.node (0)
    branch6900 .nil) (Tr.node (0) branch4918 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-684807256235827664399092973`. -/
def branch6902 : Tr ℤ :=
  (Tr.node (-684807256235827664399092973) (Tr.node (-620039682539682539682539683) (Tr.node
    (-297619047619047619047619047) .nil (Tr.node (0) branch6298 .nil)) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) (Tr.node (0) branch5316 .nil))) (Tr.node (0)
    (Tr.node (-545851528384279475982532751) (Tr.node (267094017094017094017094017) .nil .nil)
    (Tr.node (0) branch5695 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    branch6693 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `979662698412698412698412699`. -/
def branch6903 : Tr ℤ :=
  (Tr.node (979662698412698412698412699) (Tr.node (0) (Tr.node (-384615384615384615384615384)
    (Tr.node (218531468531468531468531468) .nil .nil) (Tr.node (0) branch6300 .nil)) (Tr.node (0)
    (Tr.node (252016129032258064516129032) .nil .nil) (Tr.node (0) branch5318 .nil))) (Tr.node
    (0) (Tr.node (520833333333333333333333333) (Tr.node (-220458553791887125220458553) .nil .nil)
    (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (385802469135802469135802469) branch6174
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1297949735449735449735449738`. -/
def branch6904 : Tr ℤ :=
  (Tr.node (-1297949735449735449735449738) (Tr.node (-574352548036758563074352548) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) (Tr.node (0)
    branch5887 .nil)) (Tr.node (0) (Tr.node (292397660818713450292397660) .nil .nil) (Tr.node (0)
    branch4966 .nil))) (Tr.node (0) (Tr.node (-337577160493827160493827161) .nil (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (-428449014567266495287060839) branch6698 .nil)
    (Tr.node (0) branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6905 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-691881918819188191881918820) (Tr.node (398089171974522292993630573)
    (Tr.node (-276701715550636413945766463) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) branch6176 .nil) (Tr.node (0) branch4923 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5508 .nil))
    (Tr.node (0) (Tr.node (344669117647058823529411764) branch6495 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2227619394875284139208279660`. -/
def branch6906 : Tr ℤ :=
  (Tr.node (-2227619394875284139208279660) (Tr.node (-1293743028650595242597068797) (Tr.node (0)
    (Tr.node (1230089836860670194003527338) branch6895 branch6687) (Tr.node (0) branch6688
    branch6896)) (Tr.node (0) (Tr.node (0) branch6898 branch6689) (Tr.node (0) branch6899
    branch6691))) (Tr.node (0) (Tr.node (1922249602452838246306737274) (Tr.node
    (1281415343915343915343915345) branch6901 branch6692) (Tr.node (0) branch6902 branch6695))
    (Tr.node (0) (Tr.node (-1101778708374311305690386305) branch6903 branch6697) (Tr.node (0)
    branch6904 branch6905))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-150647785477553479963844531`. -/
def branch6907 : Tr ℤ :=
  (Tr.node (-150647785477553479963844531) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `562169312169312169312169314`. -/
def branch6908 : Tr ℤ :=
  (Tr.node (562169312169312169312169314) (Tr.node (-612745098039215686274509803) (Tr.node
    (-369458128078817733990147783) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    .nil .nil) (Tr.node (0) branch5511 .nil))) (Tr.node (0) (Tr.node
    (469924812030075187969924812) (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch5903 .nil)) (Tr.node (0) (Tr.node (0) branch6907 .nil) (Tr.node (0) branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `146713615023474178403755868`. -/
def branch6909 : Tr ℤ :=
  (Tr.node (146713615023474178403755868) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `933969683969683969683969686`. -/
def branch6910 : Tr ℤ :=
  (Tr.node (933969683969683969683969686) (Tr.node (-522019741837509491268033410) (Tr.node
    (-394321766561514195583596215) (Tr.node (231481481481481481481481481) .nil .nil) (Tr.node (0)
    branch6307 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5322 .nil))) (Tr.node (0) (Tr.node
    (538793103448275862068965517) (Tr.node (254065040650406504065040650) .nil .nil) (Tr.node (0)
    branch5703 .nil)) (Tr.node (0) (Tr.node (390625000000000000000000000) branch6909 .nil)
    (Tr.node (0) branch4732 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-99522292993630573248407643`. -/
def branch6911 : Tr ℤ :=
  (Tr.node (-99522292993630573248407643) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1054067460317460317460317461`. -/
def branch6912 : Tr ℤ :=
  (Tr.node (-1054067460317460317460317461) (Tr.node (-486553432413305024769992924) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) (Tr.node
    (0) branch5338 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5325 .nil))) (Tr.node (0) (Tr.node
    (-515818431911966987620357634) .nil (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node
    (-403551251008878127522195318) branch6911 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6913 : Tr ℤ :=
  (Tr.node (0) (Tr.node (754830917874396135265700483) (Tr.node (-438596491228070175438596491)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0)
    branch4560 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil
    .nil) (Tr.node (0) branch5508 .nil)) (Tr.node (0) (Tr.node (-337533753375337533753375338)
    branch6703 .nil) (Tr.node (0) branch4524 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `126071608673726676752395360`. -/
def branch6914 : Tr ℤ :=
  (Tr.node (126071608673726676752395360) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-657081014223871366728509587`. -/
def branch6915 : Tr ℤ :=
  (Tr.node (-657081014223871366728509587) (Tr.node (520833333333333333333333334) (Tr.node
    (-375375375375375375375375375) (Tr.node (205761316872427983539094650) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5329
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) .nil .nil) (Tr.node
    (0) branch5910 .nil)) (Tr.node (0) (Tr.node (368188512518409425625920471) branch6914 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `147405660377358490566037735`. -/
def branch6916 : Tr ℤ :=
  (Tr.node (147405660377358490566037735) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-867432400095716678631251497`. -/
def branch6917 : Tr ℤ :=
  (Tr.node (-867432400095716678631251497) (Tr.node (0) (Tr.node (-387797311271975180972078594)
    (Tr.node (188253012048192771084337349) .nil .nil) (Tr.node (0) branch6314 .nil)) (Tr.node (0)
    (Tr.node (-338066260987153482082488167) .nil .nil) (Tr.node (0) branch4764 .nil))) (Tr.node
    (0) (Tr.node (0) (Tr.node (-288184438040345821325648414) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-254065040650406504065040650) branch6916 .nil) (Tr.node (0) branch4741 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6918 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-700815494393476044852191642) (Tr.node (-405844155844155844155844155)
    .nil (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (355618776671408250355618776) .nil
    .nil) (Tr.node (0) branch5130 .nil))) (Tr.node (0) (Tr.node (534188034188034188034188034)
    .nil (Tr.node (0) branch5521 .nil)) (Tr.node (0) (Tr.node (312500000000000000000000000)
    branch6504 .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6919 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1086218092700574565059825134) (Tr.node
    (1269841269841269841269841272) branch6908 branch6702) (Tr.node (0) branch6910 branch6113))
    (Tr.node (0) (Tr.node (-1034674809629437578620881709) branch6912 branch6913) (Tr.node (0)
    branch6706 branch6500))) (Tr.node (0) (Tr.node (2233466067487048545006532959) (Tr.node
    (1149533887629125724363819605) branch6915 branch6708) (Tr.node (0) branch6709 branch6710))
    (Tr.node (0) (Tr.node (1509096980930862509809878237) branch6917 branch6918) (Tr.node (0)
    branch6711 branch6507))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-93843843843843843843843843`. -/
def branch6920 : Tr ℤ :=
  (Tr.node (-93843843843843843843843843) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `823767006802721088435374151`. -/
def branch6921 : Tr ℤ :=
  (Tr.node (823767006802721088435374151) (Tr.node (-575279421433267587113740960) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node
    (0) branch6509 .nil)) (Tr.node (0) (Tr.node (-326583932070542129327237099) .nil .nil)
    (Tr.node (0) branch4914 .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5325 .nil))
    (Tr.node (0) (Tr.node (-392156862745098039215686274) branch6920 .nil) (Tr.node (0) branch4936
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-151929504709814646004254026`. -/
def branch6922 : Tr ℤ :=
  (Tr.node (-151929504709814646004254026) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719246031746031746031746033`. -/
def branch6923 : Tr ℤ :=
  (Tr.node (719246031746031746031746033) (Tr.node (442406692406692406692406694) (Tr.node
    (-379939209726443768996960487) (Tr.node (-248632521133764296369965191) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5336 .nil))) (Tr.node (0) (Tr.node
    (512295081967213114754098360) .nil (Tr.node (0) branch5919 .nil)) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) branch6922 .nil) (Tr.node (0) branch4938 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1076961233211233211233211236`. -/
def branch6924 : Tr ℤ :=
  (Tr.node (1076961233211233211233211236) (Tr.node (-557583130575831305758313058) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) (Tr.node (0) branch6322 .nil)) (Tr.node (0)
    (Tr.node (328947368421052631578947368) .nil .nil) (Tr.node (0) branch5338 .nil))) (Tr.node
    (0) (Tr.node (414299242424242424242424242) .nil (Tr.node (0) branch4951 .nil)) (Tr.node (0)
    (Tr.node (-424088210347752332485156912) .nil .nil) (Tr.node (0) branch4749 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `142450142450142450142450142`. -/
def branch6925 : Tr ℤ :=
  (Tr.node (142450142450142450142450142) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `787815126050420168067226893`. -/
def branch6926 : Tr ℤ :=
  (Tr.node (787815126050420168067226893) (Tr.node (0) (Tr.node (310945273631840796019900497)
    (Tr.node (-161082474226804123711340206) .nil .nil) (Tr.node (0) branch6516 .nil)) (Tr.node
    (0) (Tr.node (305250305250305250305250305) .nil .nil) (Tr.node (0) branch5340 .nil)))
    (Tr.node (0) (Tr.node (-502008032128514056224899598) (Tr.node (-282326369282891022021456804)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6925 .nil)
    (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6927 : Tr ℤ :=
  (Tr.node (0) (Tr.node (781250000000000000000000001) (Tr.node (-462392108508014796547472256)
    (Tr.node (204248366013071895424836601) .nil .nil) (Tr.node (0) branch6128 .nil)) .nil)
    (Tr.node (0) (Tr.node (-525525525525525525525525525) (Tr.node (-248015873015873015873015873)
    .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node (0) (Tr.node (0) branch6519 .nil) (Tr.node
    (0) branch4542 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6928 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (385802469135802469135802469)
    (Tr.node (-250626566416040100250626566) .nil .nil) (Tr.node (0) branch6327 .nil)) (Tr.node
    (0) (Tr.node (280583613916947250280583613) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-524475524475524475524475525) (Tr.node (-201612903225806451612903225) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (372023809523809523809523809) branch5921 .nil) (Tr.node (0) branch4942
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-824697384949183510334589473`. -/
def branch6929 : Tr ℤ :=
  (Tr.node (-824697384949183510334589473) (Tr.node (670770202020202020202020202) (Tr.node (0)
    .nil (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node (-352360817477096546863988724) .nil
    .nil) (Tr.node (0) branch5146 .nil))) (Tr.node (0) (Tr.node (-448028673835125448028673836)
    (Tr.node (280583613916947250280583613) .nil .nil) (Tr.node (0) branch5721 .nil)) (Tr.node (0)
    (Tr.node (0) branch6722 .nil) (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6930 : Tr ℤ :=
  (Tr.node (0) (Tr.node (637755102040816326530612247) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) .nil .nil) (Tr.node (0) branch5926 .nil)) (Tr.node (0)
    (Tr.node (370370370370370370370370370) branch5695 .nil) (Tr.node (0) branch4945 .nil)))
    (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node (242248062015503875968992248)
    .nil .nil) (Tr.node (0) branch4749 .nil)) (Tr.node (0) (Tr.node
    (-362318840579710144927536232) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4037887137720729516059681395`. -/
def branch6931 : Tr ℤ :=
  (Tr.node (4037887137720729516059681395) (Tr.node (-1856478544850377737465792839) (Tr.node (0)
    (Tr.node (0) branch6921 branch6714) (Tr.node (0) branch6715 branch6716)) (Tr.node (0)
    (Tr.node (-989194598217154608132051745) branch6923 branch6124) (Tr.node (0) branch6924
    branch6717))) (Tr.node (0) (Tr.node (2131050770550901861679332455) (Tr.node
    (1186687059082892416225749564) branch6926 branch6719) (Tr.node (0) branch6721 branch6927))
    (Tr.node (0) (Tr.node (-1009025087972456393509025090) branch6928 branch6521) (Tr.node (0)
    branch6929 branch6930))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `131856540084388185654008438`. -/
def branch6932 : Tr ℤ :=
  (Tr.node (131856540084388185654008438) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `799724651765468091998704245`. -/
def branch6933 : Tr ℤ :=
  (Tr.node (799724651765468091998704245) (Tr.node (-584502338009352037408149633) (Tr.node
    (355113636363636363636363636) (Tr.node (227479526842584167424931756) .nil .nil) (Tr.node (0)
    branch6524 .nil)) (Tr.node (0) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch5344 .nil))) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (-281056773468240584598088813) .nil .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0)
    (Tr.node (370370370370370370370370370) branch6932 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-105218855218855218855218855`. -/
def branch6934 : Tr ℤ :=
  (Tr.node (-105218855218855218855218855) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1178075396825396825396825399`. -/
def branch6935 : Tr ℤ :=
  (Tr.node (-1178075396825396825396825399) (Tr.node (477430555555555555555555556) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0)
    branch6332 .nil)) (Tr.node (0) (Tr.node (-342700479780671692940370116) .nil .nil) (Tr.node
    (0) branch5346 .nil))) (Tr.node (0) (Tr.node (-542691751085383502170767004) .nil (Tr.node (0)
    branch5727 .nil)) (Tr.node (0) (Tr.node (-313283208020050125313283208) branch6934 .nil)
    (Tr.node (0) branch4757 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-116713352007469654528478057`. -/
def branch6936 : Tr ℤ :=
  (Tr.node (-116713352007469654528478057) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-818099751749040848566914920`. -/
def branch6937 : Tr ℤ :=
  (Tr.node (-818099751749040848566914920) (Tr.node (567574786324786324786324787) (Tr.node
    (360576923076923076923076923) .nil (Tr.node (0) branch6334 .nil)) (Tr.node (0) (Tr.node
    (306372549019607843137254901) .nil .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (250000000000000000000000000) .nil .nil) (Tr.node (0) branch5930 .nil))
    (Tr.node (0) (Tr.node (303398058252427184466019417) branch6936 .nil) (Tr.node (0) branch4949
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6938 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-676007866273352999016715832) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch5153 .nil))) (Tr.node (0) (Tr.node (462962962962962962962962963) (Tr.node
    (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (-338753387533875338753387534) .nil .nil) (Tr.node (0) branch4553 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-921539250620883273944498436`. -/
def branch6939 : Tr ℤ :=
  (Tr.node (-921539250620883273944498436) (Tr.node (-651041666666666666666666667) (Tr.node
    (390625000000000000000000000) (Tr.node (-257864878803506962351727694) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (473484848484848484848484849) (Tr.node (247279920870425321463897131)
    .nil .nil) (Tr.node (0) branch5730 .nil)) (Tr.node (0) (Tr.node
    (-426985482493595217762596071) branch6730 .nil) (Tr.node (0) branch4759 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6940 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) .nil .nil)
    (Tr.node (0) branch5933 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0)
    branch4951 .nil))) (Tr.node (0) (Tr.node (-549278091650973006905210296) (Tr.node
    (-321543408360128617363344051) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) branch6530 .nil) (Tr.node (0) branch4555 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-742775742775742775742775744`. -/
def branch6941 : Tr ℤ :=
  (Tr.node (-742775742775742775742775744) (Tr.node (471536351165980795610425242) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288850375505488157134604274) .nil .nil) (Tr.node (0) branch5938
    .nil)) (Tr.node (0) (Tr.node (-410172272354388843314191960) branch6174 .nil) (Tr.node (0)
    branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-150105073551486040228159711`. -/
def branch6942 : Tr ℤ :=
  (Tr.node (-150105073551486040228159711) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6943 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795717592592592592592592595) (Tr.node (459558823529411764705882353)
    (Tr.node (268528464017185821697099892) .nil .nil) (Tr.node (0) branch5940 .nil)) (Tr.node (0)
    (Tr.node (0) branch6942 .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node (0)
    (Tr.node (305250305250305250305250305) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-365141187925998052580331061) branch4914 .nil) (Tr.node (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6944 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1780464338639819988691102391) (Tr.node (-1288125020606128499200838494)
    (Tr.node (-851880607315389924085576263) branch6933 branch6727) (Tr.node (0) branch6935
    branch6728)) (Tr.node (0) (Tr.node (-1963368345632600018564930849) branch6937 branch6938)
    (Tr.node (0) branch6939 branch6940))) (Tr.node (0) (Tr.node (2439260190691886035558309226)
    (Tr.node (-936948853615520282186948858) branch6338 branch6733) (Tr.node (0) branch6735
    branch6736)) (Tr.node (0) (Tr.node (1583981853307511202248044356) branch6941 branch6536)
    (Tr.node (0) branch6739 branch6943))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `146627565982404692082111436`. -/
def branch6945 : Tr ℤ :=
  (Tr.node (146627565982404692082111436) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `768362900715841892312480550`. -/
def branch6946 : Tr ℤ :=
  (Tr.node (768362900715841892312480550) (Tr.node (0) (Tr.node (339059674502712477396021700)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (271444082519001085776330076) .nil .nil) (Tr.node (0) branch5550 .nil))) (Tr.node (0)
    (Tr.node (446428571428571428571428572) .nil .nil) (Tr.node (0) (Tr.node
    (-274122807017543859649122807) branch6945 .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-153327200245323520392517632`. -/
def branch6947 : Tr ℤ :=
  (Tr.node (-153327200245323520392517632) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `859788359788359788359788361`. -/
def branch6948 : Tr ℤ :=
  (Tr.node (859788359788359788359788361) (Tr.node (569661458333333333333333334) (Tr.node
    (-391849529780564263322884013) (Tr.node (237416904083570750237416904) .nil .nil) (Tr.node (0)
    branch6341 .nil)) (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node
    (0) branch5359 .nil))) (Tr.node (0) (Tr.node (534188034188034188034188034) (Tr.node
    (-289855072463768115942028985) .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0)
    (Tr.node (0) branch6947 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-94696969696969696969696969`. -/
def branch6949 : Tr ℤ :=
  (Tr.node (-94696969696969696969696969) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6950 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-480433263452131376659678547) (Tr.node (378787878787878787878787878)
    .nil (Tr.node (0) branch6343 .nil)) (Tr.node (0) (Tr.node (-333111259160559626915389740) .nil
    .nil) .nil)) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (213310580204778156996587030) .nil .nil) (Tr.node (0) branch4566 .nil)) (Tr.node (0) (Tr.node
    (378787878787878787878787878) branch6949 .nil) (Tr.node (0) branch4963 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6951 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (-435540069686411149825783972)
    (Tr.node (-265251989389920424403183023) .nil .nil) (Tr.node (0) branch6151 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5162 .nil))) (Tr.node (0) (Tr.node (-465029761904761904761904762)
    (Tr.node (-306936771025168815224063842) .nil .nil) (Tr.node (0) branch5741 .nil)) (Tr.node
    (0) (Tr.node (-260416666666666666666666667) branch6744 .nil) (Tr.node (0) branch4566 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-862842483065413001718734204`. -/
def branch6952 : Tr ℤ :=
  (Tr.node (-862842483065413001718734204) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch6159
    .nil)) (Tr.node (0) .nil (Tr.node (0) branch5362 .nil))) (Tr.node (0) (Tr.node
    (379774305555555555555555556) (Tr.node (245821042281219272369714847) .nil .nil) (Tr.node (0)
    branch5743 .nil)) (Tr.node (0) (Tr.node (317258883248730964467005076) branch6425 .nil)
    (Tr.node (0) branch4773 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `140056022408963585434173669`. -/
def branch6953 : Tr ℤ :=
  (Tr.node (140056022408963585434173669) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `732774170274170274170274171`. -/
def branch6954 : Tr ℤ :=
  (Tr.node (732774170274170274170274171) (Tr.node (631313131313131313131313131) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) .nil .nil) (Tr.node (0) branch6542 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5364 .nil))) (Tr.node (0) (Tr.node (500000000000000000000000000)
    (Tr.node (234741784037558685446009389) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0)
    (Tr.node (-396510705789056304520222045) branch6953 .nil) (Tr.node (0) branch4968 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1067157186948853615520282190`. -/
def branch6955 : Tr ℤ :=
  (Tr.node (-1067157186948853615520282190) (Tr.node (-534188034188034188034188035) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch4885 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-204248366013071895424836601) .nil .nil) (Tr.node (0)
    branch5746 .nil)) (Tr.node (0) (Tr.node (-417710944026733500417710944) .nil .nil) (Tr.node
    (0) branch4776 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6956 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-622923588039867109634551497) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) .nil .nil) (Tr.node (0) branch6156 .nil)) (Tr.node (0)
    (Tr.node (282805429864253393665158371) .nil .nil) (Tr.node (0) branch4597 .nil))) (Tr.node
    (0) (Tr.node (-482253086419753086419753086) (Tr.node (303030303030303030303030303) .nil .nil)
    (Tr.node (0) branch5557 .nil)) (Tr.node (0) (Tr.node (-350795135640785781103835360)
    branch5648 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-152578577967653341470857491`. -/
def branch6957 : Tr ℤ :=
  (Tr.node (-152578577967653341470857491) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-842044134727061556329849015`. -/
def branch6958 : Tr ℤ :=
  (Tr.node (-842044134727061556329849015) (Tr.node (574945887445887445887445888) (Tr.node
    (320512820512820512820512821) .nil (Tr.node (0) branch6049 .nil)) (Tr.node (0) (Tr.node
    (-336700336700336700336700336) .nil .nil) (Tr.node (0) branch5367 .nil))) (Tr.node (0)
    (Tr.node (-523012552301255230125523013) .nil (Tr.node (0) branch5705 .nil)) (Tr.node (0)
    (Tr.node (0) branch6957 .nil) (Tr.node (0) branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6959 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (443262411347517730496453900)
    (Tr.node (257997936016511867905056759) .nil .nil) (Tr.node (0) branch6159 .nil)) (Tr.node (0)
    (Tr.node (-368459837877671333824613117) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (450102880658436213991769548) .nil (Tr.node (0) branch5559 .nil)) (Tr.node (0) (Tr.node
    (325520833333333333333333333) branch6547 .nil) (Tr.node (0) branch4573 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6960 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (418526785714285714285714286) .nil
    (Tr.node (0) branch5952 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    branch6934 .nil) (Tr.node (0) branch4973 .nil))) (Tr.node (0) (Tr.node
    (-555555555555555555555555556) (Tr.node (304878048780487804878048780) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (361271676300578034682080924) branch6549 .nil) (Tr.node (0) branch4576
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6961 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2432150229901546047698906136) (Tr.node (0) (Tr.node
    (1209372637944066515495086926) branch6946 branch6742) (Tr.node (0) branch6948 branch6540))
    (Tr.node (0) (Tr.node (1361911723753829016986911725) branch6950 branch6951) (Tr.node (0)
    branch6952 branch6747))) (Tr.node (0) (Tr.node (-1107745933479424385690683952) (Tr.node
    (1131572420634920634920634923) branch6954 branch6749) (Tr.node (0) branch6955 branch6956))
    (Tr.node (0) (Tr.node (0) branch6958 branch6959) (Tr.node (0) branch6752 branch6960))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `128008192524321556579621095`. -/
def branch6962 : Tr ℤ :=
  (Tr.node (128008192524321556579621095) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6963 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (344669117647058823529411764) (Tr.node
    (-157828282828282828282828282) .nil .nil) (Tr.node (0) branch6352 .nil)) (Tr.node (0)
    (Tr.node (325520833333333333333333333) .nil .nil) (Tr.node (0) branch5372 .nil))) (Tr.node
    (0) (Tr.node (449640287769784172661870504) (Tr.node (-291205591147350029120559114) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-281531531531531531531531531) branch6962 .nil) (Tr.node (0)
    branch4782 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-152207001522070015220700152`. -/
def branch6964 : Tr ℤ :=
  (Tr.node (-152207001522070015220700152) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6965 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-488628287135749822316986498) (Tr.node (365497076023391812865497076)
    (Tr.node (235849056603773584905660377) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) .nil .nil) (Tr.node (0) branch4724 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (264550264550264550264550264) .nil .nil) (Tr.node (0) branch5958 .nil))
    (Tr.node (0) (Tr.node (-404203718674211802748585286) branch6964 .nil) (Tr.node (0) branch4977
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6966 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-565843621399176954732510289) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-349895031490552834149755073) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-441250630358043368633383763) (Tr.node (222419928825622775800711743) .nil .nil) (Tr.node (0)
    branch5754 .nil)) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch5921 .nil)
    (Tr.node (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `144592249855407750144592249`. -/
def branch6967 : Tr ℤ :=
  (Tr.node (144592249855407750144592249) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6968 : Tr ℤ :=
  (Tr.node (0) (Tr.node (781250000000000000000000001) (Tr.node (446428571428571428571428572) .nil
    (Tr.node (0) branch5961 .nil)) (Tr.node (0) (Tr.node (0) branch6967 .nil) (Tr.node (0)
    branch4979 .nil))) (Tr.node (0) (Tr.node (-578703703703703703703703703) (Tr.node
    (293427230046948356807511737) .nil .nil) (Tr.node (0) branch5565 .nil)) (Tr.node (0) (Tr.node
    (-358851674641148325358851675) branch6557 .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-662819713038053649407361200`. -/
def branch6969 : Tr ℤ :=
  (Tr.node (-662819713038053649407361200) (Tr.node (-578703703703703703703703704) (Tr.node
    (-376128385155466399197592779) .nil (Tr.node (0) branch6356 .nil)) (Tr.node (0) (Tr.node
    (289351851851851851851851851) .nil .nil) (Tr.node (0) branch5375 .nil))) (Tr.node (0)
    (Tr.node (-506072874493927125506072874) (Tr.node (-283286118980169971671388101) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-248015873015873015873015873) branch5436 .nil) (Tr.node (0)
    branch4981 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `114678899082568807339449541`. -/
def branch6970 : Tr ℤ :=
  (Tr.node (114678899082568807339449541) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `943211880711880711880711882`. -/
def branch6971 : Tr ℤ :=
  (Tr.node (943211880711880711880711882) (Tr.node (572344322344322344322344323) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-338524035206499661475964793) .nil .nil) (Tr.node (0) branch5380
    .nil))) (Tr.node (0) (Tr.node (487012987012987012987012987) .nil (Tr.node (0) branch5964
    .nil)) (Tr.node (0) (Tr.node (-409500409500409500409500409) branch6970 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6972 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (390625000000000000000000000) .nil
    .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0) branch5178
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-311526479750778816199376947) .nil .nil) (Tr.node
    (0) branch5568 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6213 .nil)
    (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6973 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-718390804597701149425287359) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) .nil .nil) (Tr.node (0) branch5967 .nil)) (Tr.node
    (0) (Tr.node (339673913043478260869565217) branch5869 .nil) .nil)) (Tr.node (0) (Tr.node
    (-564152159896840747904577692) (Tr.node (-223214285714285714285714285) .nil .nil) (Tr.node
    (0) branch5285 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0) branch4593
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6974 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2091263562261238714555773521) (Tr.node (-2543918765080603648798329054)
    (Tr.node (-979768688102021435354768689) branch6754 branch6755) (Tr.node (0) branch6963
    branch6756)) (Tr.node (0) (Tr.node (0) branch6965 branch6757) (Tr.node (0) branch6966
    branch6968))) (Tr.node (0) (Tr.node (-1549089259440802434910094953) (Tr.node
    (1256492180205415499533146597) branch6969 branch6168) (Tr.node (0) branch6760 branch6561))
    (Tr.node (0) (Tr.node (-945800216395182070239278481) branch6971 branch6972) (Tr.node (0)
    branch6762 branch6973))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `144927536231884057971014492`. -/
def branch6975 : Tr ℤ :=
  (Tr.node (144927536231884057971014492) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `744047619047619047619047622`. -/
def branch6976 : Tr ℤ :=
  (Tr.node (744047619047619047619047622) (Tr.node (-577557755775577557755775578) (Tr.node
    (347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5572
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node
    (0) branch5970 .nil)) (Tr.node (0) (Tr.node (326797385620915032679738562) branch6975 .nil)
    (Tr.node (0) branch4987 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6977 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-519652305366591080876795164) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5741 .nil)) (Tr.node (0)
    (Tr.node (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (468750000000000000000000000) (Tr.node (-205592105263157894736842105) .nil .nil) (Tr.node (0)
    branch4796 .nil)) (Tr.node (0) (Tr.node (-413564929693961952026468155) branch6563 .nil)
    (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-152021891152325934934630586`. -/
def branch6978 : Tr ℤ :=
  (Tr.node (-152021891152325934934630586) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-795479482115426815887645382`. -/
def branch6979 : Tr ℤ :=
  (Tr.node (-795479482115426815887645382) (Tr.node (0) (Tr.node (347222222222222222222222222)
    (Tr.node (-171703296703296703296703296) .nil .nil) (Tr.node (0) branch6364 .nil)) (Tr.node
    (0) (Tr.node (321750321750321750321750321) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301932367149758454106280193) branch6978 .nil) (Tr.node (0) branch4675
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1064334784092848608977641238`. -/
def branch6980 : Tr ℤ :=
  (Tr.node (1064334784092848608977641238) (Tr.node (520833333333333333333333334) (Tr.node
    (355113636363636363636363636) (Tr.node (-257069408740359897172236503) .nil .nil) (Tr.node (0)
    branch6367 .nil)) (Tr.node (0) (Tr.node (-217013888888888888888888888) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (469219219219219219219219220) (Tr.node (270562770562770562770562770)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (392464678178963893249607535) branch6769 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `113430127041742286751361161`. -/
def branch6981 : Tr ℤ :=
  (Tr.node (113430127041742286751361161) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-937810019841269841269841271`. -/
def branch6982 : Tr ℤ :=
  (Tr.node (-937810019841269841269841271) (Tr.node (-596455351056578050443081119) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) (Tr.node
    (0) branch6369 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5338 .nil))) (Tr.node (0) (Tr.node
    (-503355704697986577181208054) .nil (Tr.node (0) branch5976 .nil)) (Tr.node (0) (Tr.node
    (347222222222222222222222222) branch6981 .nil) (Tr.node (0) branch4992 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6983 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-631313131313131313131313134) (Tr.node (0) (Tr.node
    (227066303360581289736603088) .nil .nil) (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (237642585551330798479087452) .nil .nil) (Tr.node (0)
    branch4732 .nil)) (Tr.node (0) (Tr.node (-352112676056338028169014085) .nil .nil) (Tr.node
    (0) branch4604 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-858801231935560293769248995`. -/
def branch6984 : Tr ℤ :=
  (Tr.node (-858801231935560293769248995) (Tr.node (454695767195767195767195768) (Tr.node
    (357142857142857142857142857) (Tr.node (208855472013366750208855472) .nil .nil) (Tr.node (0)
    branch6373 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5389 .nil))) (Tr.node (0) (Tr.node (0)
    (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0) branch5979 .nil)) (Tr.node (0)
    (Tr.node (390625000000000000000000000) branch5891 .nil) (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-149835181300569373688942163`. -/
def branch6985 : Tr ℤ :=
  (Tr.node (-149835181300569373688942163) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6986 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-482625482625482625482625483) (Tr.node
    (256937307297019527235354573) .nil .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node
    (290697674418604651162790697) branch6985 .nil) .nil)) (Tr.node (0) (Tr.node
    (598659003831417624521072797) (Tr.node (-323624595469255663430420711) .nil .nil) (Tr.node (0)
    branch5275 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6573 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2748048782907843035262092903`. -/
def branch6987 : Tr ℤ :=
  (Tr.node (-2748048782907843035262092903) (Tr.node (0) (Tr.node (-1189587916273050160400114234)
    (Tr.node (-947379640561458743276925099) branch6976 branch6766) (Tr.node (0) branch6977
    branch6767)) (Tr.node (0) (Tr.node (1401180903648008911166805907) branch6979 branch6366)
    (Tr.node (0) branch6980 branch6570))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1241732804232804232804232807) branch6982 branch6772) (Tr.node (0) branch6774 branch6983))
    (Tr.node (0) (Tr.node (1604743128865935883479743133) branch6984 branch6571) (Tr.node (0)
    branch6777 branch6986))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6988 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (434027777777777777777777778)
    .nil (Tr.node (0) branch5375 .nil)) (Tr.node (0) (Tr.node (-376222723852520692249811888) .nil
    .nil) (Tr.node (0) branch5195 .nil))) (Tr.node (0) (Tr.node (486111111111111111111111112)
    (Tr.node (-315457413249211356466876971) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node
    (0) (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `988520408163265306122448982`. -/
def branch6989 : Tr ℤ :=
  (Tr.node (988520408163265306122448982) (Tr.node (-492831541218637992831541219) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) .nil .nil) (Tr.node (0) branch5130 .nil)) (Tr.node
    (0) (Tr.node (310559006211180124223602484) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (214776632302405498281786941) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-308641975308641975308641975) .nil .nil) (Tr.node (0) branch5000
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6990 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) .nil .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil
    .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node (408496732026143790849673204)
    (Tr.node (-297441998810232004759071980) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) branch6784 .nil) (Tr.node (0) branch4806 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-149476831091180866965620328`. -/
def branch6991 : Tr ℤ :=
  (Tr.node (-149476831091180866965620328) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6992 : Tr ℤ :=
  (Tr.node (0) (Tr.node (820707070707070707070707072) (Tr.node (477099236641221374045801526)
    (Tr.node (-276395798783858485351022664) .nil .nil) (Tr.node (0) branch4966 .nil)) (Tr.node
    (0) (Tr.node (-385505011565150346954510408) branch6991 .nil) (Tr.node (0) branch4764 .nil)))
    (Tr.node (0) (Tr.node (479714912280701754385964913) .nil (Tr.node (0) branch5595 .nil))
    (Tr.node (0) (Tr.node (-360230547550432276657060518) branch5760 .nil) (Tr.node (0) branch4611
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `143678160919540229885057471`. -/
def branch6993 : Tr ℤ :=
  (Tr.node (143678160919540229885057471) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-674603174603174603174603177`. -/
def branch6994 : Tr ℤ :=
  (Tr.node (-674603174603174603174603177) (Tr.node (0) (Tr.node (314070351758793969849246231)
    (Tr.node (239234449760765550239234449) .nil .nil) (Tr.node (0) branch6383 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5395 .nil))) (Tr.node
    (0) (Tr.node (508130081300813008130081300) (Tr.node (248015873015873015873015873) .nil .nil)
    (Tr.node (0) branch5988 .nil)) (Tr.node (0) (Tr.node (365497076023391812865497076) branch6993
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-153139356814701378254211332`. -/
def branch6995 : Tr ℤ :=
  (Tr.node (-153139356814701378254211332) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1081624779541446208112874781`. -/
def branch6996 : Tr ℤ :=
  (Tr.node (-1081624779541446208112874781) (Tr.node (-527033730158730158730158731) (Tr.node
    (365497076023391812865497076) .nil (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) .nil .nil) (Tr.node (0) branch5399 .nil))) (Tr.node (0)
    (Tr.node (-531914893617021276595744681) (Tr.node (-289184499710815500289184499) .nil .nil)
    (Tr.node (0) branch5990 .nil)) (Tr.node (0) (Tr.node (307881773399014778325123152) branch6995
    .nil) (Tr.node (0) branch4810 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6997 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-713914849428868120456905506) (Tr.node (0) (Tr.node
    (260416666666666666666666666) .nil .nil) (Tr.node (0) branch6194 .nil)) (Tr.node (0) (Tr.node
    (-371747211895910780669144981) .nil .nil) (Tr.node (0) branch5202 .nil))) (Tr.node (0)
    (Tr.node (-505488157134604274985557481) (Tr.node (-212585034013605442176870748) .nil .nil)
    (Tr.node (0) branch5395 .nil)) (Tr.node (0) (Tr.node (300480769230769230769230769) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-98270440251572327044025157`. -/
def branch6998 : Tr ℤ :=
  (Tr.node (-98270440251572327044025157) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch6999 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (462962962962962962962962963) (Tr.node
    (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch4813 .nil)) (Tr.node (0)
    (Tr.node (360750360750360750360750360) branch6998 .nil) (Tr.node (0) branch4501 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (365497076023391812865497076) branch6583 .nil) (Tr.node (0) branch4401 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7000 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3146658360116084849160897921) (Tr.node (-1296934045056638746066979163)
    (Tr.node (0) branch6577 branch6780) (Tr.node (0) branch6781 branch6988)) (Tr.node (0)
    (Tr.node (1503460256544138123085491510) branch6989 branch6783) (Tr.node (0) branch6990
    branch6992))) (Tr.node (0) (Tr.node (2298390686012553520167771308) (Tr.node
    (-956267386679757813778432337) branch6994 branch6787) (Tr.node (0) branch6789 branch6790))
    (Tr.node (0) (Tr.node (1657048634844687476266423639) branch6996 branch6997) (Tr.node (0)
    branch6792 branch6999))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3742263654484868439412470228`. -/
def branch7001 : Tr ℤ :=
  (Tr.node (3742263654484868439412470228) (Tr.node (-5675262116629039729879745350) (Tr.node
    (-4301567826615217593856376156) (Tr.node (4763382917908606860399569533) branch6804
    branch6815) (Tr.node (0) branch6829 branch6845)) (Tr.node (0) (Tr.node
    (-3473755466489535339941111944) branch6858 branch6868) (Tr.node (0) branch6881 branch6893)))
    (Tr.node (0) (Tr.node (-4432748383341424996551413472) (Tr.node
    (-3186190807958396462567843287) branch6906 branch6919) (Tr.node (0) branch6931 branch6944))
    (Tr.node (0) (Tr.node (0) branch6961 branch6974) (Tr.node (0) branch6987 branch7000))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7002 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-450721153846153846153846154) (Tr.node
    (201938610662358642972536348) .nil .nil) (Tr.node (0) branch4895 .nil)) (Tr.node (0) (Tr.node
    (-372023809523809523809523809) branch6470 .nil) (Tr.node (0) branch5010 .nil))) (Tr.node (0)
    (Tr.node (-506365740740740740740740742) (Tr.node (272925764192139737991266375) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (0) branch6394 .nil) (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7003 : Tr ℤ :=
  (Tr.node (0) (Tr.node (603070175438596491228070176) (Tr.node (395569620253164556962025317) .nil
    .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424) branch6425 .nil) (Tr.node (0)
    branch5013 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil
    .nil) (Tr.node (0) branch4560 .nil)) (Tr.node (0) (Tr.node (-334821428571428571428571429)
    branch6325 .nil) (Tr.node (0) branch4408 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `984071869488536155202821871`. -/
def branch7004 : Tr ℤ :=
  (Tr.node (984071869488536155202821871) (Tr.node (636990407673860911270983215) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) .nil .nil) (Tr.node (0)
    branch6203 .nil)) (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node
    (0) branch5212 .nil))) (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node
    (-294811320754716981132075471) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch6569 .nil)
    (Tr.node (0) branch4626 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7005 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (239463601532567049808429118) .nil .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) (Tr.node
    (366568914956011730205278592) branch4878 .nil) .nil)) (Tr.node (0) (Tr.node
    (-536151960784313725490196079) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4703 .nil)) (Tr.node (0) (Tr.node (-355113636363636363636363636) branch6396 .nil)
    (Tr.node (0) branch4411 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `108979947689625108979947689`. -/
def branch7006 : Tr ℤ :=
  (Tr.node (108979947689625108979947689) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7007 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-426136363636363636363636364) .nil (Tr.node (0) branch5999
    .nil)) (Tr.node (0) (Tr.node (0) branch7006 .nil) (Tr.node (0) branch5016 .nil))) (Tr.node
    (0) (Tr.node (441919191919191919191919192) (Tr.node (252525252525252525252525252) .nil .nil)
    (Tr.node (0) branch5607 .nil)) (Tr.node (0) (Tr.node (329815303430079155672823218) branch6591
    .nil) (Tr.node (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `143843498273878020713463751`. -/
def branch7008 : Tr ℤ :=
  (Tr.node (143843498273878020713463751) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7009 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-616776315789473684210526317) (Tr.node (400641025641025641025641026)
    (Tr.node (251509054325955734406438631) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (0) branch7008 .nil) (Tr.node (0) branch5018 .nil))) (Tr.node (0) (Tr.node
    (557040998217468805704099822) (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0)
    branch5338 .nil)) (Tr.node (0) (Tr.node (-349813432835820895522388060) branch5856 .nil)
    (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7010 : Tr ℤ :=
  (Tr.node (0) (Tr.node (616039426523297491039426524) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6003 .nil)) (Tr.node (0)
    (Tr.node (-367647058823529411764705882) branch5760 .nil) (Tr.node (0) branch5020 .nil)))
    (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5409 .nil)) (Tr.node (0) (Tr.node
    (-339673913043478260869565217) branch6176 .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2552373878604281797219832209`. -/
def branch7011 : Tr ℤ :=
  (Tr.node (-2552373878604281797219832209) (Tr.node (0) (Tr.node (-983521876819574187995240630)
    (Tr.node (-1455026455026455026455026457) branch6795 branch6587) (Tr.node (0) branch6796
    branch7002)) (Tr.node (0) (Tr.node (-1074735449735449735449735453) branch6202 branch7003)
    (Tr.node (0) branch7004 branch7005))) (Tr.node (0) (Tr.node (1909030528330646510346234045)
    (Tr.node (-874698837868480725623582769) branch6798 branch7007) (Tr.node (0) branch6594
    branch7009)) (Tr.node (0) (Tr.node (1341419538605211119831002878) branch6801 branch7010)
    (Tr.node (0) branch6803 branch6211))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7012 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-609485815602836879432624115) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) .nil .nil) (Tr.node (0) branch6006 .nil)) (Tr.node (0)
    (Tr.node (0) branch6934 .nil) (Tr.node (0) branch5025 .nil))) (Tr.node (0) (Tr.node
    (493680884676145339652448657) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0)
    branch5275 .nil)) (Tr.node (0) (Tr.node (-327797202797202797202797203) branch5464 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7013 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444445) (Tr.node (0) (Tr.node
    (225225225225225225225225225) .nil .nil) (Tr.node (0) branch6009 .nil)) (Tr.node (0) (Tr.node
    (-374251497005988023952095808) branch5422 .nil) .nil)) (Tr.node (0) (Tr.node
    (548245614035087719298245614) (Tr.node (235404896421845574387947269) .nil .nil) (Tr.node (0)
    branch5415 .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) .nil .nil) (Tr.node (0)
    branch4421 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-149164677804295942720763723`. -/
def branch7014 : Tr ℤ :=
  (Tr.node (-149164677804295942720763723) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7015 : Tr ℤ :=
  (Tr.node (0) (Tr.node (608766233766233766233766236) (Tr.node (-473484848484848484848484849)
    (Tr.node (-275330396475770925110132158) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7014 .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-320512820512820512820512820) .nil .nil) (Tr.node (0) branch5420 .nil)) (Tr.node (0)
    (Tr.node (297619047619047619047619047) branch5682 .nil) (Tr.node (0) branch4425 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-145687645687645687645687645`. -/
def branch7016 : Tr ℤ :=
  (Tr.node (-145687645687645687645687645) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7017 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-636574074074074074074074074) (Tr.node (-372023809523809523809523809)
    (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0) branch6014 .nil)) (Tr.node (0)
    (Tr.node (-361271676300578034682080924) branch7016 .nil) .nil)) (Tr.node (0) (Tr.node
    (-473484848484848484848484849) (Tr.node (228519195612431444241316270) .nil .nil) (Tr.node (0)
    branch4968 .nil)) (Tr.node (0) (Tr.node (-248015873015873015873015873) branch6606 .nil)
    (Tr.node (0) branch4638 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-92592592592592592592592592`. -/
def branch7018 : Tr ℤ :=
  (Tr.node (-92592592592592592592592592) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7019 : Tr ℤ :=
  (Tr.node (0) (Tr.node (789141414141414141414141415) (Tr.node (-347222222222222222222222222)
    .nil (Tr.node (0) branch4715 .nil)) (Tr.node (0) (Tr.node (-297619047619047619047619047)
    branch7018 .nil) (Tr.node (0) branch4829 .nil))) (Tr.node (0) (Tr.node
    (-528381642512077294685990339) (Tr.node (301932367149758454106280193) .nil .nil) (Tr.node (0)
    branch5422 .nil)) (Tr.node (0) (Tr.node (352112676056338028169014084) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.SmallG2
