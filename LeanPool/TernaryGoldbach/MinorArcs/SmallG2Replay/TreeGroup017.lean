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
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup012
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup013
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup014
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup015
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup016
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9180 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-462962962962962962962962964) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) branch8319 .nil) .nil) (Tr.node (0) (Tr.node
    (-262421273617914625612316305) branch6583 .nil) .nil)) (Tr.node (0) (Tr.node
    (-441250630358043368633383763) (Tr.node (222419928825622775800711743) branch7753 .nil)
    (Tr.node (0) branch5754 .nil)) (Tr.node (0) (Tr.node (-229779411764705882352941176)
    branch5921 .nil) (Tr.node (0) branch4536 branch8733))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9181 : Tr ℤ :=
  (Tr.node (0) (Tr.node (64300411522633744855967078) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9182 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734747023809523809523809525) (Tr.node (347222222222222222222222223)
    (Tr.node (0) branch6900 .nil) (Tr.node (0) branch5961 .nil)) (Tr.node (0) (Tr.node (0)
    branch6967 .nil) (Tr.node (0) branch4979 branch9181))) (Tr.node (0) (Tr.node
    (-506365740740740740740740741) (Tr.node (293427230046948356807511737) .nil .nil) (Tr.node (0)
    branch5565 .nil)) (Tr.node (0) (Tr.node (-358851674641148325358851675) branch6557 .nil)
    (Tr.node (0) branch4584 branch8540))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9183 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-362318840579710144927536232) (Tr.node
    (-192901234567901234567901234) branch8132 .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (-284738041002277904328018223) branch7161 .nil) (Tr.node (0) branch4573
    branch8874))) (Tr.node (0) (Tr.node (-417425622343655130540376443) (Tr.node
    (-243664717348927875243664717) branch6962 .nil) .nil) (Tr.node (0) (Tr.node
    (-306372549019607843137254901) branch6560 .nil) (Tr.node (0) branch4589 branch8544))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `848514911014911014911014913`. -/
def branch9184 : Tr ℤ :=
  (Tr.node (848514911014911014911014913) (Tr.node (572344322344322344322344323) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-253893026404874746106973595) branch5760 .nil) (Tr.node (0) branch5380
    .nil))) (Tr.node (0) (Tr.node (378787878787878787878787879) (Tr.node (0) branch7949 .nil)
    (Tr.node (0) branch5964 .nil)) (Tr.node (0) (Tr.node (-307125307125307125307125307)
    branch6970 .nil) (Tr.node (0) .nil branch8957))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9185 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-74052132701421800947867298) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9186 : Tr ℤ :=
  (Tr.node (0) (Tr.node (537367724867724867724867725) (Tr.node (303819444444444444444444445)
    (Tr.node (0) branch8134 .nil) .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    branch7163 .nil) (Tr.node (0) branch5178 branch9185))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-311526479750778816199376947) branch7760 .nil) (Tr.node (0) branch5568 .nil)) (Tr.node (0)
    (Tr.node (-260416666666666666666666667) branch6213 .nil) (Tr.node (0) branch4528
    branch8737))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `958382324123064863805604550`. -/
def branch9187 : Tr ℤ :=
  (Tr.node (958382324123064863805604550) (Tr.node (-616776315789473684210526317) (Tr.node
    (-416204217536071032186459489) (Tr.node (194704049844236760124610591) branch7676 .nil)
    (Tr.node (0) branch6170 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0)
    (Tr.node (-452196382428940568475452197) (Tr.node (289351851851851851851851851) branch7762
    .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch6159 .nil) (Tr.node (0)
    .nil branch8739))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9188 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-114757860913472572871241680) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9189 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-554947394027853797968740501) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) branch7283 .nil) (Tr.node (0) branch5967 .nil))
    (Tr.node (0) (Tr.node (254755434782608695652173913) branch5869 .nil) (Tr.node (0) .nil
    branch9188))) (Tr.node (0) (Tr.node (-443262411347517730496453901) (Tr.node
    (-223214285714285714285714285) branch7551 .nil) (Tr.node (0) branch5285 .nil)) (Tr.node (0)
    (Tr.node (0) branch6563 .nil) (Tr.node (0) branch4593 branch8547))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9190 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1759411999783973645259767161) (Tr.node (-2197496647059220921533248851)
    (Tr.node (-769373576391120250769373579) branch8948 branch9174) (Tr.node (0) branch9175
    branch9177)) (Tr.node (0) (Tr.node (0) branch8952 branch9179) (Tr.node (0) branch9180
    branch9182))) (Tr.node (0) (Tr.node (-1206654803574789735637776045) (Tr.node
    (1065244927715902948101090522) branch8954 branch8736) (Tr.node (0) branch8956 branch9183))
    (Tr.node (0) (Tr.node (-865826015920747841714353369) branch9184 branch9186) (Tr.node (0)
    branch9187 branch9189))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9191 : Tr ℤ :=
  (Tr.node (0) (Tr.node (620039682539682539682539684) (Tr.node (-328083989501312335958005250)
    .nil (Tr.node (0) branch6174 .nil)) (Tr.node (0) (Tr.node (-267665952890792291220556745) .nil
    .nil) (Tr.node (0) branch5182 .nil))) (Tr.node (0) (Tr.node (-361689814814814814814814816)
    (Tr.node (-301750150875075437537718768) branch4759 .nil) (Tr.node (0) branch5764 .nil))
    (Tr.node (0) (Tr.node (-284090909090909090909090909) branch6765 .nil) (Tr.node (0) branch4789
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9192 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-519652305366591080876795164) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) branch8326 .nil) (Tr.node (0) branch5741 .nil))
    (Tr.node (0) (Tr.node (245098039215686274509803922) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (364583333333333333333333334) (Tr.node (-205592105263157894736842105) branch7956 .nil)
    (Tr.node (0) branch4796 .nil)) (Tr.node (0) (Tr.node (-310173697270471464019851117)
    branch6563 .nil) (Tr.node (0) branch4642 branch8963))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9193 : Tr ℤ :=
  (Tr.node (0) (Tr.node (85034013605442176870748299) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9194 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (330687830687830687830687832) (Tr.node
    (-270416441319632233639805300) branch8138 .nil) (Tr.node (0) branch6176 .nil)) (Tr.node (0)
    (Tr.node (0) branch7167 .nil) (Tr.node (0) branch5184 branch9193))) (Tr.node (0) (Tr.node
    (466008771929824561403508772) .nil (Tr.node (0) branch5575 .nil)) (Tr.node (0) (Tr.node
    (-346901017576318223866790010) branch6567 .nil) (Tr.node (0) branch4597 branch8744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9195 : Tr ℤ :=
  (Tr.node (0) (Tr.node (496031746031746031746031748) (Tr.node (364219114219114219114219115)
    (Tr.node (-265816055289739500265816055) .nil .nil) (Tr.node (0) branch6178 .nil)) (Tr.node
    (0) (Tr.node (-217013888888888888888888889) branch7169 .nil) (Tr.node (0) branch5120
    branch8629))) (Tr.node (0) (Tr.node (-381308929561841375485302276) (Tr.node (0) branch7768
    .nil) (Tr.node (0) branch5577 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4599 branch8746))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `862721880867042157364738013`. -/
def branch9196 : Tr ℤ :=
  (Tr.node (862721880867042157364738013) (Tr.node (520833333333333333333333334) (Tr.node
    (355113636363636363636363636) (Tr.node (-257069408740359897172236503) branch8329 .nil)
    (Tr.node (0) branch6367 .nil)) (Tr.node (0) (Tr.node (-217013888888888888888888888)
    branch7356 .nil) .nil)) (Tr.node (0) (Tr.node (469219219219219219219219220) (Tr.node
    (270562770562770562770562770) branch6788 .nil) .nil) (Tr.node (0) (Tr.node
    (294348508634222919937205652) branch6769 .nil) (Tr.node (0) .nil branch8748))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9197 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-114233493260223897646790038) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9198 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737158289241622574955908291) (Tr.node (393081761006289308176100629)
    (Tr.node (-179597701149425287356321839) branch6367 .nil) (Tr.node (0) branch4878 .nil))
    (Tr.node (0) (Tr.node (-287356321839080459770114943) .nil .nil) (Tr.node (0) branch4990
    branch9197))) (Tr.node (0) (Tr.node (402046783625730994152046785) (Tr.node
    (-320307495195387572069186418) branch6499 .nil) (Tr.node (0) branch5580 .nil)) (Tr.node (0)
    (Tr.node (0) branch6569 .nil) (Tr.node (0) branch4601 branch8556))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-800367890211640211640211643`. -/
def branch9199 : Tr ℤ :=
  (Tr.node (-800367890211640211640211643) (Tr.node (-468643490115882753919563737) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) (Tr.node
    (0) branch6369 .nil)) (Tr.node (0) (Tr.node (0) branch7558 .nil) (Tr.node (0) branch5338
    .nil))) (Tr.node (0) (Tr.node (-391498881431767337807606265) (Tr.node (0) branch7962 .nil)
    (Tr.node (0) branch5976 .nil)) (Tr.node (0) (Tr.node (260416666666666666666666667) branch6981
    .nil) (Tr.node (0) branch4992 branch8430))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9200 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-581208914542247875581208917) (Tr.node (0) (Tr.node
    (227066303360581289736603088) branch7783 .nil) (Tr.node (0) branch6182 .nil)) (Tr.node (0)
    (Tr.node (267857142857142857142857143) branch7175 .nil) (Tr.node (0) .nil branch8416)))
    (Tr.node (0) (Tr.node (-413359788359788359788359789) (Tr.node (237642585551330798479087452)
    branch6367 .nil) (Tr.node (0) branch4732 .nil)) (Tr.node (0) (Tr.node
    (-352112676056338028169014085) .nil .nil) (Tr.node (0) branch4604 branch8558))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9201 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-112994350282485875706214689) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9202 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-182748538011695906432748538) .nil .nil)
    (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node (230627306273062730627306273) branch7178
    .nil) (Tr.node (0) .nil branch9201))) (Tr.node (0) (Tr.node (434027777777777777777777779)
    (Tr.node (-310752019888129272840273461) branch5903 .nil) .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) branch6063 .nil) (Tr.node (0) branch4606 branch8753))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2220302695906108224119213499`. -/
def branch9203 : Tr ℤ :=
  (Tr.node (-2220302695906108224119213499) (Tr.node (0) (Tr.node (-965910532279077731393230021)
    (Tr.node (-852682670864489046307228128) branch8962 branch9191) (Tr.node (0) branch9192
    branch9194)) (Tr.node (0) (Tr.node (1120472029189134452292347034) branch8554 branch9195)
    (Tr.node (0) branch9196 branch9198))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1194087649679754942912837652) branch9199 branch8751) (Tr.node (0) branch8968 branch9200))
    (Tr.node (0) (Tr.node (1350528340600968407042732646) branch8970 branch9202) (Tr.node (0)
    branch8971 branch8562))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9204 : Tr ℤ :=
  (Tr.node (0) (Tr.node (561683006535947712418300655) (Tr.node (354308390022675736961451247)
    (Tr.node (242954324586977648202137998) branch7586 .nil) (Tr.node (0) branch6187 .nil))
    (Tr.node (0) (Tr.node (224014336917562724014336917) branch7181 .nil) .nil)) (Tr.node (0)
    (Tr.node (-366666666666666666666666667) (Tr.node (-197784810126582278481012658) branch7779
    .nil) (Tr.node (0) branch5773 .nil)) (Tr.node (0) (Tr.node (-329815303430079155672823219)
    branch6779 .nil) (Tr.node (0) branch4801 branch8758))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9205 : Tr ℤ :=
  (Tr.node (0) (Tr.node (105351875263379688158449220) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9206 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-706845238095238095238095239) (Tr.node (337577160493827160493827161)
    (Tr.node (0) branch7335 .nil) (Tr.node (0) branch5375 .nil)) (Tr.node (0) (Tr.node
    (-282167042889390519187358916) branch7184 .nil) (Tr.node (0) branch5195 branch9205)))
    (Tr.node (0) (Tr.node (381944444444444444444444446) (Tr.node (-315457413249211356466876971)
    branch7565 .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node
    (248015873015873015873015873) .nil .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9207 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-450402713013988978380669778) (Tr.node (-343541421279937180997251669)
    (Tr.node (-192901234567901234567901234) branch8146 .nil) (Tr.node (0) branch6190 .nil))
    (Tr.node (0) (Tr.node (275330396475770925110132158) branch7186 .nil) (Tr.node (0) branch4501
    .nil))) (Tr.node (0) (Tr.node (-455729166666666666666666667) (Tr.node
    (298685782556750298685782556) branch7783 .nil) (Tr.node (0) branch5593 .nil)) (Tr.node (0)
    (Tr.node (0) branch6782 .nil) (Tr.node (0) .nil branch8760))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9208 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-114442664225223163195239185) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9209 : Tr ℤ :=
  (Tr.node (0) (Tr.node (712481962481962481962481964) (Tr.node (397582697201017811704834605)
    (Tr.node (-276395798783858485351022664) .nil .nil) (Tr.node (0) branch4966 .nil)) (Tr.node
    (0) (Tr.node (-289128758673862760215882806) branch6991 .nil) (Tr.node (0) branch4764
    branch9208))) (Tr.node (0) (Tr.node (479714912280701754385964913) (Tr.node (0) branch7568
    .nil) (Tr.node (0) branch5595 .nil)) (Tr.node (0) (Tr.node (-360230547550432276657060518)
    branch5760 .nil) (Tr.node (0) branch4611 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9210 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-687210648148148148148148149) (Tr.node (-260416666666666666666666668)
    (Tr.node (198412698412698412698412698) branch8149 .nil) .nil) (Tr.node (0) (Tr.node
    (-272331154684095860566448802) .nil .nil) (Tr.node (0) branch5199 branch8359))) (Tr.node (0)
    (Tr.node (-376299945265462506841817189) (Tr.node (254841997961264016309887869) branch6962
    .nil) (Tr.node (0) branch5252 .nil)) (Tr.node (0) (Tr.node (0) branch6786 .nil) (Tr.node (0)
    branch4613 branch8764))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9211 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-597297742626462349645740650) (Tr.node (-364128173116937161880982106)
    (Tr.node (264550264550264550264550264) branch8151 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch5436 .nil) (Tr.node (0) branch5003 branch8779))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-318674314850223072020395156) branch7571 .nil) (Tr.node (0) branch5598 .nil)) (Tr.node (0)
    (Tr.node (-354777672658467360454115421) branch6580 .nil) (Tr.node (0) branch4616
    branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-922481261022927689594356264`. -/
def branch9212 : Tr ℤ :=
  (Tr.node (-922481261022927689594356264) (Tr.node (-527033730158730158730158731) (Tr.node
    (365497076023391812865497076) (Tr.node (0) branch8350 .nil) (Tr.node (0) branch6075 .nil))
    (Tr.node (0) (Tr.node (-195312500000000000000000000) branch7372 .nil) (Tr.node (0) branch5399
    .nil))) (Tr.node (0) (Tr.node (-413711583924349881796690308) (Tr.node
    (-289184499710815500289184499) branch6563 .nil) (Tr.node (0) branch5990 .nil)) (Tr.node (0)
    (Tr.node (307881773399014778325123152) branch6995 .nil) (Tr.node (0) branch4810 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9213 : Tr ℤ :=
  (Tr.node (0) (Tr.node (95675468809797168006123230) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9214 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (360082304526748971193415638) (Tr.node
    (-173611111111111111111111111) branch7976 .nil) (Tr.node (0) branch4813 .nil)) (Tr.node (0)
    (Tr.node (270562770562770562770562770) branch6998 .nil) (Tr.node (0) branch4501 branch9213)))
    (Tr.node (0) (Tr.node (0) (Tr.node (284090909090909090909090909) branch6476 .nil) .nil)
    (Tr.node (0) (Tr.node (365497076023391812865497076) branch6583 .nil) (Tr.node (0) branch4401
    branch8573))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9215 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2797219095793624743331642534) (Tr.node (-1031827466174549659896260340)
    (Tr.node (0) branch8565 branch9204) (Tr.node (0) branch8974 branch9206)) (Tr.node (0)
    (Tr.node (1324807408620456866070901161) branch8976 branch9207) (Tr.node (0) branch8977
    branch9209))) (Tr.node (0) (Tr.node (2166214914543235684935149107) (Tr.node
    (-780174037092105458898730741) branch8979 branch9210) (Tr.node (0) branch8982 branch9211))
    (Tr.node (0) (Tr.node (1428489265512073361868628027) branch9212 branch8767) (Tr.node (0)
    branch8768 branch9214))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3776641472544209326941805018`. -/
def branch9216 : Tr ℤ :=
  (Tr.node (3776641472544209326941805018) (Tr.node (-3714147019670343362348025821) (Tr.node
    (-3446578267888736809965797154) (Tr.node (4131898505134149506066457082) branch9003
    branch9018) (Tr.node (0) branch9033 branch9047)) (Tr.node (0) (Tr.node
    (-2896107312793402280153650890) branch9063 branch9075) (Tr.node (0) branch9089 branch9103)))
    (Tr.node (0) (Tr.node (-3398406798055837327457783233) (Tr.node
    (-2125586254479667137256420071) branch9118 branch9136) (Tr.node (0) branch9147 branch9162))
    (Tr.node (0) (Tr.node (0) branch9173 branch9190) (Tr.node (0) branch9203 branch9215))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9217 : Tr ℤ :=
  (Tr.node (0) (Tr.node (446428571428571428571428573) (Tr.node (0) (Tr.node
    (238095238095238095238095238) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (221631205673758865248226950) branch5095 .nil) (Tr.node (0) branch5008 .nil))) (Tr.node (0)
    (Tr.node (-358072916666666666666666667) (Tr.node (225225225225225225225225225) branch7578
    .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4621 branch8577))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9218 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-76312576312576312576312576) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-597046544312169312169312173`. -/
def branch9219 : Tr ℤ :=
  (Tr.node (-597046544312169312169312173) (Tr.node (578703703703703703703703704) (Tr.node
    (367647058823529411764705883) (Tr.node (-252016129032258064516129032) branch8156 .nil)
    (Tr.node (0) branch6200 .nil)) (Tr.node (0) (Tr.node (0) branch6028 .nil) (Tr.node (0)
    branch4413 branch9218))) (Tr.node (0) (Tr.node (-382965686274509803921568627) (Tr.node
    (240847784200385356454720616) .nil .nil) (Tr.node (0) branch5786 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch6402 .nil) (Tr.node (0) branch4623 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `746693121693121693121693124`. -/
def branch9220 : Tr ℤ :=
  (Tr.node (746693121693121693121693124) (Tr.node (528381642512077294685990339) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) (Tr.node (0)
    branch5362 .nil)) (Tr.node (0) (Tr.node (239158163265306122448979592) branch5325 .nil)
    (Tr.node (0) branch5209 .nil))) (Tr.node (0) (Tr.node (-396286231884057971014492754) (Tr.node
    (0) branch7797 .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0) (Tr.node
    (250000000000000000000000000) .nil .nil) (Tr.node (0) branch4642 branch8631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9221 : Tr ℤ :=
  (Tr.node (0) (Tr.node (96899224806201550387596899) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868331128747795414462081131`. -/
def branch9222 : Tr ℤ :=
  (Tr.node (868331128747795414462081131) (Tr.node (636990407673860911270983215) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) branch8159 .nil)
    (Tr.node (0) branch6203 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) .nil
    .nil) (Tr.node (0) branch5212 branch9221))) (Tr.node (0) (Tr.node
    (405092592592592592592592593) (Tr.node (-294811320754716981132075471) branch4966 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch6569 .nil) (Tr.node (0) branch4626 branch8774))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9223 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-331439393939393939393939395) (Tr.node (0) branch8162 .nil)
    (Tr.node (0) branch5999 .nil)) (Tr.node (0) (Tr.node (0) branch7006 .nil) (Tr.node (0)
    branch5016 branch9071))) (Tr.node (0) (Tr.node (347222222222222222222222223) (Tr.node
    (252525252525252525252525252) branch6026 .nil) (Tr.node (0) branch5607 .nil)) (Tr.node (0)
    (Tr.node (329815303430079155672823218) branch6591 .nil) (Tr.node (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9224 : Tr ℤ :=
  (Tr.node (0) (Tr.node (91979396615158204562178072) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9225 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-530478395061728395061728397) (Tr.node (-365497076023391812865497076)
    (Tr.node (211505922165820642978003384) branch8164 .nil) (Tr.node (0) branch6206 .nil))
    (Tr.node (0) (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0) .nil
    branch9224))) (Tr.node (0) (Tr.node (0) (Tr.node (-190548780487804878048780487) branch7802
    .nil) (Tr.node (0) branch4415 .nil)) (Tr.node (0) (Tr.node (-312500000000000000000000000)
    branch6593 .nil) (Tr.node (0) branch4629 branch8777))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1402843376193107774143385576`. -/
def branch9226 : Tr ℤ :=
  (Tr.node (-1402843376193107774143385576) (Tr.node (0) (Tr.node (-884458183802044595513086478)
    (Tr.node (-1305527998236331569664903002) branch8771 branch9217) (Tr.node (0) branch9219
    branch8988)) (Tr.node (0) (Tr.node (-679793905534037112984481410) branch9220 branch8990)
    (Tr.node (0) branch9222 branch8992))) (Tr.node (0) (Tr.node (1796211235823854003553727252)
    (Tr.node (-883439998806540159923618572) branch8776 branch9223) (Tr.node (0) branch9225
    branch8996)) (Tr.node (0) (Tr.node (1309269332843894247403019339) branch8997 branch8999)
    (Tr.node (0) branch9000 branch9002))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9227 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-76593137254901960784313725) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9228 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-498670212765957446808510640) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) branch5813 .nil) (Tr.node (0) branch6006 .nil)) (Tr.node (0)
    (Tr.node (0) branch6934 .nil) (Tr.node (0) branch5025 branch9227))) (Tr.node (0) (Tr.node
    (419628751974723538704581359) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0)
    branch5275 .nil)) (Tr.node (0) (Tr.node (-327797202797202797202797203) branch5464 .nil)
    (Tr.node (0) .nil branch8587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9229 : Tr ℤ :=
  (Tr.node (0) (Tr.node (107388316151202749140893470) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-623005089717046238785369225`. -/
def branch9230 : Tr ℤ :=
  (Tr.node (-623005089717046238785369225) (Tr.node (602324263038548752834467121) (Tr.node
    (359195402298850574712643678) (Tr.node (0) branch8171 .nil) (Tr.node (0) branch6213 .nil))
    (Tr.node (0) (Tr.node (-256147540983606557377049181) branch7202 .nil) (Tr.node (0) .nil
    branch9229))) (Tr.node (0) (Tr.node (385802469135802469135802470) (Tr.node
    (274725274725274725274725274) branch7253 .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0)
    (Tr.node (217013888888888888888888888) branch6049 .nil) (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-627158656672545561434450325`. -/
def branch9231 : Tr ℤ :=
  (Tr.node (-627158656672545561434450325) (Tr.node (454695767195767195767195768) (Tr.node
    (332446808510638297872340425) (Tr.node (-187687687687687687687687687) branch5209 .nil)
    (Tr.node (0) branch5869 .nil)) (Tr.node (0) (Tr.node (250501002004008016032064128) branch7204
    .nil) (Tr.node (0) branch4448 .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496)
    (Tr.node (274122807017543859649122807) branch7018 .nil) (Tr.node (0) branch5799 .nil))
    (Tr.node (0) (Tr.node (290247678018575851393188855) .nil .nil) (Tr.node (0) .nil
    branch8783))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9232 : Tr ℤ :=
  (Tr.node (0) (Tr.node (601708074534161490683229816) (Tr.node (324074074074074074074074075)
    (Tr.node (-173611111111111111111111111) branch7196 .nil) (Tr.node (0) branch6011 .nil))
    (Tr.node (0) (Tr.node (228102189781021897810218978) .nil .nil) (Tr.node (0) branch5029
    branch8991))) (Tr.node (0) (Tr.node (347222222222222222222222223) (Tr.node
    (289351851851851851851851851) branch6547 .nil) (Tr.node (0) branch5417 .nil)) (Tr.node (0)
    (Tr.node (0) branch5157 .nil) (Tr.node (0) branch4423 branch8590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9233 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-111012433392539964476021314) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `914254590725178960473078125`. -/
def branch9234 : Tr ℤ :=
  (Tr.node (914254590725178960473078125) (Tr.node (550474254742547425474254743) (Tr.node
    (407166123778501628664495114) .nil (Tr.node (0) branch6217 .nil)) (Tr.node (0) (Tr.node
    (228658536585365853658536585) branch7206 .nil) (Tr.node (0) branch5221 branch9233))) (Tr.node
    (0) (Tr.node (-439257028112449799196787149) (Tr.node (0) branch7167 .nil) (Tr.node (0)
    branch4867 .nil)) (Tr.node (0) (Tr.node (-318877551020408163265306122) branch6604 .nil)
    (Tr.node (0) branch4478 branch8592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-516557197591680350301039957`. -/
def branch9235 : Tr ℤ :=
  (Tr.node (-516557197591680350301039957) (Tr.node (0) (Tr.node (-375000000000000000000000000)
    (Tr.node (-173611111111111111111111111) branch5120 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5223
    .nil))) (Tr.node (0) (Tr.node (-392025089605734767025089606) (Tr.node
    (-204248366013071895424836601) branch7811 .nil) (Tr.node (0) branch5801 .nil)) (Tr.node (0)
    (Tr.node (0) branch6810 .nil) (Tr.node (0) branch4532 branch8787))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9236 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-91911764705882352941176470) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9237 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-520833333333333333333333334) (Tr.node (-310019841269841269841269841)
    (Tr.node (248015873015873015873015873) branch7561 .nil) (Tr.node (0) branch6014 .nil))
    (Tr.node (0) (Tr.node (-270953757225433526011560693) branch7016 .nil) (Tr.node (0) .nil
    branch9236))) (Tr.node (0) (Tr.node (-372023809523809523809523811) (Tr.node
    (228519195612431444241316270) .nil .nil) (Tr.node (0) branch4968 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch6606 .nil) (Tr.node (0) branch4638 branch8595))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868298708372237784002489889`. -/
def branch9238 : Tr ℤ :=
  (Tr.node (868298708372237784002489889) (Tr.node (0) (Tr.node (-400641025641025641025641026)
    (Tr.node (-255102040816326530612244897) branch7925 .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) branch7209 .nil) (Tr.node (0) branch5226 branch8806)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-293427230046948356807511737) branch6593 .nil) (Tr.node
    (0) branch5221 .nil)) (Tr.node (0) (Tr.node (-314597315436241610738255034) branch5265 .nil)
    (Tr.node (0) branch4640 branch8790))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-682043650793650793650793655`. -/
def branch9239 : Tr ℤ :=
  (Tr.node (-682043650793650793650793655) (Tr.node (0) (Tr.node (297619047619047619047619048)
    (Tr.node (-161498708010335917312661498) branch8180 .nil) (Tr.node (0) branch6222 .nil))
    (Tr.node (0) (Tr.node (250000000000000000000000000) branch7212 .nil) (Tr.node (0) branch4528
    .nil))) (Tr.node (0) (Tr.node (-411184210526315789473684211) (Tr.node
    (-299043062200956937799043062) branch6060 .nil) .nil) (Tr.node (0) (Tr.node
    (322997416020671834625322997) branch6610 .nil) (Tr.node (0) branch4644 branch8599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9240 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1379805892935112433327135162) (Tr.node (1483663761452635915833758642)
    (Tr.node (-750139236981342244500139240) branch8782 branch9228) (Tr.node (0) branch9230
    branch9006)) (Tr.node (0) (Tr.node (0) branch9231 branch9232) (Tr.node (0) branch9234
    branch9010))) (Tr.node (0) (Tr.node (-1016681218832206030990468372) (Tr.node (0) branch9235
    branch9237) (Tr.node (0) branch9238 branch9014)) (Tr.node (0) (Tr.node
    (1319443630235731456525376813) branch9015 branch8792) (Tr.node (0) branch9239 branch9017))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9241 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-111706881143878462913315460) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9242 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-614872685185185185185185186) (Tr.node (-326980568011958146487294470)
    (Tr.node (195618153364632237871674491) branch8184 .nil) (Tr.node (0) branch6020 .nil))
    (Tr.node (0) (Tr.node (233208955223880597014925373) .nil .nil) (Tr.node (0) branch5037
    branch9241))) (Tr.node (0) (Tr.node (341021825396825396825396827) (Tr.node
    (-301204819277108433734939759) branch7599 .nil) (Tr.node (0) branch5621 .nil)) (Tr.node (0)
    (Tr.node (0) branch5436 .nil) (Tr.node (0) branch4458 branch8602))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9243 : Tr ℤ :=
  (Tr.node (0) (Tr.node (96302003081664098613251155) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9244 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-516141141141141141141141143) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) (Tr.node (0) branch6225 .nil)) (Tr.node (0) (Tr.node
    (212585034013605442176870748) branch6897 .nil) (Tr.node (0) branch5020 branch9243))) (Tr.node
    (0) (Tr.node (-416666666666666666666666667) (Tr.node (0) branch7819 .nil) (Tr.node (0)
    branch5501 .nil)) (Tr.node (0) (Tr.node (-309405940594059405940594059) branch6817 .nil)
    (Tr.node (0) branch4438 branch8644))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-544733044733044733044733046`. -/
def branch9245 : Tr ℤ :=
  (Tr.node (-544733044733044733044733046) (Tr.node (556865828092243186582809224) (Tr.node (0)
    (Tr.node (0) branch7679 .nil) (Tr.node (0) branch5221 .nil)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000) branch7217 .nil) .nil)) (Tr.node (0) (Tr.node
    (-303819444444444444444444445) (Tr.node (-284738041002277904328018223) branch7821 .nil)
    (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (301204819277108433734939759) branch5449
    .nil) (Tr.node (0) branch4837 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9246 : Tr ℤ :=
  (Tr.node (0) (Tr.node (559807256235827664399092972) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) branch8003 .nil) (Tr.node (0) branch6023 .nil)) (Tr.node (0)
    (Tr.node (252695417789757412398921833) branch6871 .nil) (Tr.node (0) branch5041 branch9023)))
    (Tr.node (0) (Tr.node (353652263374485596707818931) (Tr.node (162760416666666666666666666)
    branch7602 .nil) (Tr.node (0) branch5624 .nil)) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9247 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-69213732004429678848283499) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-627988909238909238909238912`. -/
def branch9248 : Tr ℤ :=
  (Tr.node (-627988909238909238909238912) (Tr.node (-455097087378640776699029128) (Tr.node
    (-405844155844155844155844156) (Tr.node (-198412698412698412698412698) branch8186 .nil)
    (Tr.node (0) branch6229 .nil)) (Tr.node (0) (Tr.node (0) branch7219 .nil) (Tr.node (0)
    branch5234 branch9247))) (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node
    (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5626 .nil)) (Tr.node (0) (Tr.node
    (277366863905325443786982249) branch6614 .nil) (Tr.node (0) branch4651 branch8796))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `708885875025115531444645371`. -/
def branch9249 : Tr ℤ :=
  (Tr.node (708885875025115531444645371) (Tr.node (-465785907859078590785907860) (Tr.node (0)
    (Tr.node (205254515599343185550082101) branch8267 .nil) (Tr.node (0) branch5157 .nil))
    (Tr.node (0) (Tr.node (216013824884792626728110599) branch7410 .nil) (Tr.node (0) branch5236
    .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) (Tr.node
    (211505922165820642978003384) branch7825 .nil) (Tr.node (0) branch5816 .nil)) (Tr.node (0)
    (Tr.node (271739130434782608695652174) .nil .nil) (Tr.node (0) branch4842 branch8798))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9250 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-398936170212765957446808510) (Tr.node
    (144675925925925925925925925) branch7077 .nil) .nil) (Tr.node (0) (Tr.node
    (-258264462809917355371900827) branch7221 .nil) (Tr.node (0) branch5239 branch8644)))
    (Tr.node (0) (Tr.node (-426413255360623781676413256) (Tr.node (243664717348927875243664717)
    branch5921 .nil) .nil) (Tr.node (0) (Tr.node (313283208020050125313283208) branch6618 .nil)
    (Tr.node (0) branch4654 branch8800))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9251 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-575396825396825396825396827) (Tr.node (384378843788437884378843789)
    (Tr.node (-272331154684095860566448801) .nil .nil) (Tr.node (0) branch6028 .nil)) (Tr.node
    (0) (Tr.node (-283232628398791540785498489) branch7032 .nil) (Tr.node (0) branch4844
    branch8666))) (Tr.node (0) (Tr.node (374455337690631808278867104) (Tr.node (0) branch7412
    .nil) (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (-252016129032258064516129032)
    branch5839 .nil) (Tr.node (0) branch4441 branch8384))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9252 : Tr ℤ :=
  (Tr.node (0) (Tr.node (103220478943022295623451692) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9253 : Tr ℤ :=
  (Tr.node (0) (Tr.node (548245614035087719298245614) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) branch8195 .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch6606 .nil) (Tr.node (0) .nil branch9252)))
    (Tr.node (0) (Tr.node (-447341513292433537832310839) (Tr.node (223613595706618962432915921)
    branch7607 .nil) (Tr.node (0) branch5630 .nil)) (Tr.node (0) (Tr.node
    (297619047619047619047619047) branch6622 .nil) (Tr.node (0) .nil branch8611))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9254 : Tr ℤ :=
  (Tr.node (0) (Tr.node (639942190868116794042719971) (Tr.node (-373931623931623931623931625)
    (Tr.node (-277161862527716186252771618) branch8011 .nil) (Tr.node (0) branch5822 .nil))
    (Tr.node (0) (Tr.node (0) branch6827 .nil) (Tr.node (0) branch4848 branch9031))) (Tr.node (0)
    (Tr.node (505952380952380952380952381) (Tr.node (268817204301075268817204301) .nil .nil)
    (Tr.node (0) branch5212 .nil)) (Tr.node (0) (Tr.node (340909090909090909090909091) branch6425
    .nil) (Tr.node (0) branch4445 branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1991454356140317902548862453`. -/
def branch9255 : Tr ℤ :=
  (Tr.node (-1991454356140317902548862453) (Tr.node (2283156978044511531168704459) (Tr.node
    (1488058801017232833649270064) (Tr.node (1170634920634920634920634921) branch8794 branch9242)
    (Tr.node (0) branch9244 branch9022)) (Tr.node (0) (Tr.node (1084327770183033340928077776)
    branch9245 branch9246) (Tr.node (0) branch9248 branch9025))) (Tr.node (0) (Tr.node
    (1720136156575630497627140096) (Tr.node (1053968570415938836991468574) branch9249 branch9026)
    (Tr.node (0) branch9250 branch9251)) (Tr.node (0) (Tr.node (-892190937204787620300085676)
    branch8803 branch9029) (Tr.node (0) branch9253 branch9254))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9256 : Tr ℤ :=
  (Tr.node (0) (Tr.node (93214019388516032811334824) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9257 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-504032258064516129032258066) (Tr.node (-325520833333333333333333334)
    (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node
    (0) (Tr.node (-268624641833810888252148997) branch6425 .nil) (Tr.node (0) branch5048
    branch9256))) (Tr.node (0) (Tr.node (413359788359788359788359789) .nil (Tr.node (0)
    branch5634 .nil)) (Tr.node (0) (Tr.node (315656565656565656565656565) .nil .nil) (Tr.node (0)
    branch4657 branch8614))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9258 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-482253086419753086419753087) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) branch8395 .nil) (Tr.node (0) branch5536 .nil))
    (Tr.node (0) (Tr.node (237341772151898734177215190) branch7230 .nil) .nil)) (Tr.node (0)
    (Tr.node (-402854511970534069981583794) (Tr.node (-178062678062678062678062678) branch7832
    .nil) (Tr.node (0) branch4813 .nil)) (Tr.node (0) (Tr.node (264830508474576271186440678)
    branch6833 .nil) (Tr.node (0) branch4854 branch8809))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9259 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-111111111111111111111111111) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `891479276895943562610229280`. -/
def branch9260 : Tr ℤ :=
  (Tr.node (891479276895943562610229280) (Tr.node (578703703703703703703703705) (Tr.node
    (-409388646288209606986899564) .nil (Tr.node (0) branch6237 .nil)) (Tr.node (0) (Tr.node
    (218531468531468531468531469) branch7232 .nil) (Tr.node (0) branch5249 branch9259))) (Tr.node
    (0) (Tr.node (-441919191919191919191919192) (Tr.node (-234962406015037593984962406)
    branch6367 .nil) .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch5856 .nil)
    (Tr.node (0) branch4662 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9261 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (359195402298850574712643678) (Tr.node
    (-182215743440233236151603498) branch8018 .nil) .nil) (Tr.node (0) (Tr.node
    (260416666666666666666666667) branch7044 .nil) (Tr.node (0) branch4642 branch8644))) (Tr.node
    (0) (Tr.node (-374455337690631808278867104) (Tr.node (-305623471882640586797066014)
    branch5880 .nil) .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch6629 .nil)
    (Tr.node (0) branch4452 branch8618))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9262 : Tr ℤ :=
  (Tr.node (0) (Tr.node (101378751013787510137875101) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `923520923520923520923520926`. -/
def branch9263 : Tr ℤ :=
  (Tr.node (923520923520923520923520926) (Tr.node (-545634920634920634920634922) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) branch8201 .nil) (Tr.node (0) branch5244 .nil))
    (Tr.node (0) (Tr.node (-259695290858725761772853186) branch7234 .nil) (Tr.node (0) branch5252
    branch9262))) (Tr.node (0) (Tr.node (375859106529209621993127148) (Tr.node
    (-200320512820512820512820512) branch7618 .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4664 branch8816))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9264 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-85733882030178326474622770) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `755759479717813051146384481`. -/
def branch9265 : Tr ℤ :=
  (Tr.node (755759479717813051146384481) (Tr.node (-591856060606060606060606060) (Tr.node
    (372023809523809523809523810) (Tr.node (0) branch8204 .nil) (Tr.node (0) branch6243 .nil))
    (Tr.node (0) (Tr.node (234962406015037593984962406) .nil .nil) (Tr.node (0) branch5254
    branch9264))) (Tr.node (0) (Tr.node (440140845070422535211267606) (Tr.node
    (-288683602771362586605080831) branch6159 .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4666 branch8818))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-702711640211640211640211643`. -/
def branch9266 : Tr ℤ :=
  (Tr.node (-702711640211640211640211643) (Tr.node (0) (Tr.node (282622739018087855297157623)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) branch6046 .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7622 .nil) (Tr.node (0) branch5642
    .nil)) (Tr.node (0) (Tr.node (-324394463667820069204152249) branch6597 .nil) (Tr.node (0)
    branch4668 branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9267 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2515663902434977851204921289) (Tr.node (-993284916996591819322269742)
    (Tr.node (-1364019314780005569479253694) branch8807 branch9257) (Tr.node (0) branch8808
    branch9036)) (Tr.node (0) (Tr.node (-749350001386342238472564290) branch9258 branch9038)
    (Tr.node (0) branch9260 branch9041))) (Tr.node (0) (Tr.node (-1219551552670705113798933108)
    (Tr.node (-756768815979342295131768818) branch8814 branch9261) (Tr.node (0) branch9263
    branch9042)) (Tr.node (0) (Tr.node (0) branch9265 branch9045) (Tr.node (0) branch9266
    branch9046))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9268 : Tr ℤ :=
  (Tr.node (0) (Tr.node (568181818181818181818181819) (Tr.node (-326249067859806114839671887)
    (Tr.node (-198412698412698412698412698) branch6888 .nil) (Tr.node (0) branch6046 .nil))
    (Tr.node (0) (Tr.node (266524520255863539445628997) branch7238 .nil) (Tr.node (0) branch5025
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-300842358604091456077015643) branch7625 .nil)
    (Tr.node (0) branch5223 .nil)) (Tr.node (0) (Tr.node (0) branch4759 .nil) (Tr.node (0) .nil
    branch8624))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9269 : Tr ℤ :=
  (Tr.node (0) (Tr.node (106292517006802721088435374) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-603331244778613199665831248`. -/
def branch9270 : Tr ℤ :=
  (Tr.node (-603331244778613199665831248) (Tr.node (0) (Tr.node (325520833333333333333333333)
    (Tr.node (189107413010590015128593040) branch8208 .nil) (Tr.node (0) branch6247 .nil))
    (Tr.node (0) (Tr.node (-255102040816326530612244898) branch7240 .nil) (Tr.node (0) branch5259
    branch9269))) (Tr.node (0) (Tr.node (392025089605734767025089606) (Tr.node
    (-231481481481481481481481481) branch7843 .nil) .nil) (Tr.node (0) (Tr.node
    (308641975308641975308641975) branch6217 .nil) (Tr.node (0) .nil branch8824))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9271 : Tr ℤ :=
  (Tr.node (0) (Tr.node (591422466422466422466422467) (Tr.node (-338360402165506573859242073)
    (Tr.node (0) branch8025 .nil) .nil) (Tr.node (0) (Tr.node (262605042016806722689075630)
    branch7053 .nil) (Tr.node (0) branch4977 branch9051))) (Tr.node (0) (Tr.node
    (419061302681992337164750958) (Tr.node (-306748466257668711656441717) branch6900 .nil)
    (Tr.node (0) branch5646 .nil)) (Tr.node (0) (Tr.node (-277777777777777777777777777)
    branch6273 .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9272 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-452898550724637681159420290) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) branch8211 .nil) (Tr.node (0) branch6251 .nil))
    (Tr.node (0) (Tr.node (0) branch7244 .nil) (Tr.node (0) .nil branch9178))) (Tr.node (0)
    (Tr.node (400641025641025641025641026) (Tr.node (221238938053097345132743362) branch7629
    .nil) (Tr.node (0) branch5648 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047)
    branch6637 .nil) (Tr.node (0) branch4672 branch8829))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9273 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-112057373375168086060062752) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9274 : Tr ℤ :=
  (Tr.node (0) (Tr.node (473484848484848484848484850) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) branch8028 .nil) (Tr.node (0) branch6053 .nil)) (Tr.node (0)
    (Tr.node (235552763819095477386934674) .nil .nil) (Tr.node (0) branch5063 branch9273)))
    (Tr.node (0) (Tr.node (335038986354775828460038987) (Tr.node (227686703096539162112932604)
    branch5880 .nil) (Tr.node (0) branch4510 .nil)) (Tr.node (0) (Tr.node
    (-330687830687830687830687831) .nil .nil) (Tr.node (0) branch4675 branch8629))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9275 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-72337962962962962962962962) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-658809979930669585841999638`. -/
def branch9276 : Tr ℤ :=
  (Tr.node (-658809979930669585841999638) (Tr.node (-532945736434108527131782947) (Tr.node
    (347222222222222222222222222) (Tr.node (-254323499491353001017293997) branch6547 .nil)
    (Tr.node (0) branch6254 .nil)) (Tr.node (0) (Tr.node (0) branch6897 .nil) (Tr.node (0)
    branch4732 branch9275))) (Tr.node (0) (Tr.node (454876273653566229985443960) (Tr.node
    (270562770562770562770562770) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node
    (260416666666666666666666667) branch6639 .nil) (Tr.node (0) branch4677 branch8832))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `811622958362088796871405570`. -/
def branch9277 : Tr ℤ :=
  (Tr.node (811622958362088796871405570) (Tr.node (454695767195767195767195768) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch6256 .nil)) (Tr.node (0) (Tr.node (-252355316285329744279946164) branch5695 .nil)
    (Tr.node (0) branch5265 .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) (Tr.node
    (0) branch6817 .nil) (Tr.node (0) branch5844 .nil)) (Tr.node (0) (Tr.node
    (-304878048780487804878048780) branch6470 .nil) (Tr.node (0) branch4874 branch8834))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-579868097473731276548177960`. -/
def branch9278 : Tr ℤ :=
  (Tr.node (-579868097473731276548177960) (Tr.node (-610853909465020576131687243) (Tr.node
    (300068587105624142661179699) (Tr.node (193798449612403100775193798) branch8216 .nil) .nil)
    (Tr.node (0) (Tr.node (-263713080168776371308016878) .nil .nil) (Tr.node (0) branch5068
    branch8735))) (Tr.node (0) (Tr.node (-445973496432212028542303772) (Tr.node
    (-224014336917562724014336917) branch7637 .nil) (Tr.node (0) branch5653 .nil)) (Tr.node (0)
    (Tr.node (0) branch6642 .nil) (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9279 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1400382867130998804130151600) (Tr.node (1339844996487938044866418938)
    (Tr.node (-818846056941295036533131773) branch8823 branch9268) (Tr.node (0) branch9270
    branch9050)) (Tr.node (0) (Tr.node (1150814747305975376150814751) branch8827 branch9271)
    (Tr.node (0) branch9272 branch9054))) (Tr.node (0) (Tr.node (1806240523427512293517099516)
    (Tr.node (1055655044141886247149405048) branch8415 branch9274) (Tr.node (0) branch9276
    branch9057)) (Tr.node (0) (Tr.node (1426080556768605014219049310) branch9277 branch9059)
    (Tr.node (0) branch9278 branch9062))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9280 : Tr ℤ :=
  (Tr.node (0) (Tr.node (97809076682316118935837245) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9281 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-253182870370370370370370371) (Tr.node
    (-183823529411764705882352941) branch8219 .nil) (Tr.node (0) branch6058 .nil)) (Tr.node (0)
    (Tr.node (-202922077922077922077922078) branch7061 .nil) (Tr.node (0) branch4501
    branch9280))) (Tr.node (0) (Tr.node (-363756613756613756613756614) (Tr.node
    (-302297460701330108827085852) branch7642 .nil) .nil) (Tr.node (0) (Tr.node
    (328083989501312335958005249) branch6646 .nil) (Tr.node (0) branch4682 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9282 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-110277900308778120864578738) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9283 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) branch8221 .nil)
    (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (246710526315789473684210526) branch7250
    .nil) (Tr.node (0) branch5271 branch9282))) (Tr.node (0) (Tr.node
    (394144144144144144144144145) (Tr.node (-181159420289855072463768115) branch6233 .nil)
    (Tr.node (0) branch5658 .nil)) (Tr.node (0) (Tr.node (-310945273631840796019900497) .nil
    .nil) (Tr.node (0) .nil branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `735247055811571940604198672`. -/
def branch9284 : Tr ℤ :=
  (Tr.node (735247055811571940604198672) (Tr.node (563959660297239915074309979) (Tr.node
    (352443609022556390977443609) (Tr.node (-162760416666666666666666666) .nil .nil) (Tr.node (0)
    branch4895 .nil)) (Tr.node (0) (Tr.node (240384615384615384615384615) .nil .nil) (Tr.node (0)
    branch4867 .nil))) (Tr.node (0) (Tr.node (-401744719926538108356290175) (Tr.node
    (-285714285714285714285714285) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch6861 .nil)
    (Tr.node (0) branch4880 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9285 : Tr ℤ :=
  (Tr.node (0) (Tr.node (83277814790139906728847435) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `919725529100529100529100530`. -/
def branch9286 : Tr ℤ :=
  (Tr.node (919725529100529100529100530) (Tr.node (-461822660098522167487684731) (Tr.node
    (339673913043478260869565217) (Tr.node (235404896421845574387947269) branch6524 .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) branch6817 .nil) (Tr.node (0) branch5275
    branch9285))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) branch6949
    .nil) (Tr.node (0) branch5660 .nil)) (Tr.node (0) (Tr.node (-319420783645655877342419080)
    branch5449 .nil) (Tr.node (0) branch4686 branch8638))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9287 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-471536351165980795610425242) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) branch8428 .nil) (Tr.node (0) branch6263 .nil))
    (Tr.node (0) (Tr.node (-248344370860927152317880795) branch7446 .nil) .nil)) (Tr.node (0)
    (Tr.node (-393081761006289308176100630) (Tr.node (-192901234567901234567901234) branch6367
    .nil) (Tr.node (0) branch5682 .nil)) (Tr.node (0) (Tr.node (284090909090909090909090909)
    branch6176 .nil) (Tr.node (0) branch4560 branch8844))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9288 : Tr ℤ :=
  (Tr.node (0) (Tr.node (84175084175084175084175084) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9289 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539683) (Tr.node (319809941520467836257309942)
    (Tr.node (230627306273062730627306273) branch8042 .nil) (Tr.node (0) branch6065 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch5076 branch9288))) (Tr.node (0) (Tr.node
    (431910569105691056910569105) .nil (Tr.node (0) branch5663 .nil)) (Tr.node (0) (Tr.node
    (-333037300177619893428063943) branch5422 .nil) (Tr.node (0) branch4482 branch8640))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-690559858481545228533180342`. -/
def branch9290 : Tr ℤ :=
  (Tr.node (-690559858481545228533180342) (Tr.node (627955082742316784869976360) (Tr.node
    (-401498929336188436830835118) (Tr.node (0) branch8225 .nil) (Tr.node (0) branch5244 .nil))
    (Tr.node (0) (Tr.node (0) branch7253 .nil) (Tr.node (0) branch5278 branch8602))) (Tr.node (0)
    (Tr.node (459558823529411764705882353) (Tr.node (283446712018140589569160997) branch7648
    .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node (-288018433179723502304147465)
    .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `738053902116402116402116405`. -/
def branch9291 : Tr ℤ :=
  (Tr.node (738053902116402116402116405) (Tr.node (-504772393538913362701908958) (Tr.node
    (-388198757763975155279503106) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) branch6610 .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-394570707070707070707070707) (Tr.node
    (-288350634371395617070357554) branch7857 .nil) (Tr.node (0) branch5856 .nil)) (Tr.node (0)
    (Tr.node (267857142857142857142857143) branch6425 .nil) (Tr.node (0) .nil branch8847))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9292 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-111457868925546143557735176) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `949349647266313932980599652`. -/
def branch9293 : Tr ℤ :=
  (Tr.node (949349647266313932980599652) (Tr.node (446428571428571428571428573) (Tr.node
    (346068660022148394241417497) (Tr.node (-259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch6070 .nil)) (Tr.node (0) (Tr.node (242248062015503875968992248) branch5869 .nil)
    (Tr.node (0) .nil branch9292))) (Tr.node (0) (Tr.node (-354747162022703818369453046) (Tr.node
    (0) branch7653 .nil) (Tr.node (0) branch5667 .nil)) (Tr.node (0) (Tr.node
    (269396551724137931034482759) branch6656 .nil) (Tr.node (0) branch4691 branch8644))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9294 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1497398150849807717399015578) (Tr.node (-879336092910298295149839999)
    (Tr.node (986805845632600018564930849) branch8840 branch9281) (Tr.node (0) branch9283
    branch8425)) (Tr.node (0) (Tr.node (0) branch9284 branch9066) (Tr.node (0) branch9286
    branch9068))) (Tr.node (0) (Tr.node (0) (Tr.node (1073349013316118579276474016) branch9287
    branch9289) (Tr.node (0) branch9290 branch9070)) (Tr.node (0) (Tr.node
    (-938491086441607906560610905) branch9291 branch9072) (Tr.node (0) branch9293 branch9074))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9295 : Tr ℤ :=
  (Tr.node (0) (Tr.node (593932748538011695906432749) (Tr.node (350729517396184062850729517)
    (Tr.node (252525252525252525252525252) branch7783 .nil) .nil) (Tr.node (0) (Tr.node
    (-267475035663338088445078459) branch7073 .nil) (Tr.node (0) .nil branch9178))) (Tr.node (0)
    (Tr.node (400641025641025641025641026) (Tr.node (165343915343915343915343915) branch7657
    .nil) (Tr.node (0) branch5344 .nil)) (Tr.node (0) (Tr.node (312500000000000000000000000)
    branch6660 .nil) (Tr.node (0) branch4694 branch8648))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-853725749559082892416225751`. -/
def branch9296 : Tr ℤ :=
  (Tr.node (-853725749559082892416225751) (Tr.node (-483473980309423347398030944) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) branch8441 .nil) (Tr.node (0) branch6267 .nil))
    (Tr.node (0) (Tr.node (208333333333333333333333333) branch6383 .nil) .nil)) (Tr.node (0)
    (Tr.node (-399543378995433789954337899) (Tr.node (-186011904761904761904761904) branch7864
    .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) (Tr.node (279017857142857142857142857) .nil
    .nil) (Tr.node (0) branch4438 branch8855))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9297 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-438687035507844756399669697) (Tr.node (0) (Tr.node
    (257201646090534979423868312) branch6524 .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0)
    (Tr.node (-248015873015873015873015873) branch7077 .nil) (Tr.node (0) branch5084 .nil)))
    (Tr.node (0) (Tr.node (440505804311774461028192372) (Tr.node (-307503075030750307503075030)
    branch7426 .nil) (Tr.node (0) branch5479 .nil)) (Tr.node (0) (Tr.node
    (315656565656565656565656565) branch6663 .nil) (Tr.node (0) .nil branch8650))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9298 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-110963160230803373280071016) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-636144609358895073180787468`. -/
def branch9299 : Tr ℤ :=
  (Tr.node (-636144609358895073180787468) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (192604006163328197226502311) .nil .nil) (Tr.node (0) branch6270 .nil)) (Tr.node (0)
    (Tr.node (252016129032258064516129032) branch6998 .nil) (Tr.node (0) branch5288 branch9298)))
    (Tr.node (0) (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (-263713080168776371308016877) branch6665 .nil) (Tr.node (0) branch4415
    branch8652))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9300 : Tr ℤ :=
  (Tr.node (0) (Tr.node (93423019431988041853512705) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9301 : Tr ℤ :=
  (Tr.node (0) (Tr.node (645661157024793388429752067) (Tr.node (-333714721586575133485888635)
    (Tr.node (144675925925925925925925925) branch7776 .nil) (Tr.node (0) branch6079 .nil))
    (Tr.node (0) (Tr.node (254065040650406504065040650) .nil .nil) (Tr.node (0) branch4730
    branch9300))) (Tr.node (0) (Tr.node (-372023809523809523809523811) (Tr.node (0) branch6932
    .nil) (Tr.node (0) branch5672 .nil)) (Tr.node (0) (Tr.node (0) branch5436 .nil) (Tr.node (0)
    branch4701 branch8655))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9302 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-110570544007076514816452896) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `891116680590364800891116682`. -/
def branch9303 : Tr ℤ :=
  (Tr.node (891116680590364800891116682) (Tr.node (502558479532163742690058480) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) (Tr.node (0) branch6273 .nil)) (Tr.node
    (0) (Tr.node (239158163265306122448979592) branch6547 .nil) (Tr.node (0) branch4686
    branch9302))) (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node (0) branch7869
    .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node (-244140625000000000000000000)
    branch6668 .nil) (Tr.node (0) branch4703 branch8666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9304 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-80437580437580437580437580) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9305 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-475888324873096446700507614) (Tr.node (-321927888153053715967623252)
    (Tr.node (243664717348927875243664717) branch8237 .nil) (Tr.node (0) branch5760 .nil))
    (Tr.node (0) (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4452 branch9304))) (Tr.node (0)
    (Tr.node (408026113671274961597542243) (Tr.node (-298685782556750298685782556) .nil .nil)
    (Tr.node (0) branch4686 .nil)) (Tr.node (0) (Tr.node (306372549019607843137254902) .nil .nil)
    (Tr.node (0) branch4413 branch8659))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1945692740080262747216427962`. -/
def branch9306 : Tr ℤ :=
  (Tr.node (-1945692740080262747216427962) (Tr.node (2225374490864401342387412635) (Tr.node
    (1439144559394657877740980823) (Tr.node (0) branch8852 branch9295) (Tr.node (0) branch8854
    branch9078)) (Tr.node (0) (Tr.node (-725113499236306253850113504) branch9296 branch9297)
    (Tr.node (0) branch9299 branch9080))) (Tr.node (0) (Tr.node (-904616635988503496117747256)
    (Tr.node (-713932845263530467105442284) branch9081 branch9301) (Tr.node (0) branch9303
    branch9084)) (Tr.node (0) (Tr.node (0) branch9085 branch9086) (Tr.node (0) branch9305
    branch9088))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9307 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-77639751552795031055900621) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9308 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-506756756756756756756756759) (Tr.node (315656565656565656565656566)
    (Tr.node (253036437246963562753036437) branch8240 .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) branch7088 .nil) (Tr.node (0) branch4813 branch9307))) (Tr.node
    (0) (Tr.node (0) (Tr.node (-303030303030303030303030303) branch7666 .nil) (Tr.node (0)
    branch5678 .nil)) (Tr.node (0) (Tr.node (0) branch5380 .nil) (Tr.node (0) branch4584
    branch8662))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9309 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-110375275938189845474613686) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `820059891240446796002351560`. -/
def branch9310 : Tr ℤ :=
  (Tr.node (820059891240446796002351560) (Tr.node (0) (Tr.node (378024193548387096774193548)
    (Tr.node (-175070028011204481792717086) branch7571 .nil) (Tr.node (0) branch6278 .nil))
    (Tr.node (0) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch5297
    branch9309))) (Tr.node (0) (Tr.node (368265993265993265993265994) (Tr.node
    (277777777777777777777777777) branch7877 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6675
    .nil) (Tr.node (0) branch4710 branch8865))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `871851716877227081308713966`. -/
def branch9311 : Tr ℤ :=
  (Tr.node (871851716877227081308713966) (Tr.node (516141141141141141141141143) (Tr.node (0)
    (Tr.node (0) branch8245 .nil) (Tr.node (0) branch6283 .nil)) (Tr.node (0) (Tr.node
    (-262973352033660589060308555) branch7270 .nil) (Tr.node (0) branch5095 branch8762)))
    (Tr.node (0) (Tr.node (473484848484848484848484849) (Tr.node (-208333333333333333333333333)
    branch7672 .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-320512820512820512820512821) .nil .nil) (Tr.node (0) branch4478 branch8666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `640904509952128999748047369`. -/
def branch9312 : Tr ℤ :=
  (Tr.node (640904509952128999748047369) (Tr.node (0) (Tr.node (-377263581488933601609657948)
    (Tr.node (-154320987654320987654320987) branch6512 .nil) (Tr.node (0) branch5265 .nil))
    (Tr.node (0) (Tr.node (-249003984063745019920318725) branch6888 .nil) (Tr.node (0) branch5302
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (262605042016806722689075630) branch7879 .nil)
    .nil) (Tr.node (0) (Tr.node (0) branch6367 .nil) (Tr.node (0) branch4909 branch8869))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9313 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-109986801583809942806863176) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9314 : Tr ℤ :=
  (Tr.node (0) (Tr.node (477430555555555555555555556) (Tr.node (389408099688473520249221183)
    (Tr.node (0) branch8249 .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0) (Tr.node
    (222156398104265402843601896) branch7274 .nil) (Tr.node (0) .nil branch9313))) (Tr.node (0)
    (Tr.node (385802469135802469135802470) (Tr.node (216637781629116117850953206) branch7178
    .nil) (Tr.node (0) branch5883 .nil)) (Tr.node (0) (Tr.node (256147540983606557377049181)
    branch6888 .nil) (Tr.node (0) branch4713 branch8874))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9315 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-111557340473003123605533244) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `918637740183792815371762741`. -/
def branch9316 : Tr ℤ :=
  (Tr.node (918637740183792815371762741) (Tr.node (605620155038759689922480621) (Tr.node
    (347222222222222222222222222) (Tr.node (0) branch7986 .nil) (Tr.node (0) branch6094 .nil))
    (Tr.node (0) (Tr.node (-265957446808510638297872340) branch7277 .nil) (Tr.node (0) branch4808
    branch9315))) (Tr.node (0) (Tr.node (-356957424714434060228452754) (Tr.node
    (-300120048019207683073229291) branch7679 .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (324675324675324675324675324) branch6683 .nil) (Tr.node (0) branch4715 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9317 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2862479009793687834298780458) (Tr.node (0) (Tr.node
    (-867941051459056999223204211) branch8451 branch9308) (Tr.node (0) branch9310 branch9093))
    (Tr.node (0) (Tr.node (-852315177571916981416339572) branch9094 branch9096) (Tr.node (0)
    branch9311 branch8458))) (Tr.node (0) (Tr.node (-1367364203858877379938655744) (Tr.node
    (-1508953943751876082703150376) branch9312 branch9098) (Tr.node (0) branch8873 branch8462))
    (Tr.node (0) (Tr.node (-962875275875383311473969381) branch9314 branch9100) (Tr.node (0)
    branch9316 branch9102))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9318 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325884543761638733705772813) (Tr.node
    (195312500000000000000000000) branch8253 .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0)
    (Tr.node (255102040816326530612244898) .nil .nil) (Tr.node (0) branch5106 .nil))) (Tr.node
    (0) (Tr.node (-358633281168492436098069902) (Tr.node (0) branch7682 .nil) .nil) (Tr.node (0)
    (Tr.node (-297619047619047619047619047) branch6686 .nil) (Tr.node (0) branch4718
    branch8674))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `793650793650793650793650796`. -/
def branch9319 : Tr ℤ :=
  (Tr.node (793650793650793650793650796) (Tr.node (477430555555555555555555556) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) branch6300 .nil) (Tr.node (0) branch6293 .nil))
    (Tr.node (0) (Tr.node (239463601532567049808429119) branch5695 .nil) (Tr.node (0) branch5309
    branch8498))) (Tr.node (0) (Tr.node (443262411347517730496453901) (Tr.node
    (217013888888888888888888888) branch7887 .nil) (Tr.node (0) branch5889 .nil)) (Tr.node (0)
    (Tr.node (269396551724137931034482759) .nil .nil) (Tr.node (0) .nil branch8879))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `675338036449147560258671372`. -/
def branch9320 : Tr ℤ :=
  (Tr.node (675338036449147560258671372) (Tr.node (-491898148148148148148148149) (Tr.node
    (330105633802816901408450704) (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4955 .nil)) (Tr.node (0) (Tr.node (207641196013289036544850498) .nil .nil) (Tr.node (0)
    branch5312 .nil))) (Tr.node (0) (Tr.node (365497076023391812865497076) (Tr.node
    (-284252416145537237066515065) branch6859 .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0)
    (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4609 branch8881))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-720961864829789358091244887`. -/
def branch9321 : Tr ℤ :=
  (Tr.node (-720961864829789358091244887) (Tr.node (-552208835341365461847389559) (Tr.node
    (378787878787878787878787879) (Tr.node (248015873015873015873015873) branch7911 .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) branch6784 .nil) (Tr.node (0) .nil
    branch8932))) (Tr.node (0) (Tr.node (0) (Tr.node (-294985250737463126843657817) branch7687
    .nil) (Tr.node (0) branch5693 .nil)) (Tr.node (0) (Tr.node (-236742424242424242424242424)
    branch5436 .nil) (Tr.node (0) branch4722 branch8750))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9322 : Tr ℤ :=
  (Tr.node (0) (Tr.node (101132686084142394822006472) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-655045351473922902494331068`. -/
def branch9323 : Tr ℤ :=
  (Tr.node (-655045351473922902494331068) (Tr.node (-620039682539682539682539683) (Tr.node
    (-297619047619047619047619047) (Tr.node (0) branch8261 .nil) (Tr.node (0) branch6298 .nil))
    (Tr.node (0) (Tr.node (-257731958762886597938144330) branch7283 .nil) (Tr.node (0) branch5316
    branch9322))) (Tr.node (0) (Tr.node (-424551188743328481319747696) (Tr.node
    (267094017094017094017094017) branch7891 .nil) (Tr.node (0) branch5695 .nil)) (Tr.node (0)
    (Tr.node (-289351851851851851851851851) branch6693 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1163401124338624338624338628`. -/
def branch9324 : Tr ℤ :=
  (Tr.node (-1163401124338624338624338628) (Tr.node (-469924812030075187969924812) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) (Tr.node (0)
    branch5887 .nil)) (Tr.node (0) (Tr.node (219298245614035087719298245) branch6932 .nil)
    (Tr.node (0) branch4966 branch8896))) (Tr.node (0) (Tr.node (-337577160493827160493827161)
    (Tr.node (0) branch6705 .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node
    (-321336760925449871465295630) branch6698 .nil) (Tr.node (0) branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1744904341850134793835577642`. -/
def branch9325 : Tr ℤ :=
  (Tr.node (-1744904341850134793835577642) (Tr.node (-1452649757865787586157316687) (Tr.node (0)
    (Tr.node (1078180114638447971781305116) branch9104 branch9318) (Tr.node (0) branch9319
    branch8677)) (Tr.node (0) (Tr.node (0) branch9320 branch9107) (Tr.node (0) branch9321
    branch9109))) (Tr.node (0) (Tr.node (1748064934685581193335398588) (Tr.node
    (1123841349405259179695269922) branch8885 branch9110) (Tr.node (0) branch9323 branch9113))
    (Tr.node (0) (Tr.node (-963795500770850537672656262) branch8887 branch9115) (Tr.node (0)
    branch9324 branch9117))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9326 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-111831804965332140460747036) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9327 : Tr ℤ :=
  (Tr.node (0) (Tr.node (578703703703703703703703705) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) branch8267 .nil) (Tr.node (0) branch6109 .nil)) (Tr.node (0)
    (Tr.node (-268048606147248034310221587) branch7108 .nil) (Tr.node (0) branch5120
    branch9326))) (Tr.node (0) (Tr.node (334062196307094266277939748) (Tr.node
    (226449275362318840579710144) branch7696 .nil) (Tr.node (0) branch5701 .nil)) (Tr.node (0)
    (Tr.node (272925764192139737991266376) .nil .nil) (Tr.node (0) branch4730 branch8683))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9328 : Tr ℤ :=
  (Tr.node (0) (Tr.node (82671957671957671957671957) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `797896110396110396110396113`. -/
def branch9329 : Tr ℤ :=
  (Tr.node (797896110396110396110396113) (Tr.node (-522019741837509491268033410) (Tr.node
    (-394321766561514195583596215) (Tr.node (231481481481481481481481481) branch8269 .nil)
    (Tr.node (0) branch6307 .nil)) (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0)
    branch5322 branch9328))) (Tr.node (0) (Tr.node (448994252873563218390804598) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch5703 .nil)) (Tr.node (0) (Tr.node
    (292968750000000000000000000) branch6909 .nil) (Tr.node (0) branch4732 branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9330 : Tr ℤ :=
  (Tr.node (0) (Tr.node (567920404876926616057050840) (Tr.node (-341130604288499025341130605)
    (Tr.node (0) branch8083 .nil) .nil) (Tr.node (0) (Tr.node (274122807017543859649122807)
    branch7112 .nil) (Tr.node (0) branch4560 branch9122))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) branch7699 .nil) (Tr.node (0) branch5508 .nil)) (Tr.node (0)
    (Tr.node (-337533753375337533753375338) branch6703 .nil) (Tr.node (0) branch4524
    branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9331 : Tr ℤ :=
  (Tr.node (0) (Tr.node (92489826119126896041435442) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `822961760461760461760461764`. -/
def branch9332 : Tr ℤ :=
  (Tr.node (822961760461760461760461764) (Tr.node (574448529411764705882352942) (Tr.node
    (372023809523809523809523810) (Tr.node (137061403508771929824561403) branch6512 .nil)
    (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-262054507337526205450733753) .nil
    .nil) (Tr.node (0) branch5327 branch9331))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-296384113811499703615886188) branch6563 .nil) (Tr.node (0) branch5705 .nil)) (Tr.node (0)
    (Tr.node (0) branch6705 .nil) (Tr.node (0) branch4735 branch8689))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9333 : Tr ℤ :=
  (Tr.node (0) (Tr.node (651041666666666666666666667) (Tr.node (-334864140834290088021431305)
    (Tr.node (0) branch6504 .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node
    (-195312500000000000000000000) branch7116 .nil) (Tr.node (0) branch5127 branch9071)))
    (Tr.node (0) (Tr.node (-372628726287262872628726288) (Tr.node (292397660818713450292397660)
    branch7703 .nil) .nil) (Tr.node (0) (Tr.node (332446808510638297872340425) branch6707 .nil)
    (Tr.node (0) branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9334 : Tr ℤ :=
  (Tr.node (0) (Tr.node (96749226006191950464396284) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9335 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) (Tr.node
    (-255232261357835630423685553) branch8274 .nil) (Tr.node (0) branch6312 .nil)) (Tr.node (0)
    (Tr.node (236742424242424242424242424) branch7296 .nil) (Tr.node (0) .nil branch9334)))
    (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node (-182748538011695906432748538)
    branch7900 .nil) (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node
    (-314861460957178841309823678) branch6176 .nil) (Tr.node (0) branch4739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-687095825984714873603762495`. -/
def branch9336 : Tr ℤ :=
  (Tr.node (-687095825984714873603762495) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) branch8278 .nil) (Tr.node (0) branch6316 .nil))
    (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132
    .nil))) (Tr.node (0) (Tr.node (409915123456790123456790124) (Tr.node
    (276854928017718715393133997) branch7707 .nil) (Tr.node (0) branch5116 .nil)) (Tr.node (0)
    (Tr.node (282379518072289156626506024) .nil .nil) (Tr.node (0) .nil branch8695))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9337 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-779173079773208696517486004) (Tr.node
    (1050885677736006683375104430) branch8477 branch9327) (Tr.node (0) branch9329 branch9121))
    (Tr.node (0) (Tr.node (-829938613513931118286835168) branch8893 branch9330) (Tr.node (0)
    branch9332 branch9126))) (Tr.node (0) (Tr.node (1835680942942182274502638985) (Tr.node
    (1108452197111344981019166485) branch9127 branch9333) (Tr.node (0) branch9335 branch9130))
    (Tr.node (0) (Tr.node (1314173394710233278427958683) branch9131 branch9133) (Tr.node (0)
    branch9336 branch9135))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9338 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-79113924050632911392405063) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9339 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-494722955145118733509234831) (Tr.node (301932367149758454106280194)
    (Tr.node (228102189781021897810218978) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (192901234567901234567901234) branch6530 .nil) (Tr.node (0) branch5135 branch9338))) (Tr.node
    (0) (Tr.node (0) (Tr.node (289351851851851851851851851) branch7710 .nil) (Tr.node (0)
    branch5711 .nil)) (Tr.node (0) (Tr.node (-326939843068875326939843069) branch6713 .nil)
    (Tr.node (0) branch4744 branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9340 : Tr ℤ :=
  (Tr.node (0) (Tr.node (106157112526539278131634819) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-613010355657414480943892710`. -/
def branch9341 : Tr ℤ :=
  (Tr.node (-613010355657414480943892710) (Tr.node (-607638888888888888888888889) (Tr.node
    (372023809523809523809523810) (Tr.node (189393939393939393939393939) branch8281 .nil)
    (Tr.node (0) branch6319 .nil)) (Tr.node (0) (Tr.node (223214285714285714285714286) .nil .nil)
    (Tr.node (0) branch4749 branch9340))) (Tr.node (0) (Tr.node (379774305555555555555555556)
    (Tr.node (-220458553791887125220458553) branch7908 .nil) (Tr.node (0) branch5713 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4746 branch8905))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9342 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-110938540048812957621477701) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `896672771672771672771672775`. -/
def branch9343 : Tr ℤ :=
  (Tr.node (896672771672771672771672775) (Tr.node (-456204379562043795620437957) (Tr.node (0)
    (Tr.node (241545893719806763285024154) branch8284 .nil) (Tr.node (0) branch6322 .nil))
    (Tr.node (0) (Tr.node (246710526315789473684210526) branch6833 .nil) (Tr.node (0) branch5338
    branch9342))) (Tr.node (0) (Tr.node (414299242424242424242424242) (Tr.node (0) branch7715
    .nil) (Tr.node (0) branch4951 .nil)) (Tr.node (0) (Tr.node (-318066157760814249363867684)
    .nil .nil) (Tr.node (0) branch4749 branch8910))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `670372315592903828197945848`. -/
def branch9344 : Tr ℤ :=
  (Tr.node (670372315592903828197945848) (Tr.node (0) (Tr.node (310945273631840796019900497)
    (Tr.node (-161082474226804123711340206) branch7323 .nil) (Tr.node (0) branch6516 .nil))
    (Tr.node (0) (Tr.node (228937728937728937728937729) .nil .nil) (Tr.node (0) branch5340
    .nil))) (Tr.node (0) (Tr.node (-390450691655510932619366354) (Tr.node
    (-282326369282891022021456804) branch7911 .nil) .nil) (Tr.node (0) (Tr.node
    (297619047619047619047619047) branch6925 .nil) (Tr.node (0) branch4528 branch8912))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9345 : Tr ℤ :=
  (Tr.node (0) (Tr.node (108742931709438886472379295) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9346 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-321502057613168724279835391) (Tr.node
    (-263296471827277514481305950) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (260416666666666666666666667) branch7130 .nil) (Tr.node (0) branch5142 branch9345)))
    (Tr.node (0) (Tr.node (-370220786214324178782983308) .nil (Tr.node (0) branch5717 .nil))
    (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6718 .nil) (Tr.node (0) branch4530
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9347 : Tr ℤ :=
  (Tr.node (0) (Tr.node (97352024922118380062305295) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-592383236268128354459289714`. -/
def branch9348 : Tr ℤ :=
  (Tr.node (-592383236268128354459289714) (Tr.node (591856060606060606060606061) (Tr.node (0)
    (Tr.node (0) branch8290 .nil) (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node
    (-264270613107822410147991543) branch7312 .nil) (Tr.node (0) branch5146 branch9347)))
    (Tr.node (0) (Tr.node (-448028673835125448028673836) (Tr.node (280583613916947250280583613)
    branch7720 .nil) (Tr.node (0) branch5721 .nil)) (Tr.node (0) (Tr.node (0) branch6722 .nil)
    (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9349 : Tr ℤ :=
  (Tr.node (0) (Tr.node (614134542705971277399848831) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) branch7676 .nil) (Tr.node (0) branch5926 .nil)) (Tr.node (0)
    (Tr.node (277777777777777777777777778) branch5695 .nil) (Tr.node (0) branch4945 .nil)))
    (Tr.node (0) (Tr.node (-434027777777777777777777778) (Tr.node (242248062015503875968992248)
    branch7513 .nil) (Tr.node (0) branch4749 .nil)) (Tr.node (0) (Tr.node
    (-362318840579710144927536232) .nil .nil) (Tr.node (0) branch4441 branch8501))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3359281058671630449308664035`. -/
def branch9350 : Tr ℤ :=
  (Tr.node (3359281058671630449308664035) (Tr.node (-1378522453187312651003696869) (Tr.node (0)
    (Tr.node (0) branch8904 branch9339) (Tr.node (0) branch9341 branch9139)) (Tr.node (0)
    (Tr.node (-717145219024918273038573795) branch8908 branch9141) (Tr.node (0) branch9343
    branch8496))) (Tr.node (0) (Tr.node (1674345998977821854114419819) (Tr.node
    (1084978795368049754014666300) branch9344 branch9346) (Tr.node (0) branch8915 branch9143))
    (Tr.node (0) (Tr.node (-796559934647088014377205098) branch9144 branch9146) (Tr.node (0)
    branch9348 branch9349))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9351 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-111931945377210655921199910) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9352 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-558035714285714285714285716) (Tr.node (353107344632768361581920904)
    (Tr.node (-186011904761904761904761904) branch5120 .nil) (Tr.node (0) branch6134 .nil))
    (Tr.node (0) (Tr.node (-268817204301075268817204301) .nil .nil) (Tr.node (0) branch5149
    branch9351))) (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node
    (-302846759539672925499697153) branch7724 .nil) (Tr.node (0) branch5725 .nil)) (Tr.node (0)
    (Tr.node (0) branch6726 .nil) (Tr.node (0) .nil branch8707))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1018931878306878306878306882`. -/
def branch9353 : Tr ℤ :=
  (Tr.node (-1018931878306878306878306882) (Tr.node (477430555555555555555555556) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0)
    branch6332 .nil)) (Tr.node (0) (Tr.node (-257025359835503769705277587) branch7316 .nil)
    (Tr.node (0) branch5346 branch8495))) (Tr.node (0) (Tr.node (-422093584177520501688374337)
    .nil (Tr.node (0) branch5727 .nil)) (Tr.node (0) (Tr.node (-234962406015037593984962406)
    branch6934 .nil) (Tr.node (0) branch4757 branch8829))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-642020236214549010757541566`. -/
def branch9354 : Tr ℤ :=
  (Tr.node (-642020236214549010757541566) (Tr.node (567574786324786324786324787) (Tr.node
    (360576923076923076923076923) (Tr.node (0) branch8509 .nil) (Tr.node (0) branch6334 .nil))
    (Tr.node (0) (Tr.node (229779411764705882352941176) branch7318 .nil) (Tr.node (0) branch4675
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (250000000000000000000000000) branch7920 .nil)
    (Tr.node (0) branch5930 .nil)) (Tr.node (0) (Tr.node (303398058252427184466019417) branch6936
    .nil) (Tr.node (0) branch4949 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9355 : Tr ℤ :=
  (Tr.node (0) (Tr.node (83333333333333333333333333) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-560144692797754022243818165`. -/
def branch9356 : Tr ℤ :=
  (Tr.node (-560144692797754022243818165) (Tr.node (-578703703703703703703703705) (Tr.node
    (390625000000000000000000000) (Tr.node (-257864878803506962351727694) branch7335 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch7320 .nil) (Tr.node (0) .nil branch9355))) (Tr.node (0)
    (Tr.node (473484848484848484848484849) (Tr.node (247279920870425321463897131) .nil .nil)
    (Tr.node (0) branch5730 .nil)) (Tr.node (0) (Tr.node (-320239111870196413321947054)
    branch6730 .nil) (Tr.node (0) branch4759 branch8711))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `736868212197159565580618213`. -/
def branch9357 : Tr ℤ :=
  (Tr.node (736868212197159565580618213) (Tr.node (536941580756013745704467355) (Tr.node (0)
    (Tr.node (226449275362318840579710144) branch8513 .nil) (Tr.node (0) branch6337 .nil))
    (Tr.node (0) (Tr.node (236742424242424242424242424) branch7523 .nil) (Tr.node (0) branch5351
    .nil))) (Tr.node (0) (Tr.node (343946540880503144654088051) (Tr.node (0) branch7922 .nil)
    (Tr.node (0) branch5935 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466) .nil .nil)
    (Tr.node (0) branch4953 branch8924))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9358 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-110741971207087486157253599) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9359 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-402792696025778732545649839) (Tr.node
    (191717791411042944785276073) branch8298 .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (216262975778546712802768166) branch6504 .nil) (Tr.node (0) branch5354 branch9358)))
    (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node (284090909090909090909090909)
    branch4759 .nil) .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6734 .nil)
    (Tr.node (0) branch4762 branch8416))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9360 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-72004608294930875576036866) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-587861212861212861212861215`. -/
def branch9361 : Tr ℤ :=
  (Tr.node (-587861212861212861212861215) (Tr.node (471536351165980795610425242) (Tr.node (0)
    (Tr.node (241545893719806763285024154) branch8300 .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch7323 .nil) (Tr.node (0) branch4959 branch9360))) (Tr.node
    (0) (Tr.node (0) (Tr.node (-288850375505488157134604274) branch7925 .nil) (Tr.node (0)
    branch5938 .nil)) (Tr.node (0) (Tr.node (-307629204265791632485643970) branch6174 .nil)
    (Tr.node (0) branch4764 branch8928))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9362 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-484496124031007751937984498) (Tr.node (347222222222222222222222222)
    (Tr.node (216450216450216450216450216) branch8303 .nil) (Tr.node (0) branch4938 .nil))
    (Tr.node (0) (Tr.node (-209263392857142857142857143) branch7326 .nil) (Tr.node (0) .nil
    branch8720))) (Tr.node (0) (Tr.node (403746770025839793281653747) (Tr.node
    (-204248366013071895424836601) branch5760 .nil) (Tr.node (0) branch5736 .nil)) (Tr.node (0)
    (Tr.node (-324675324675324675324675324) branch6738 .nil) (Tr.node (0) branch4766
    branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9363 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1603328977330415971161924407) (Tr.node (-903828629966023902925538645)
    (Tr.node (-860393737968108677490828523) branch8922 branch9352) (Tr.node (0) branch9353
    branch9150)) (Tr.node (0) (Tr.node (-1665143872060904224646914711) branch9354 branch9152)
    (Tr.node (0) branch9356 branch9155))) (Tr.node (0) (Tr.node (1866497508503813625607674303)
    (Tr.node (-764412945433679085991685678) branch9357 branch8926) (Tr.node (0) branch9359
    branch9157)) (Tr.node (0) (Tr.node (1419372102597191231966024739) branch9361 branch9159)
    (Tr.node (0) branch9362 branch9161))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9364 : Tr ℤ :=
  (Tr.node (0) (Tr.node (97656250000000000000000000) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9365 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-492125984251968503937007876) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) (Tr.node (0) branch6147 .nil)) (Tr.node
    (0) (Tr.node (0) branch7329 .nil) (Tr.node (0) branch5157 branch9364))) (Tr.node (0) (Tr.node
    (337009803921568627450980393) (Tr.node (0) branch7736 .nil) (Tr.node (0) branch4878 .nil))
    (Tr.node (0) (Tr.node (-326370757180156657963446475) branch6741 .nil) (Tr.node (0) branch4642
    branch8718))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9366 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-480433263452131376659678547) (Tr.node (378787878787878787878787878)
    (Tr.node (0) branch8524 .nil) (Tr.node (0) branch6343 .nil)) (Tr.node (0) (Tr.node
    (-249833444370419720186542305) branch5695 .nil) .nil)) (Tr.node (0) (Tr.node
    (425170068027210884353741497) (Tr.node (213310580204778156996587030) branch7933 .nil)
    (Tr.node (0) branch4566 .nil)) (Tr.node (0) (Tr.node (284090909090909090909090909) branch6949
    .nil) (Tr.node (0) branch4963 branch8748))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9367 : Tr ℤ :=
  (Tr.node (0) (Tr.node (401549508692365835222978083) (Tr.node (-338753387533875338753387534)
    (Tr.node (-265251989389920424403183023) .nil .nil) (Tr.node (0) branch6151 .nil)) (Tr.node
    (0) (Tr.node (0) branch7147 .nil) (Tr.node (0) branch5162 branch9163))) (Tr.node (0) (Tr.node
    (-395275297619047619047619048) (Tr.node (-306936771025168815224063842) .nil .nil) (Tr.node
    (0) branch5741 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6744 .nil)
    (Tr.node (0) branch4566 branch8722))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-623988979880699625922555861`. -/
def branch9368 : Tr ℤ :=
  (Tr.node (-623988979880699625922555861) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch8308 .nil)
    (Tr.node (0) branch6159 .nil)) (Tr.node (0) (Tr.node (0) branch7335 .nil) (Tr.node (0)
    branch5362 branch9176))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (245821042281219272369714847) branch7739 .nil) (Tr.node (0) branch5743 .nil)) (Tr.node (0)
    (Tr.node (317258883248730964467005076) branch6425 .nil) (Tr.node (0) branch4773 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `611772486772486772486772488`. -/
def branch9369 : Tr ℤ :=
  (Tr.node (611772486772486772486772488) (Tr.node (526094276094276094276094276) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) branch4905 .nil) (Tr.node (0) branch6542 .nil))
    (Tr.node (0) (Tr.node (0) branch7534 .nil) (Tr.node (0) branch5364 .nil))) (Tr.node (0)
    (Tr.node (416666666666666666666666667) (Tr.node (234741784037558685446009389) .nil .nil)
    (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node (-297383029341792228390166534)
    branch6953 .nil) (Tr.node (0) branch4968 branch8938))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9370 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-332573166096541239072595971) (Tr.node
    (-171703296703296703296703296) branch7962 .nil) (Tr.node (0) branch6153 .nil)) (Tr.node (0)
    (Tr.node (-269978401727861771058315335) branch6833 .nil) (Tr.node (0) .nil branch8816)))
    (Tr.node (0) (Tr.node (344094094094094094094094095) (Tr.node (-248015873015873015873015873)
    branch6998 .nil) .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6748 .nil)
    (Tr.node (0) branch4589 branch8724))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9371 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-110497237569060773480662983) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1067157186948853615520282190`. -/
def branch9372 : Tr ℤ :=
  (Tr.node (-1067157186948853615520282190) (Tr.node (-534188034188034188034188035) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node
    (0) (Tr.node (-186011904761904761904761905) branch7338 .nil) (Tr.node (0) branch4885
    branch9371))) (Tr.node (0) (Tr.node (0) (Tr.node (-204248366013071895424836601) branch7077
    .nil) (Tr.node (0) branch5746 .nil)) (Tr.node (0) (Tr.node (-313283208020050125313283208)
    .nil .nil) (Tr.node (0) branch4776 branch8941))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9373 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-573485208036703053314348997) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) branch7172 .nil) (Tr.node (0) branch6156 .nil)) (Tr.node (0)
    (Tr.node (282805429864253393665158371) branch5760 .nil) (Tr.node (0) branch4597 .nil)))
    (Tr.node (0) (Tr.node (-482253086419753086419753086) (Tr.node (303030303030303030303030303)
    branch6504 .nil) (Tr.node (0) branch5557 .nil)) (Tr.node (0) (Tr.node
    (-350795135640785781103835360) branch5648 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-660811072396438250096786685`. -/
def branch9374 : Tr ℤ :=
  (Tr.node (-660811072396438250096786685) (Tr.node (574945887445887445887445888) (Tr.node
    (320512820512820512820512821) (Tr.node (0) branch8311 .nil) (Tr.node (0) branch6049 .nil))
    (Tr.node (0) (Tr.node (-252525252525252525252525252) .nil .nil) (Tr.node (0) branch5367
    .nil))) (Tr.node (0) (Tr.node (-406787540678754067875406788) (Tr.node (0) branch7939 .nil)
    (Tr.node (0) branch5705 .nil)) (Tr.node (0) (Tr.node (0) branch6957 .nil) (Tr.node (0)
    branch4971 branch8943))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9375 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-69444444444444444444444444) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-583980637172126533828661492`. -/
def branch9376 : Tr ℤ :=
  (Tr.node (-583980637172126533828661492) (Tr.node (432027649769585253456221200) (Tr.node
    (303819444444444444444444445) (Tr.node (215331610680447889750215331) branch6547 .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) branch7341 .nil) (Tr.node (0) branch5164
    branch9375))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) branch7581
    .nil) (Tr.node (0) branch5288 .nil)) (Tr.node (0) (Tr.node (301932367149758454106280193) .nil
    .nil) (Tr.node (0) branch4779 branch8728))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9377 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2111006414856133697591135584) (Tr.node (0) (Tr.node
    (1079164304610733182161753593) branch8933 branch9365) (Tr.node (0) branch8934 branch8721))
    (Tr.node (0) (Tr.node (1144749500012657907394749502) branch9366 branch9367) (Tr.node (0)
    branch9368 branch9166))) (Tr.node (0) (Tr.node (-1204089254758553321215511166) (Tr.node
    (1086905088241436925647451966) branch9369 branch9370) (Tr.node (0) branch9372 branch9373))
    (Tr.node (0) (Tr.node (0) branch9374 branch9170) (Tr.node (0) branch9376 branch9172))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9378 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-111086425238835814263497000) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9379 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-462962962962962962962962964) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) branch8319 .nil) .nil) (Tr.node (0) (Tr.node
    (-262421273617914625612316305) branch6583 .nil) (Tr.node (0) .nil branch9378))) (Tr.node (0)
    (Tr.node (-441250630358043368633383763) (Tr.node (222419928825622775800711743) branch7753
    .nil) (Tr.node (0) branch5754 .nil)) (Tr.node (0) (Tr.node (-229779411764705882352941176)
    branch5921 .nil) (Tr.node (0) branch4536 branch8733))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-523324322450960005545158386`. -/
def branch9380 : Tr ℤ :=
  (Tr.node (-523324322450960005545158386) (Tr.node (-491898148148148148148148149) (Tr.node
    (-376128385155466399197592779) (Tr.node (0) branch7544 .nil) (Tr.node (0) branch6356 .nil))
    (Tr.node (0) (Tr.node (217013888888888888888888889) branch7547 .nil) (Tr.node (0) branch5375
    .nil))) (Tr.node (0) (Tr.node (-393612235717498875393612236) (Tr.node
    (-283286118980169971671388101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch5436 .nil) (Tr.node (0) branch4981 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9381 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-86266390614216701173222912) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9382 : Tr ℤ :=
  (Tr.node (0) (Tr.node (488281250000000000000000002) (Tr.node (0) (Tr.node
    (219876868953386103781882145) branch7676 .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch7158 .nil) (Tr.node (0) branch5175 branch9381)))
    (Tr.node (0) (Tr.node (0) (Tr.node (228937728937728937728937728) branch7757 .nil) (Tr.node
    (0) branch5195 .nil)) (Tr.node (0) (Tr.node (307881773399014778325123153) .nil .nil) (Tr.node
    (0) branch4586 branch8735))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9383 : Tr ℤ :=
  (Tr.node (0) (Tr.node (83001328021248339973439575) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `841187169312169312169312173`. -/
def branch9384 : Tr ℤ :=
  (Tr.node (841187169312169312169312173) (Tr.node (0) (Tr.node (334224598930481283422459893)
    (Tr.node (-202922077922077922077922077) branch8321 .nil) (Tr.node (0) branch6358 .nil))
    (Tr.node (0) (Tr.node (0) branch6176 .nil) (Tr.node (0) branch5378 branch9383))) (Tr.node (0)
    (Tr.node (-413359788359788359788359789) (Tr.node (277777777777777777777777777) .nil .nil)
    (Tr.node (0) branch5757 .nil)) (Tr.node (0) (Tr.node (-315391084945332211942809084)
    branch6759 .nil) (Tr.node (0) .nil branch8955))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9385 : Tr ℤ :=
  (Tr.node (0) (Tr.node (100644122383252818035426731) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `769600769600769600769600772`. -/
def branch9386 : Tr ℤ :=
  (Tr.node (769600769600769600769600772) (Tr.node (572344322344322344322344323) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-253893026404874746106973595) branch5760 .nil) (Tr.node (0) branch5380
    branch9385))) (Tr.node (0) (Tr.node (378787878787878787878787879) (Tr.node (0) branch7949
    .nil) (Tr.node (0) branch5964 .nil)) (Tr.node (0) (Tr.node (-307125307125307125307125307)
    branch6970 .nil) (Tr.node (0) .nil branch8957))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9387 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-111482720178372352285395763) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `958382324123064863805604550`. -/
def branch9388 : Tr ℤ :=
  (Tr.node (958382324123064863805604550) (Tr.node (-616776315789473684210526317) (Tr.node
    (-323714391416944136145024047) (Tr.node (194704049844236760124610591) branch7676 .nil)
    (Tr.node (0) branch6170 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4703 branch9387)))
    (Tr.node (0) (Tr.node (-355297157622739018087855298) (Tr.node (289351851851851851851851851)
    branch7762 .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch6159 .nil)
    (Tr.node (0) .nil branch8739))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9389 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1934331817560934279363258406) (Tr.node (-2197496647059220921533248851)
    (Tr.node (-845686152703696563345686155) branch8948 branch9174) (Tr.node (0) branch9175
    branch9177)) (Tr.node (0) (Tr.node (0) branch8952 branch9179) (Tr.node (0) branch9379
    branch9182))) (Tr.node (0) (Tr.node (-1287092384012370173218213625) (Tr.node
    (1065244927715902948101090522) branch9380 branch9382) (Tr.node (0) branch9384 branch9183))
    (Tr.node (0) (Tr.node (-952092406534964542887576281) branch9386 branch9186) (Tr.node (0)
    branch9388 branch9189))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9390 : Tr ℤ :=
  (Tr.node (0) (Tr.node (93109869646182495344506517) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9391 : Tr ℤ :=
  (Tr.node (0) (Tr.node (620039682539682539682539684) (Tr.node (-328083989501312335958005250)
    .nil (Tr.node (0) branch6174 .nil)) (Tr.node (0) (Tr.node (-267665952890792291220556745) .nil
    .nil) (Tr.node (0) branch5182 branch9390))) (Tr.node (0) (Tr.node
    (-361689814814814814814814816) (Tr.node (-301750150875075437537718768) branch4759 .nil)
    (Tr.node (0) branch5764 .nil)) (Tr.node (0) (Tr.node (-284090909090909090909090909)
    branch6765 .nil) (Tr.node (0) branch4789 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9392 : Tr ℤ :=
  (Tr.node (0) (Tr.node (107204116638078902229845626) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9393 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-519652305366591080876795164) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) branch8326 .nil) (Tr.node (0) branch5741 .nil))
    (Tr.node (0) (Tr.node (245098039215686274509803922) .nil .nil) (Tr.node (0) .nil
    branch9392))) (Tr.node (0) (Tr.node (364583333333333333333333334) (Tr.node
    (-205592105263157894736842105) branch7956 .nil) (Tr.node (0) branch4796 .nil)) (Tr.node (0)
    (Tr.node (-310173697270471464019851117) branch6563 .nil) (Tr.node (0) branch4642
    branch8963))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-624268524614146733962402167`. -/
def branch9394 : Tr ℤ :=
  (Tr.node (-624268524614146733962402167) (Tr.node (0) (Tr.node (347222222222222222222222222)
    (Tr.node (-171703296703296703296703296) branch8553 .nil) (Tr.node (0) branch6364 .nil))
    (Tr.node (0) (Tr.node (241312741312741312741312741) branch6504 .nil) .nil)) (Tr.node (0)
    (Tr.node (379774305555555555555555556) (Tr.node (237416904083570750237416904) branch7958
    .nil) .nil) (Tr.node (0) (Tr.node (301932367149758454106280193) branch6978 .nil) (Tr.node (0)
    branch4675 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `862721880867042157364738013`. -/
def branch9395 : Tr ℤ :=
  (Tr.node (862721880867042157364738013) (Tr.node (426136363636363636363636365) (Tr.node
    (355113636363636363636363636) (Tr.node (-257069408740359897172236503) branch8329 .nil)
    (Tr.node (0) branch6367 .nil)) (Tr.node (0) (Tr.node (-217013888888888888888888888)
    branch7356 .nil) .nil)) (Tr.node (0) (Tr.node (469219219219219219219219220) (Tr.node
    (270562770562770562770562770) branch6788 .nil) .nil) (Tr.node (0) (Tr.node
    (294348508634222919937205652) branch6769 .nil) (Tr.node (0) .nil branch8748))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9396 : Tr ℤ :=
  (Tr.node (0) (Tr.node (84118438761776581426648721) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9397 : Tr ℤ :=
  (Tr.node (0) (Tr.node (600961538461538461538461539) (Tr.node (357142857142857142857142857)
    (Tr.node (-263574064312071692145492883) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch7172 .nil) (Tr.node (0) branch5190 branch9396)))
    (Tr.node (0) (Tr.node (0) (Tr.node (286368843069873997709049255) branch7772 .nil) .nil)
    (Tr.node (0) (Tr.node (318336162988115449915110357) branch6771 .nil) (Tr.node (0) branch4764
    branch8750))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9398 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-110595001105950011059500110) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-678301399455245609091762940`. -/
def branch9399 : Tr ℤ :=
  (Tr.node (-678301399455245609091762940) (Tr.node (623532863849765258215962442) (Tr.node
    (-400213447171824973319103522) (Tr.node (191131498470948012232415902) branch8333 .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-258799171842650103519668737) .nil
    .nil) (Tr.node (0) branch4584 branch9398))) (Tr.node (0) (Tr.node
    (-428291727851199216837983358) (Tr.node (256147540983606557377049180) branch6833 .nil)
    (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node (0) branch6773 .nil) (Tr.node (0)
    branch4538 branch8967))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1201326884920634920634920639`. -/
def branch9400 : Tr ℤ :=
  (Tr.node (-1201326884920634920634920639) (Tr.node (571378340365682137834036570) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) branch8338 .nil) (Tr.node (0) branch6375 .nil))
    (Tr.node (0) (Tr.node (-264643613267466478475652788) .nil .nil) (Tr.node (0) branch5192
    branch9176))) (Tr.node (0) (Tr.node (-353107344632768361581920904) (Tr.node
    (-186011904761904761904761904) branch7776 .nil) (Tr.node (0) branch5770 .nil)) (Tr.node (0)
    (Tr.node (294811320754716981132075471) .nil .nil) (Tr.node (0) branch4798 branch8755))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2400518815275666747116889934`. -/
def branch9401 : Tr ℤ :=
  (Tr.node (-2400518815275666747116889934) (Tr.node (0) (Tr.node (-856261409472060187533580899)
    (Tr.node (-743939739155050159834848833) branch8962 branch9391) (Tr.node (0) branch9393
    branch9194)) (Tr.node (0) (Tr.node (1120472029189134452292347034) branch9394 branch9195)
    (Tr.node (0) branch9395 branch9198))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1099390679982785245943140683) branch9199 branch9397) (Tr.node (0) branch9399 branch9200))
    (Tr.node (0) (Tr.node (1350528340600968407042732646) branch8970 branch9202) (Tr.node (0)
    branch9400 branch8562))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9402 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-111982082866741321388577827) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9403 : Tr ℤ :=
  (Tr.node (0) (Tr.node (561683006535947712418300655) (Tr.node (354308390022675736961451247)
    (Tr.node (242954324586977648202137998) branch7586 .nil) (Tr.node (0) branch6187 .nil))
    (Tr.node (0) (Tr.node (224014336917562724014336917) branch7181 .nil) (Tr.node (0) .nil
    branch9402))) (Tr.node (0) (Tr.node (-366666666666666666666666667) (Tr.node
    (-197784810126582278481012658) branch7779 .nil) (Tr.node (0) branch5773 .nil)) (Tr.node (0)
    (Tr.node (-329815303430079155672823219) branch6779 .nil) (Tr.node (0) branch4801
    branch8758))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9404 : Tr ℤ :=
  (Tr.node (0) (Tr.node (82781456953642384105960264) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-647643709084387050488745407`. -/
def branch9405 : Tr ℤ :=
  (Tr.node (-647643709084387050488745407) (Tr.node (598659003831417624521072798) (Tr.node
    (-396825396825396825396825397) (Tr.node (244140625000000000000000000) branch8342 .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) branch7364 .nil) (Tr.node (0) .nil
    branch9404))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch6949 .nil) (Tr.node (0) branch5775
    .nil)) (Tr.node (0) (Tr.node (0) branch5958 .nil) (Tr.node (0) branch4803 branch8973))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `800028344671201814058956919`. -/
def branch9406 : Tr ℤ :=
  (Tr.node (800028344671201814058956919) (Tr.node (-492831541218637992831541219) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) branch8345 .nil) (Tr.node (0) branch5130 .nil))
    (Tr.node (0) (Tr.node (232919254658385093167701863) branch6190 .nil) .nil)) (Tr.node (0)
    (Tr.node (368265993265993265993265994) (Tr.node (214776632302405498281786941) branch7768
    .nil) .nil) (Tr.node (0) (Tr.node (-231481481481481481481481482) .nil .nil) (Tr.node (0)
    branch5000 branch8975))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9407 : Tr ℤ :=
  (Tr.node (0) (Tr.node (107526881720430107526881720) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-922481261022927689594356264`. -/
def branch9408 : Tr ℤ :=
  (Tr.node (-922481261022927689594356264) (Tr.node (-527033730158730158730158731) (Tr.node
    (365497076023391812865497076) (Tr.node (0) branch8350 .nil) (Tr.node (0) branch6075 .nil))
    (Tr.node (0) (Tr.node (-195312500000000000000000000) branch7372 .nil) (Tr.node (0) branch5399
    branch9407))) (Tr.node (0) (Tr.node (-413711583924349881796690308) (Tr.node
    (-289184499710815500289184499) branch6563 .nil) (Tr.node (0) branch5990 .nil)) (Tr.node (0)
    (Tr.node (307881773399014778325123152) branch6995 .nil) (Tr.node (0) branch4810 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9409 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-80128205128205128205128205) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-799803125384520733357942663`. -/
def branch9410 : Tr ℤ :=
  (Tr.node (-799803125384520733357942663) (Tr.node (-487012987012987012987012988) (Tr.node
    (296409214092140921409214092) (Tr.node (248015873015873015873015873) branch8353 .nil)
    (Tr.node (0) branch6196 .nil)) (Tr.node (0) (Tr.node (0) branch7375 .nil) (Tr.node (0)
    branch4878 branch9409))) (Tr.node (0) (Tr.node (-420026881720430107526881720) (Tr.node
    (-300300300300300300300300300) .nil .nil) (Tr.node (0) branch5297 .nil)) (Tr.node (0)
    (Tr.node (270562770562770562770562770) branch6791 .nil) (Tr.node (0) branch4813
    branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9411 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2720625958538722782547328809) (Tr.node (-1111546853929651700712586870)
    (Tr.node (0) branch8565 branch9403) (Tr.node (0) branch9405 branch9206)) (Tr.node (0)
    (Tr.node (1324807408620456866070901161) branch9406 branch9207) (Tr.node (0) branch8977
    branch9209))) (Tr.node (0) (Tr.node (1994914510323576806891177896) (Tr.node
    (-672785720940902709757837271) branch8979 branch9210) (Tr.node (0) branch8982 branch9211))
    (Tr.node (0) (Tr.node (1428489265512073361868628027) branch9408 branch8767) (Tr.node (0)
    branch9410 branch9214))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3610277636332943991035608273`. -/
def branch9412 : Tr ℤ :=
  (Tr.node (3610277636332943991035608273) (Tr.node (-4042647057575864168121915664) (Tr.node
    (-3180814152359188861638917323) (Tr.node (3993240328685275382773729139) branch9226
    branch9240) (Tr.node (0) branch9255 branch9267)) (Tr.node (0) (Tr.node
    (-2746302949347888456825659113) branch9279 branch9294) (Tr.node (0) branch9306 branch9317)))
    (Tr.node (0) (Tr.node (-3582126385997769333556370784) (Tr.node
    (-2442100744961055259832206452) branch9325 branch9337) (Tr.node (0) branch9350 branch9363))
    (Tr.node (0) (Tr.node (0) branch9377 branch9389) (Tr.node (0) branch9401 branch9411))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `700477262977262977262977265`. -/
def branch9413 : Tr ℤ :=
  (Tr.node (700477262977262977262977265) (Tr.node (-461154513888888888888888889) (Tr.node
    (347222222222222222222222222) (Tr.node (0) branch8357 .nil) (Tr.node (0) branch4413 .nil))
    (Tr.node (0) (Tr.node (234962406015037593984962406) branch7379 .nil) (Tr.node (0) branch4474
    branch8602))) (Tr.node (0) (Tr.node (405844155844155844155844156) (Tr.node
    (-279017857142857142857142857) branch7795 .nil) (Tr.node (0) branch5784 .nil)) (Tr.node (0)
    (Tr.node (292740046838407494145199063) .nil .nil) (Tr.node (0) branch4817 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9414 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-109265734265734265734265734) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `746693121693121693121693124`. -/
def branch9415 : Tr ℤ :=
  (Tr.node (746693121693121693121693124) (Tr.node (528381642512077294685990339) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) (Tr.node (0)
    branch5362 .nil)) (Tr.node (0) (Tr.node (239158163265306122448979592) branch5325 .nil)
    (Tr.node (0) branch5209 branch9414))) (Tr.node (0) (Tr.node (-396286231884057971014492754)
    (Tr.node (0) branch7797 .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0) (Tr.node
    (250000000000000000000000000) .nil .nil) (Tr.node (0) branch4642 branch8631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9416 : Tr ℤ :=
  (Tr.node (0) (Tr.node (399436090225563909774436092) (Tr.node (307665260196905766526019692)
    (Tr.node (0) branch6512 .nil) .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424)
    branch6425 .nil) (Tr.node (0) branch5013 branch8989))) (Tr.node (0) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch7581 .nil) (Tr.node (0) branch4560 .nil)) (Tr.node (0)
    (Tr.node (-334821428571428571428571429) branch6325 .nil) (Tr.node (0) branch4408
    branch8581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868331128747795414462081131`. -/
def branch9417 : Tr ℤ :=
  (Tr.node (868331128747795414462081131) (Tr.node (562050359712230215827338132) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) branch8159 .nil)
    (Tr.node (0) branch6203 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) .nil
    .nil) (Tr.node (0) branch5212 branch9221))) (Tr.node (0) (Tr.node
    (405092592592592592592592593) (Tr.node (-294811320754716981132075471) branch4966 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch6569 .nil) (Tr.node (0) branch4626 branch8774))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9418 : Tr ℤ :=
  (Tr.node (0) (Tr.node (81645983017635532331809274) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-499338624338624338624338627`. -/
def branch9419 : Tr ℤ :=
  (Tr.node (-499338624338624338624338627) (Tr.node (-462029569892473118279569893) (Tr.node
    (-279017857142857142857142857) (Tr.node (231481481481481481481481481) branch6547 .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) branch6622 .nil) (Tr.node (0) branch5214
    branch9418))) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) branch7800
    .nil) (Tr.node (0) branch5244 .nil)) (Tr.node (0) (Tr.node (0) branch5449 .nil) (Tr.node (0)
    .nil branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9420 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-567825814536340852130325815) (Tr.node (311609686609686609686609687)
    (Tr.node (251509054325955734406438631) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (0) branch7008 .nil) (Tr.node (0) branch5018 branch8995))) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0)
    branch5338 .nil)) (Tr.node (0) (Tr.node (-349813432835820895522388060) branch5856 .nil)
    (Tr.node (0) branch4413 branch8362))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9421 : Tr ℤ :=
  (Tr.node (0) (Tr.node (100401606425702811244979919) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `785580435878054925673973295`. -/
def branch9422 : Tr ℤ :=
  (Tr.node (785580435878054925673973295) (Tr.node (0) (Tr.node (-384221311475409836065573770)
    (Tr.node (-177556818181818181818181818) branch8166 .nil) (Tr.node (0) branch4528 .nil))
    (Tr.node (0) (Tr.node (0) branch7196 .nil) (Tr.node (0) branch5216 branch9421))) (Tr.node (0)
    (Tr.node (-405092592592592592592592593) (Tr.node (262054507337526205450733752) branch5501
    .nil) .nil) (Tr.node (0) (Tr.node (304136253041362530413625304) branch6800 .nil) (Tr.node (0)
    branch4820 branch8779))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `769144463340891912320483751`. -/
def branch9423 : Tr ℤ :=
  (Tr.node (769144463340891912320483751) (Tr.node (434027777777777777777777780) (Tr.node
    (-319809941520467836257309942) (Tr.node (0) branch6499 .nil) (Tr.node (0) branch6209 .nil))
    (Tr.node (0) (Tr.node (-241312741312741312741312741) branch6217 .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (-368923611111111111111111112) (Tr.node
    (-297619047619047619047619047) branch7586 .nil) (Tr.node (0) branch5611 .nil)) (Tr.node (0)
    (Tr.node (267094017094017094017094017) branch6597 .nil) (Tr.node (0) .nil branch8457))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9424 : Tr ℤ :=
  (Tr.node (0) (Tr.node (94553706505295007564296520) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9425 : Tr ℤ :=
  (Tr.node (0) (Tr.node (684087737659166230594802026) (Tr.node (-372023809523809523809523809)
    (Tr.node (-172176308539944903581267217) branch7986 .nil) (Tr.node (0) branch5157 .nil))
    (Tr.node (0) (Tr.node (-289351851851851851851851852) .nil .nil) (Tr.node (0) branch4823
    branch9001))) (Tr.node (0) (Tr.node (491352201257861635220125786) (Tr.node
    (308641975308641975308641975) branch6848 .nil) (Tr.node (0) branch5411 branch9424)) (Tr.node
    (0) .nil (Tr.node (0) branch4417 branch8365))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1582654884129615710651322083`. -/
def branch9426 : Tr ℤ :=
  (Tr.node (-1582654884129615710651322083) (Tr.node (0) (Tr.node (-778883859477720271188762154)
    (Tr.node (-1305527998236331569664903002) branch9413 branch9217) (Tr.node (0) branch9219
    branch8988)) (Tr.node (0) (Tr.node (-679793905534037112984481410) branch9415 branch9416)
    (Tr.node (0) branch9417 branch8992))) (Tr.node (0) (Tr.node (1711177222218411826682978953)
    (Tr.node (-777147481799737438835183198) branch9419 branch9223) (Tr.node (0) branch9225
    branch9420)) (Tr.node (0) (Tr.node (1309269332843894247403019339) branch9422 branch8999)
    (Tr.node (0) branch9423 branch9425))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9427 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-108695652173913043478260869) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9428 : Tr ℤ :=
  (Tr.node (0) (Tr.node (424382716049382716049382717) (Tr.node (368731563421828908554572271)
    (Tr.node (-245098039215686274509803921) .nil .nil) (Tr.node (0) branch6402 .nil)) (Tr.node
    (0) (Tr.node (-186011904761904761904761905) branch7392 .nil) (Tr.node (0) .nil branch9427)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-198412698412698412698412698) branch7806 .nil) (Tr.node
    (0) branch5796 .nil)) (Tr.node (0) (Tr.node (-294811320754716981132075471) branch6805 .nil)
    (Tr.node (0) branch4826 branch8640))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `914254590725178960473078125`. -/
def branch9429 : Tr ℤ :=
  (Tr.node (914254590725178960473078125) (Tr.node (550474254742547425474254743) (Tr.node
    (339305103148751357220412595) .nil (Tr.node (0) branch6217 .nil)) (Tr.node (0) (Tr.node
    (228658536585365853658536585) branch7206 .nil) (Tr.node (0) branch5221 branch9233))) (Tr.node
    (0) (Tr.node (-345130522088353413654618475) (Tr.node (0) branch7167 .nil) (Tr.node (0)
    branch4867 .nil)) (Tr.node (0) (Tr.node (-318877551020408163265306122) branch6604 .nil)
    (Tr.node (0) branch4478 branch8592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9430 : Tr ℤ :=
  (Tr.node (0) (Tr.node (105485232067510548523206751) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9431 : Tr ℤ :=
  (Tr.node (0) (Tr.node (676406926406926406926406928) (Tr.node (-368265993265993265993265994)
    (Tr.node (-275330396475770925110132158) branch5607 .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7014 .nil) (Tr.node (0) .nil branch9009))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-320512820512820512820512820) branch7395 .nil) (Tr.node (0) branch5420
    branch9430)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch5682 .nil) (Tr.node
    (0) branch4425 branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-516557197591680350301039957`. -/
def branch9432 : Tr ℤ :=
  (Tr.node (-516557197591680350301039957) (Tr.node (0) (Tr.node (-375000000000000000000000000)
    (Tr.node (-173611111111111111111111111) branch5120 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5223
    branch9178))) (Tr.node (0) (Tr.node (-392025089605734767025089606) (Tr.node
    (-204248366013071895424836601) branch7811 .nil) (Tr.node (0) branch5801 .nil)) (Tr.node (0)
    (Tr.node (0) branch6810 .nil) (Tr.node (0) branch4532 branch8787))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9433 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-109841827768014059753954305) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-908358134920634920634920638`. -/
def branch9434 : Tr ℤ :=
  (Tr.node (-908358134920634920634920638) (Tr.node (-502558479532163742690058480) (Tr.node (0)
    (Tr.node (219298245614035087719298245) branch8178 .nil) (Tr.node (0) branch6220 .nil))
    (Tr.node (0) (Tr.node (231481481481481481481481482) branch6817 .nil) (Tr.node (0) branch5228
    branch9433))) (Tr.node (0) (Tr.node (-409644194756554307116104870) (Tr.node
    (-198412698412698412698412698) branch6176 .nil) (Tr.node (0) branch5805 .nil)) (Tr.node (0)
    (Tr.node (-306372549019607843137254902) .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9435 : Tr ℤ :=
  (Tr.node (0) (Tr.node (599371693121693121693121696) (Tr.node (-361689814814814814814814815)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5808 .nil)) (Tr.node (0)
    (Tr.node (0) branch6156 .nil) (Tr.node (0) branch4834 branch9016))) (Tr.node (0) (Tr.node
    (-440705128205128205128205129) (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4878
    branch9218)) (Tr.node (0) (Tr.node (-363372093023255813953488372) branch6410 .nil) (Tr.node
    (0) branch4429 branch8375))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9436 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1212583069462288960503662339) (Tr.node (1405342959447623384505437840)
    (Tr.node (-750139236981342244500139240) branch9428 branch9228) (Tr.node (0) branch9230
    branch9006)) (Tr.node (0) (Tr.node (0) branch9231 branch9232) (Tr.node (0) branch9429
    branch9431))) (Tr.node (0) (Tr.node (-1016681218832206030990468372) (Tr.node (0) branch9432
    branch9237) (Tr.node (0) branch9238 branch9014)) (Tr.node (0) (Tr.node
    (1319443630235731456525376813) branch9434 branch8792) (Tr.node (0) branch9239 branch9435))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-615755772005772005772005773`. -/
def branch9437 : Tr ℤ :=
  (Tr.node (-615755772005772005772005773) (Tr.node (556865828092243186582809224) (Tr.node (0)
    (Tr.node (0) branch7679 .nil) (Tr.node (0) branch5221 .nil)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000) branch7217 .nil) (Tr.node (0) .nil branch9269))) (Tr.node (0)
    (Tr.node (-303819444444444444444444445) (Tr.node (-284738041002277904328018223) branch7821
    .nil) (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (301204819277108433734939759)
    branch5449 .nil) (Tr.node (0) branch4837 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-627988909238909238909238912`. -/
def branch9438 : Tr ℤ :=
  (Tr.node (-627988909238909238909238912) (Tr.node (-455097087378640776699029128) (Tr.node
    (-315656565656565656565656566) (Tr.node (-198412698412698412698412698) branch8186 .nil)
    (Tr.node (0) branch6229 .nil)) (Tr.node (0) (Tr.node (0) branch7219 .nil) (Tr.node (0)
    branch5234 branch9247))) (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node
    (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5626 .nil)) (Tr.node (0) (Tr.node
    (277366863905325443786982249) branch6614 .nil) (Tr.node (0) branch4651 branch8796))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9439 : Tr ℤ :=
  (Tr.node (0) (Tr.node (105574324324324324324324324) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9440 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (348883572567783094098883573) (Tr.node
    (205930807248764415156507413) branch7110 .nil) .nil) (Tr.node (0) (Tr.node
    (238549618320610687022900763) branch7026 .nil) (Tr.node (0) branch4840 branch8644))) (Tr.node
    (0) (Tr.node (389739229024943310657596373) (Tr.node (308641975308641975308641975) branch5903
    .nil) (Tr.node (0) .nil branch9439)) (Tr.node (0) (Tr.node (356125356125356125356125356)
    branch6418 .nil) (Tr.node (0) branch4438 branch8381))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9441 : Tr ℤ :=
  (Tr.node (0) (Tr.node (82290980908492429229756418) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `776898844333054859370648845`. -/
def branch9442 : Tr ℤ :=
  (Tr.node (776898844333054859370648845) (Tr.node (-498188405797101449275362321) (Tr.node
    (367647058823529411764705883) (Tr.node (231910946196660482374768089) branch8193 .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) branch7223 .nil) (Tr.node (0) branch4867
    branch9441))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 .nil)) (Tr.node (0)
    (Tr.node (254065040650406504065040650) branch6824 .nil) (Tr.node (0) branch4492
    branch8802))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9443 : Tr ℤ :=
  (Tr.node (0) (Tr.node (548245614035087719298245614) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) branch8195 .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch6606 .nil) (Tr.node (0) .nil branch9252)))
    (Tr.node (0) (Tr.node (-351482617586912065439672803) (Tr.node (223613595706618962432915921)
    branch7607 .nil) (Tr.node (0) branch5630 .nil)) (Tr.node (0) (Tr.node
    (297619047619047619047619047) branch6622 .nil) (Tr.node (0) .nil branch8611))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9444 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-108225108225108225108225108) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9445 : Tr ℤ :=
  (Tr.node (0) (Tr.node (639942190868116794042719971) (Tr.node (-373931623931623931623931625)
    (Tr.node (-277161862527716186252771618) branch8011 .nil) (Tr.node (0) branch5822 .nil))
    (Tr.node (0) (Tr.node (0) branch6827 .nil) (Tr.node (0) branch4848 branch9031))) (Tr.node (0)
    (Tr.node (505952380952380952380952381) (Tr.node (201612903225806451612903226) .nil .nil)
    (Tr.node (0) branch5212 branch9444)) (Tr.node (0) (Tr.node (340909090909090909090909091)
    branch6425 .nil) (Tr.node (0) branch4445 branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1811017600057725361544861163`. -/
def branch9446 : Tr ℤ :=
  (Tr.node (-1811017600057725361544861163) (Tr.node (2200485020372553859211032502) (Tr.node
    (1488058801017232833649270064) (Tr.node (1076649958228905597326649959) branch8794 branch9242)
    (Tr.node (0) branch9244 branch9022)) (Tr.node (0) (Tr.node (1084327770183033340928077776)
    branch9437 branch9246) (Tr.node (0) branch9438 branch9440))) (Tr.node (0) (Tr.node
    (1720136156575630497627140096) (Tr.node (1053968570415938836991468574) branch9249 branch9026)
    (Tr.node (0) branch9250 branch9251)) (Tr.node (0) (Tr.node (-786078882875415803661715558)
    branch9442 branch9029) (Tr.node (0) branch9443 branch9445))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-491152745251105906843611763`. -/
def branch9447 : Tr ℤ :=
  (Tr.node (-491152745251105906843611763) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) branch8389 .nil) (Tr.node (0) branch6243 .nil)) (Tr.node (0)
    (Tr.node (224820143884892086330935252) branch7416 .nil) (Tr.node (0) branch5244 branch8556)))
    (Tr.node (0) (Tr.node (-385802469135802469135802470) (Tr.node (-280898876404494382022471910)
    branch7061 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6618 .nil) (Tr.node (0) branch4851
    branch8806))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9448 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-109553023663453111305872042) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9449 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-482253086419753086419753087) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) branch8395 .nil) (Tr.node (0) branch5536 .nil))
    (Tr.node (0) (Tr.node (237341772151898734177215190) branch7230 .nil) (Tr.node (0) .nil
    branch9448))) (Tr.node (0) (Tr.node (-402854511970534069981583794) (Tr.node
    (-178062678062678062678062678) branch7832 .nil) (Tr.node (0) branch4813 .nil)) (Tr.node (0)
    (Tr.node (264830508474576271186440678) branch6833 .nil) (Tr.node (0) branch4854
    branch8809))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `804673721340388007054673725`. -/
def branch9450 : Tr ℤ :=
  (Tr.node (804673721340388007054673725) (Tr.node (578703703703703703703703705) (Tr.node
    (-318413391557496360989810773) .nil (Tr.node (0) branch6237 .nil)) (Tr.node (0) (Tr.node
    (218531468531468531468531469) branch7232 .nil) (Tr.node (0) branch5249 branch9259))) (Tr.node
    (0) (Tr.node (-347222222222222222222222223) (Tr.node (-234962406015037593984962406)
    branch6367 .nil) .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch5856 .nil)
    (Tr.node (0) branch4662 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9451 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-67421790722761596548004314) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9452 : Tr ℤ :=
  (Tr.node (0) (Tr.node (575396825396825396825396827) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) branch7581 .nil) (Tr.node (0) branch5037 .nil)) (Tr.node (0)
    (Tr.node (274122807017543859649122807) branch6325 .nil) (Tr.node (0) branch4856 branch9040)))
    (Tr.node (0) (Tr.node (-430764411027568922305764411) (Tr.node (-224014336917562724014336917)
    branch7422 .nil) (Tr.node (0) branch4834 branch9451)) (Tr.node (0) (Tr.node
    (-359195402298850574712643678) .nil .nil) (Tr.node (0) branch4450 branch8397))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-834986772486772486772486775`. -/
def branch9453 : Tr ℤ :=
  (Tr.node (-834986772486772486772486775) (Tr.node (-473484848484848484848484849) (Tr.node
    (343406593406593406593406593) (Tr.node (216262975778546712802768166) branch7635 .nil)
    (Tr.node (0) branch6240 .nil)) (Tr.node (0) (Tr.node (0) branch7424 .nil) (Tr.node (0)
    branch5066 branch8806))) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-283446712018140589569160997) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-299520766773162939297124601) branch6838 .nil) (Tr.node (0) branch4651 branch8813))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `923520923520923520923520926`. -/
def branch9454 : Tr ℤ :=
  (Tr.node (923520923520923520923520926) (Tr.node (-446428571428571428571428573) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) branch8201 .nil) (Tr.node (0) branch5244 .nil))
    (Tr.node (0) (Tr.node (-259695290858725761772853186) branch7234 .nil) (Tr.node (0) branch5252
    branch9262))) (Tr.node (0) (Tr.node (375859106529209621993127148) (Tr.node
    (-200320512820512820512820512) branch7618 .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4664 branch8816))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9455 : Tr ℤ :=
  (Tr.node (0) (Tr.node (661375661375661375661375663) (Tr.node (-362769485903814262023217248)
    (Tr.node (-210437710437710437710437710) branch6383 .nil) (Tr.node (0) branch6040 .nil))
    (Tr.node (0) (Tr.node (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859
    .nil))) (Tr.node (0) (Tr.node (-492680180180180180180180181) (Tr.node
    (277777777777777777777777777) branch7426 .nil) (Tr.node (0) branch5278 branch8991)) (Tr.node
    (0) (Tr.node (326655052264808362369337979) branch6046 .nil) (Tr.node (0) .nil branch8401))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-781625781625781625781625784`. -/
def branch9456 : Tr ℤ :=
  (Tr.node (-781625781625781625781625784) (Tr.node (0) (Tr.node (282622739018087855297157623)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) branch6046 .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7622 .nil) (Tr.node (0) branch5642
    .nil)) (Tr.node (0) (Tr.node (-324394463667820069204152249) branch6597 .nil) (Tr.node (0)
    branch4668 branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9457 : Tr ℤ :=
  (Tr.node (0) (Tr.node (103648424543946932006633499) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9458 : Tr ℤ :=
  (Tr.node (0) (Tr.node (715540047436599160737091774) (Tr.node (-377806563039723661485319517)
    (Tr.node (0) branch7839 .nil) (Tr.node (0) branch5832 .nil)) (Tr.node (0) (Tr.node
    (274122807017543859649122807) branch6843 .nil) (Tr.node (0) branch4528 branch8515))) (Tr.node
    (0) (Tr.node (-444121447028423772609819122) (Tr.node (-243506493506493506493506493) .nil
    .nil) (Tr.node (0) branch5449 branch9457)) (Tr.node (0) (Tr.node
    (-301932367149758454106280193) branch6438 .nil) (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9459 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2577667870688946105173175257) (Tr.node (-886447310158984981715432136)
    (Tr.node (-1364019314780005569479253694) branch9447 branch9257) (Tr.node (0) branch8808
    branch9036)) (Tr.node (0) (Tr.node (-832021959058299910430236247) branch9449 branch9038)
    (Tr.node (0) branch9450 branch9452))) (Tr.node (0) (Tr.node (-1298465694084846527940347249)
    (Tr.node (-756768815979342295131768818) branch9453 branch9261) (Tr.node (0) branch9454
    branch9455)) (Tr.node (0) (Tr.node (0) branch9265 branch9045) (Tr.node (0) branch9456
    branch9458))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9460 : Tr ℤ :=
  (Tr.node (0) (Tr.node (106112054329371816638370118) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9461 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-449346405228758169934640524) (Tr.node (0) (Tr.node
    (-244379276637341153470185728) branch8407 .nil) (Tr.node (0) branch6441 .nil)) (Tr.node (0)
    (Tr.node (-244458930899608865710560626) branch5477 .nil) (Tr.node (0) branch5252
    branch9460))) (Tr.node (0) (Tr.node (-380765883376849434290687555) (Tr.node
    (209380234505862646566164154) .nil .nil) (Tr.node (0) branch4623 .nil)) (Tr.node (0) (Tr.node
    (-211148648648648648648648649) .nil .nil) (Tr.node (0) branch4865 branch8822))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9462 : Tr ℤ :=
  (Tr.node (0) (Tr.node (81967213114754098360655737) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-539825539825539825539825542`. -/
def branch9463 : Tr ℤ :=
  (Tr.node (-539825539825539825539825542) (Tr.node (542534722222222222222222223) (Tr.node
    (-378787878787878787878787879) (Tr.node (-248262164846077457795431976) branch8410 .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) branch6784 .nil) (Tr.node (0) branch5261
    branch9462))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) branch6949
    .nil) (Tr.node (0) branch5837 .nil)) (Tr.node (0) (Tr.node (289351851851851851851851852)
    branch6848 .nil) (Tr.node (0) branch4867 branch8826))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9464 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-452898550724637681159420290) (Tr.node (337108953613807982740021575)
    (Tr.node (224014336917562724014336917) branch8211 .nil) (Tr.node (0) branch6251 .nil))
    (Tr.node (0) (Tr.node (0) branch7244 .nil) (Tr.node (0) .nil branch9178))) (Tr.node (0)
    (Tr.node (400641025641025641025641026) (Tr.node (221238938053097345132743362) branch7629
    .nil) (Tr.node (0) branch5648 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047)
    branch6637 .nil) (Tr.node (0) branch4672 branch8829))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9465 : Tr ℤ :=
  (Tr.node (0) (Tr.node (106564364876385336743393009) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9466 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-542534722222222222222222222) (Tr.node (-372763419483101391650099403)
    (Tr.node (0) branch7283 .nil) (Tr.node (0) branch5130 .nil)) (Tr.node (0) (Tr.node
    (205592105263157894736842106) branch7434 .nil) (Tr.node (0) branch4528 branch9465))) (Tr.node
    (0) (Tr.node (-388888888888888888888888889) (Tr.node (-281848928974069898534385569)
    branch7847 .nil) (Tr.node (0) branch5841 .nil)) (Tr.node (0) (Tr.node (0) branch6851 .nil)
    (Tr.node (0) branch4870 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9467 : Tr ℤ :=
  (Tr.node (0) (Tr.node (91374269005847953216374269) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `811622958362088796871405570`. -/
def branch9468 : Tr ℤ :=
  (Tr.node (811622958362088796871405570) (Tr.node (454695767195767195767195768) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch6256 .nil)) (Tr.node (0) (Tr.node (-252355316285329744279946164) branch5695 .nil)
    (Tr.node (0) branch5265 branch9467))) (Tr.node (0) (Tr.node (-372023809523809523809523810)
    (Tr.node (0) branch6817 .nil) (Tr.node (0) branch5844 .nil)) (Tr.node (0) (Tr.node
    (-304878048780487804878048780) branch6470 .nil) (Tr.node (0) branch4874 branch8834))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-579868097473731276548177960`. -/
def branch9469 : Tr ℤ :=
  (Tr.node (-579868097473731276548177960) (Tr.node (-610853909465020576131687243) (Tr.node
    (300068587105624142661179699) (Tr.node (193798449612403100775193798) branch8216 .nil) .nil)
    (Tr.node (0) (Tr.node (-263713080168776371308016878) .nil .nil) (Tr.node (0) branch5068
    branch8735))) (Tr.node (0) (Tr.node (-350407747196738022426095821) (Tr.node
    (-224014336917562724014336917) branch7637 .nil) (Tr.node (0) branch5653 .nil)) (Tr.node (0)
    (Tr.node (0) branch6642 .nil) (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9470 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1381703190619043811162500404) (Tr.node (1339844996487938044866418938)
    (Tr.node (-714418320934611661428704037) branch9461 branch9268) (Tr.node (0) branch9270
    branch9050)) (Tr.node (0) (Tr.node (1150814747305975376150814751) branch9463 branch9271)
    (Tr.node (0) branch9464 branch9054))) (Tr.node (0) (Tr.node (1718705509421910052620740973)
    (Tr.node (1055655044141886247149405048) branch9466 branch9274) (Tr.node (0) branch9276
    branch9057)) (Tr.node (0) (Tr.node (1339275001213049458663493755) branch9468 branch9059)
    (Tr.node (0) branch9469 branch9062))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9471 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-67861020629750271444082519) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-588785649761259517357078336`. -/
def branch9472 : Tr ℤ :=
  (Tr.node (-588785649761259517357078336) (Tr.node (424382716049382716049382717) (Tr.node
    (-369822485207100591715976331) (Tr.node (0) branch8422 .nil) (Tr.node (0) branch6453 .nil))
    (Tr.node (0) (Tr.node (0) branch7440 .nil) (Tr.node (0) branch5269 branch9471))) (Tr.node (0)
    (Tr.node (-408496732026143790849673202) (Tr.node (245098039215686274509803921) .nil .nil)
    (Tr.node (0) branch5392 .nil)) (Tr.node (0) (Tr.node (-295275590551181102362204725)
    branch6859 .nil) (Tr.node (0) branch4878 branch8839))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9473 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-556835637480798771121351768) (Tr.node (337577160493827160493827161)
    (Tr.node (-270855904658721560130010834) branch6547 .nil) (Tr.node (0) branch6060 .nil))
    (Tr.node (0) (Tr.node (-244140625000000000000000000) branch7063 .nil) (Tr.node (0) branch4528
    .nil))) (Tr.node (0) (Tr.node (-421626984126984126984126985) .nil (Tr.node (0) branch5461
    .nil)) (Tr.node (0) (Tr.node (289351851851851851851851852) branch5265 .nil) (Tr.node (0) .nil
    branch8424))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `735247055811571940604198672`. -/
def branch9474 : Tr ℤ :=
  (Tr.node (735247055811571940604198672) (Tr.node (563959660297239915074309979) (Tr.node
    (352443609022556390977443609) (Tr.node (-162760416666666666666666666) .nil .nil) (Tr.node (0)
    branch4895 .nil)) (Tr.node (0) (Tr.node (240384615384615384615384615) .nil .nil) (Tr.node (0)
    branch4867 branch8583))) (Tr.node (0) (Tr.node (-401744719926538108356290175) (Tr.node
    (-285714285714285714285714285) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch6861 .nil)
    (Tr.node (0) branch4880 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `826719576719576719576719578`. -/
def branch9475 : Tr ℤ :=
  (Tr.node (826719576719576719576719578) (Tr.node (-461822660098522167487684731) (Tr.node
    (339673913043478260869565217) (Tr.node (235404896421845574387947269) branch6524 .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) branch6817 .nil) (Tr.node (0) branch5275
    branch9285))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) branch6949
    .nil) (Tr.node (0) branch5660 .nil)) (Tr.node (0) (Tr.node (-319420783645655877342419080)
    branch5449 .nil) (Tr.node (0) branch4686 branch8638))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9476 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-789734753550543024227234754) (Tr.node (-369198312236286919831223629)
    (Tr.node (0) branch8040 .nil) .nil) (Tr.node (0) (Tr.node (271739130434782608695652174)
    branch6470 .nil) (Tr.node (0) branch4882 branch9067))) (Tr.node (0) (Tr.node
    (389739229024943310657596373) (Tr.node (-231481481481481481481481481) branch7444 .nil)
    (Tr.node (0) branch5464 branch8699)) (Tr.node (0) (Tr.node (-330687830687830687830687830)
    branch5157 .nil) (Tr.node (0) branch4480 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-690559858481545228533180342`. -/
def branch9477 : Tr ℤ :=
  (Tr.node (-690559858481545228533180342) (Tr.node (554078014184397163120567377) (Tr.node
    (-401498929336188436830835118) (Tr.node (0) branch8225 .nil) (Tr.node (0) branch5244 .nil))
    (Tr.node (0) (Tr.node (0) branch7253 .nil) (Tr.node (0) branch5278 branch8602))) (Tr.node (0)
    (Tr.node (459558823529411764705882353) (Tr.node (283446712018140589569160997) branch7648
    .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node (-288018433179723502304147465)
    .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9478 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-587139617751862649821833497) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) branch7586 .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (-217013888888888888888888889) branch6049 .nil) (Tr.node (0) branch4885
    branch9069))) (Tr.node (0) (Tr.node (461497890295358649789029536) (Tr.node
    (238095238095238095238095238) branch7448 .nil) (Tr.node (0) branch4955 branch8900)) (Tr.node
    (0) (Tr.node (322164948453608247422680413) .nil .nil) (Tr.node (0) branch4485 branch8430))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9479 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-108365843086259211096662332) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9480 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-552829274203320004846722405) (Tr.node (-289351851851851851851851853)
    (Tr.node (231481481481481481481481481) branch7859 .nil) .nil) (Tr.node (0) (Tr.node
    (291375291375291375291375291) branch5449 .nil) (Tr.node (0) branch4609 branch9073))) (Tr.node
    (0) (Tr.node (0) (Tr.node (-243190661478599221789883268) branch7451 .nil) (Tr.node (0)
    branch5471 branch9479)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch5930 .nil)
    (Tr.node (0) .nil branch8435))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9481 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1576312292263949131540429719) (Tr.node (-879336092910298295149839999)
    (Tr.node (1048809813886568272533184817) branch9472 branch9281) (Tr.node (0) branch9283
    branch9473)) (Tr.node (0) (Tr.node (0) branch9474 branch9066) (Tr.node (0) branch9475
    branch9476))) (Tr.node (0) (Tr.node (0) (Tr.node (1073349013316118579276474016) branch9287
    branch9289) (Tr.node (0) branch9477 branch9478)) (Tr.node (0) (Tr.node
    (-938491086441607906560610905) branch9291 branch9072) (Tr.node (0) branch9293 branch9480))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9482 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-108648413733159495871360278) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-579365079365079365079365081`. -/
def branch9483 : Tr ℤ :=
  (Tr.node (-579365079365079365079365081) (Tr.node (523915187376725838264299803) (Tr.node
    (-274122807017543859649122807) (Tr.node (183553597650513950073421439) branch8438 .nil)
    (Tr.node (0) branch6466 .nil)) (Tr.node (0) (Tr.node (-195312500000000000000000000) .nil
    .nil) (Tr.node (0) branch5474 branch9482))) (Tr.node (0) (Tr.node
    (-382764654418197725284339458) (Tr.node (-279955207166853303471444568) branch6817 .nil)
    (Tr.node (0) branch5859 .nil)) (Tr.node (0) (Tr.node (0) branch6869 .nil) (Tr.node (0)
    branch4891 branch8851))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9484 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-93984962406015037593984962) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-853725749559082892416225751`. -/
def branch9485 : Tr ℤ :=
  (Tr.node (-853725749559082892416225751) (Tr.node (-483473980309423347398030944) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) branch8441 .nil) (Tr.node (0) branch6267 .nil))
    (Tr.node (0) (Tr.node (208333333333333333333333333) branch6383 .nil) (Tr.node (0) .nil
    branch9484))) (Tr.node (0) (Tr.node (-399543378995433789954337899) (Tr.node
    (-186011904761904761904761904) branch7864 .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0)
    (Tr.node (279017857142857142857142857) .nil .nil) (Tr.node (0) branch4438 branch8855))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-636144609358895073180787468`. -/
def branch9486 : Tr ℤ :=
  (Tr.node (-636144609358895073180787468) (Tr.node (0) (Tr.node (297619047619047619047619048)
    (Tr.node (192604006163328197226502311) .nil .nil) (Tr.node (0) branch6270 .nil)) (Tr.node (0)
    (Tr.node (252016129032258064516129032) branch6998 .nil) (Tr.node (0) branch5288 branch9298)))
    (Tr.node (0) (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (-263713080168776371308016877) branch6665 .nil) (Tr.node (0) branch4415
    branch8652))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9487 : Tr ℤ :=
  (Tr.node (0) (Tr.node (80906148867313915857605177) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9488 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-612124282337048294495103008) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5865 .nil)) (Tr.node (0) (Tr.node
    (250668449197860962566844920) branch7079 .nil) (Tr.node (0) branch4895 branch9079))) (Tr.node
    (0) (Tr.node (0) (Tr.node (0) branch7458 .nil) (Tr.node (0) branch5482 branch9487)) (Tr.node
    (0) (Tr.node (-357142857142857142857142857) branch6470 .nil) (Tr.node (0) branch4448
    branch8443))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9489 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-688932980599647266313932982) (Tr.node (-360082304526748971193415638)
    (Tr.node (257731958762886597938144329) branch8055 .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch6425 .nil) (Tr.node (0) branch4897 branch9083))) (Tr.node
    (0) (Tr.node (0) (Tr.node (263713080168776371308016877) branch7462 .nil) (Tr.node (0) .nil
    branch9262)) (Tr.node (0) (Tr.node (-351782363977485928705440900) branch6174 .nil) (Tr.node
    (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9490 : Tr ℤ :=
  (Tr.node (0) (Tr.node (96006144393241167434715821) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `671192956349206349206349209`. -/
def branch9491 : Tr ℤ :=
  (Tr.node (671192956349206349206349209) (Tr.node (-588037634408602150537634408) (Tr.node
    (337230215827338129496402878) (Tr.node (0) branch6396 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-253036437246963562753036437) branch7265 .nil) (Tr.node (0) branch5292
    branch9490))) (Tr.node (0) (Tr.node (-408496732026143790849673204) (Tr.node (0) branch6614
    .nil) (Tr.node (0) branch5869 .nil)) (Tr.node (0) (Tr.node (-284090909090909090909090909)
    branch6878 .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9492 : Tr ℤ :=
  (Tr.node (0) (Tr.node (90187590187590187590187590) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9493 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (400641025641025641025641026) (Tr.node
    (207986688851913477537437603) branch7872 .nil) (Tr.node (0) branch5872 .nil)) (Tr.node (0)
    (Tr.node (-290697674418604651162790697) .nil .nil) (Tr.node (0) branch4900 branch9087)))
    (Tr.node (0) (Tr.node (486111111111111111111111112) (Tr.node (221631205673758865248226950)
    branch7466 .nil) (Tr.node (0) .nil branch9492)) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) branch6473 .nil) (Tr.node (0) branch4497 branch8448))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1929201378560065956616520414`. -/
def branch9494 : Tr ℤ :=
  (Tr.node (-1929201378560065956616520414) (Tr.node (2071901420724664535983939566) (Tr.node
    (1439144559394657877740980823) (Tr.node (0) branch9483 branch9295) (Tr.node (0) branch8854
    branch9078)) (Tr.node (0) (Tr.node (-802273993063466747677273997) branch9485 branch9297)
    (Tr.node (0) branch9486 branch9488))) (Tr.node (0) (Tr.node (-982937437993516027446068058)
    (Tr.node (-713932845263530467105442284) branch9081 branch9301) (Tr.node (0) branch9303
    branch9489)) (Tr.node (0) (Tr.node (0) branch9491 branch9086) (Tr.node (0) branch9305
    branch9493))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9495 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-108837614279494993469743143) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-746114417989417989417989421`. -/
def branch9496 : Tr ℤ :=
  (Tr.node (-746114417989417989417989421) (Tr.node (520833333333333333333333334) (Tr.node
    (370919881305637982195845697) .nil (Tr.node (0) branch6476 .nil)) (Tr.node (0) (Tr.node
    (231481481481481481481481482) .nil .nil) (Tr.node (0) branch5295 branch9495))) (Tr.node (0)
    (Tr.node (352254428341384863123993559) (Tr.node (0) branch7875 .nil) (Tr.node (0) branch4938
    .nil)) (Tr.node (0) (Tr.node (-296208530805687203791469194) .nil .nil) (Tr.node (0)
    branch4829 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9497 : Tr ℤ :=
  (Tr.node (0) (Tr.node (620039682539682539682539684) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) branch8061 .nil) (Tr.node (0) branch6070 .nil))
    (Tr.node (0) (Tr.node (-281954887218045112781954887) branch6779 .nil) (Tr.node (0) .nil
    branch9092))) (Tr.node (0) (Tr.node (-407769869513641755634638199) (Tr.node
    (-205592105263157894736842105) .nil .nil) (Tr.node (0) branch5223 .nil)) (Tr.node (0)
    (Tr.node (328947368421052631578947369) branch6478 .nil) (Tr.node (0) branch4501
    branch8454))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9498 : Tr ℤ :=
  (Tr.node (0) (Tr.node (82182774490466798159105851) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-645077475434618291761148905`. -/
def branch9499 : Tr ℤ :=
  (Tr.node (-645077475434618291761148905) (Tr.node (0) (Tr.node (-289351851851851851851851852)
    (Tr.node (-249750249750249750249750249) branch6504 .nil) (Tr.node (0) branch6280 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4445 branch9498))) (Tr.node (0) (Tr.node
    (-391604010025062656641604010) (Tr.node (-286368843069873997709049255) .nil .nil) (Tr.node
    (0) branch4724 .nil)) (Tr.node (0) (Tr.node (-303889789303079416531604538) branch6882 .nil)
    (Tr.node (0) branch4905 branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `871851716877227081308713966`. -/
def branch9500 : Tr ℤ :=
  (Tr.node (871851716877227081308713966) (Tr.node (516141141141141141141141143) (Tr.node (0)
    (Tr.node (0) branch8245 .nil) (Tr.node (0) branch6283 .nil)) (Tr.node (0) (Tr.node
    (-262973352033660589060308555) branch7270 .nil) (Tr.node (0) branch5095 branch8762)))
    (Tr.node (0) (Tr.node (394570707070707070707070708) (Tr.node (-208333333333333333333333333)
    branch7672 .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-320512820512820512820512821) .nil .nil) (Tr.node (0) branch4478 branch8666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9501 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-528617773143320588576063029) (Tr.node (-371077184054283290924512298)
    (Tr.node (-217013888888888888888888888) branch8064 .nil) (Tr.node (0) branch5880 .nil))
    (Tr.node (0) (Tr.node (-239463601532567049808429118) branch6885 .nil) (Tr.node (0) branch4907
    .nil))) (Tr.node (0) (Tr.node (500235404896421845574387948) (Tr.node
    (297619047619047619047619047) .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-359884836852207293666026872) branch5682 .nil) (Tr.node (0) .nil branch8457))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9502 : Tr ℤ :=
  (Tr.node (0) (Tr.node (90975254730713245997088791) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `640904509952128999748047369`. -/
def branch9503 : Tr ℤ :=
  (Tr.node (640904509952128999748047369) (Tr.node (0) (Tr.node (-377263581488933601609657948)
    (Tr.node (-154320987654320987654320987) branch6512 .nil) (Tr.node (0) branch5265 .nil))
    (Tr.node (0) (Tr.node (-249003984063745019920318725) branch6888 .nil) (Tr.node (0) branch5302
    branch9502))) (Tr.node (0) (Tr.node (0) (Tr.node (262605042016806722689075630) branch7879
    .nil) .nil) (Tr.node (0) (Tr.node (0) branch6367 .nil) (Tr.node (0) branch4909 branch8869))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9504 : Tr ℤ :=
  (Tr.node (0) (Tr.node (525210084033613445378151262) (Tr.node (360438292964244521337946944)
    (Tr.node (-264550264550264550264550264) .nil .nil) (Tr.node (0) branch6090 .nil)) (Tr.node
    (0) (Tr.node (-208333333333333333333333333) branch5436 .nil) (Tr.node (0) branch5098
    branch9097))) (Tr.node (0) (Tr.node (353652263374485596707818931) (Tr.node (0) branch7568
    .nil) (Tr.node (0) branch5682 .nil)) (Tr.node (0) (Tr.node (-334224598930481283422459893)
    branch6679 .nil) (Tr.node (0) branch4505 branch8668))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `930059523809523809523809525`. -/
def branch9505 : Tr ℤ :=
  (Tr.node (930059523809523809523809525) (Tr.node (537367724867724867724867726) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) branch7077 .nil) (Tr.node (0) branch6288 .nil))
    (Tr.node (0) (Tr.node (0) branch7272 .nil) (Tr.node (0) branch5304 .nil))) (Tr.node (0)
    (Tr.node (462962962962962962962962963) (Tr.node (-212585034013605442176870748) branch7676
    .nil) (Tr.node (0) branch5684 .nil)) (Tr.node (0) (Tr.node (-316188870151770657672849915)
    branch6174 .nil) (Tr.node (0) .nil branch8872))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9506 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-107712193020249892287806979) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9507 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713365243004418262150220915) (Tr.node (317028985507246376811594204)
    (Tr.node (205254515599343185550082101) branch7341 .nil) (Tr.node (0) branch5640 .nil))
    (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-419719169719169719169719171) (Tr.node (307125307125307125307125307) branch7473 .nil)
    (Tr.node (0) branch5493 branch9506)) (Tr.node (0) (Tr.node (0) branch6482 .nil) (Tr.node (0)
    branch4406 branch8461))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9508 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-71022727272727272727272727) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9509 : Tr ℤ :=
  (Tr.node (0) (Tr.node (664555352055352055352055354) (Tr.node (0) (Tr.node
    (262054507337526205450733752) branch7277 .nil) .nil) (Tr.node (0) (Tr.node
    (267094017094017094017094017) branch6891 .nil) (Tr.node (0) branch4867 branch9101))) (Tr.node
    (0) (Tr.node (409226190476190476190476192) (Tr.node (0) branch6476 .nil) (Tr.node (0)
    branch4959 branch9508)) (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil)
    (Tr.node (0) branch4335 branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9510 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2783564868379546420157366317) (Tr.node (0) (Tr.node
    (-867941051459056999223204211) branch9496 branch9308) (Tr.node (0) branch9310 branch9497))
    (Tr.node (0) (Tr.node (-928534689767038932635851767) branch9499 branch9096) (Tr.node (0)
    branch9500 branch9501))) (Tr.node (0) (Tr.node (-1260799838982492043195262735) (Tr.node
    (-1446949975497907828734896408) branch9503 branch9504) (Tr.node (0) branch9505 branch9507))
    (Tr.node (0) (Tr.node (-962875275875383311473969381) branch9314 branch9100) (Tr.node (0)
    branch9316 branch9509))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-568004979769685652038593216`. -/
def branch9511 : Tr ℤ :=
  (Tr.node (-568004979769685652038593216) (Tr.node (-448467058056099151989562949) (Tr.node
    (304878048780487804878048780) (Tr.node (-244259892525647288715192965) branch5120 .nil)
    (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch7477 .nil) (Tr.node (0)
    branch4584 branch9145))) (Tr.node (0) (Tr.node (-351914414414414414414414415) (Tr.node
    (-279173646007816862088218872) .nil .nil) (Tr.node (0) branch5887 .nil)) (Tr.node (0)
    (Tr.node (-293197810789679437060203284) branch6894 .nil) (Tr.node (0) branch4914
    branch8744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9512 : Tr ℤ :=
  (Tr.node (0) (Tr.node (95565749235474006116207951) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `675338036449147560258671372`. -/
def branch9513 : Tr ℤ :=
  (Tr.node (675338036449147560258671372) (Tr.node (-491898148148148148148148149) (Tr.node
    (330105633802816901408450704) (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4955 .nil)) (Tr.node (0) (Tr.node (207641196013289036544850498) .nil .nil) (Tr.node (0)
    branch5312 branch9512))) (Tr.node (0) (Tr.node (365497076023391812865497076) (Tr.node
    (-284252416145537237066515065) branch6859 .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0)
    (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4609 branch8881))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9514 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-432437932437932437932437933) (Tr.node (0) (Tr.node (0) branch8071 .nil)
    (Tr.node (0) branch6101 .nil)) (Tr.node (0) (Tr.node (-272727272727272727272727273) .nil
    .nil) (Tr.node (0) .nil branch9106))) (Tr.node (0) (Tr.node (-377539813289401427786930260)
    (Tr.node (229779411764705882352941176) branch7685 .nil) (Tr.node (0) branch5691 .nil))
    (Tr.node (0) (Tr.node (-335120643431635388739946380) branch4905 .nil) (Tr.node (0) branch4514
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-616140061894778875910951386`. -/
def branch9515 : Tr ℤ :=
  (Tr.node (-616140061894778875910951386) (Tr.node (-451807228915662650602409640) (Tr.node
    (294612794612794612794612795) (Tr.node (248015873015873015873015873) branch7911 .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) branch6784 .nil) (Tr.node (0) .nil
    branch8932))) (Tr.node (0) (Tr.node (0) (Tr.node (-294985250737463126843657817) branch7687
    .nil) (Tr.node (0) branch5693 .nil)) (Tr.node (0) (Tr.node (-236742424242424242424242424)
    branch5436 .nil) (Tr.node (0) branch4722 branch8750))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9516 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-107781849536538046992886397) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9517 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720796130952380952380952383) (Tr.node (-365039632874426366291197330)
    (Tr.node (0) branch8073 .nil) (Tr.node (0) branch5894 .nil)) (Tr.node (0) (Tr.node
    (-286041189931350114416475972) branch5493 .nil) (Tr.node (0) branch4642 branch9108)))
    (Tr.node (0) (Tr.node (-488281250000000000000000000) (Tr.node (295159386068476977567886658)
    branch7482 .nil) (Tr.node (0) branch5501 branch9516)) (Tr.node (0) (Tr.node
    (-328947368421052631578947368) branch6491 .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9518 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-108908734480505336527989544) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9519 : Tr ℤ :=
  (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node (-336021505376344086021505376)
    (Tr.node (236742424242424242424242424) branch8468 .nil) (Tr.node (0) branch5499 .nil))
    (Tr.node (0) (Tr.node (-246872942725477287689269256) branch6524 .nil) (Tr.node (0) .nil
    branch9518))) (Tr.node (0) (Tr.node (364583333333333333333333334) (Tr.node (0) branch6504
    .nil) (Tr.node (0) branch5896 .nil)) (Tr.node (0) (Tr.node (0) branch6900 .nil) (Tr.node (0)
    branch4918 branch8884))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1163401124338624338624338628`. -/
def branch9520 : Tr ℤ :=
  (Tr.node (-1163401124338624338624338628) (Tr.node (-469924812030075187969924812) (Tr.node
    (342653508771929824561403509) (Tr.node (250250250250250250250250250) .nil .nil) (Tr.node (0)
    branch5887 .nil)) (Tr.node (0) (Tr.node (219298245614035087719298245) branch6932 .nil)
    (Tr.node (0) branch4966 branch8896))) (Tr.node (0) (Tr.node (-337577160493827160493827161)
    (Tr.node (0) branch6705 .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node
    (-321336760925449871465295630) branch6698 .nil) (Tr.node (0) branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9521 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-534469630410589820183916126) (Tr.node (398089171974522292993630573)
    (Tr.node (-276701715550636413945766463) branch8077 .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) branch6176 .nil) (Tr.node (0) branch4923 branch8416))) (Tr.node
    (0) (Tr.node (0) (Tr.node (281531531531531531531531531) branch7488 .nil) (Tr.node (0)
    branch5508 .nil)) (Tr.node (0) (Tr.node (344669117647058823529411764) branch6495 .nil)
    (Tr.node (0) .nil branch8474))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1640082538915124311655284141`. -/
def branch9522 : Tr ℤ :=
  (Tr.node (-1640082538915124311655284141) (Tr.node (-1346537703536415769518946569) (Tr.node (0)
    (Tr.node (1078180114638447971781305116) branch9511 branch9318) (Tr.node (0) branch9319
    branch8677)) (Tr.node (0) (Tr.node (0) branch9513 branch9514) (Tr.node (0) branch9515
    branch9517))) (Tr.node (0) (Tr.node (1748064934685581193335398588) (Tr.node
    (1123841349405259179695269922) branch9519 branch9110) (Tr.node (0) branch9323 branch9113))
    (Tr.node (0) (Tr.node (-858310268703339989149449511) branch8887 branch9115) (Tr.node (0)
    branch9520 branch9521))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9523 : Tr ℤ :=
  (Tr.node (0) (Tr.node (102501025010250102501025010) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `639329805996472663139329807`. -/
def branch9524 : Tr ℤ :=
  (Tr.node (639329805996472663139329807) (Tr.node (-536151960784313725490196078) (Tr.node
    (-369458128078817733990147783) (Tr.node (0) branch7653 .nil) .nil) (Tr.node (0) (Tr.node
    (236742424242424242424242424) branch7491 .nil) (Tr.node (0) branch5511 branch9523))) (Tr.node
    (0) (Tr.node (365497076023391812865497076) (Tr.node (-217013888888888888888888888) branch7181
    .nil) (Tr.node (0) branch5903 .nil)) (Tr.node (0) (Tr.node (0) branch6907 .nil) (Tr.node (0)
    branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9525 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-109481059776658638055616378) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-896990740740740740740740743`. -/
def branch9526 : Tr ℤ :=
  (Tr.node (-896990740740740740740740743) (Tr.node (-486553432413305024769992924) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) (Tr.node
    (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch7292 .nil) (Tr.node (0) branch5325
    branch9525))) (Tr.node (0) (Tr.node (-401192113709307657038055938) (Tr.node (0) branch7122
    .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (-302663438256658595641646489)
    branch6911 .nil) (Tr.node (0) .nil branch8892))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `822961760461760461760461764`. -/
def branch9527 : Tr ℤ :=
  (Tr.node (822961760461760461760461764) (Tr.node (574448529411764705882352942) (Tr.node
    (289351851851851851851851853) (Tr.node (137061403508771929824561403) branch6512 .nil)
    (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-262054507337526205450733753) .nil
    .nil) (Tr.node (0) branch5327 branch9331))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-296384113811499703615886188) branch6563 .nil) (Tr.node (0) branch5705 .nil)) (Tr.node (0)
    (Tr.node (0) branch6705 .nil) (Tr.node (0) branch4735 branch8689))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-518793375936233079090221949`. -/
def branch9528 : Tr ℤ :=
  (Tr.node (-518793375936233079090221949) (Tr.node (520833333333333333333333334) (Tr.node
    (-375375375375375375375375375) (Tr.node (205761316872427983539094650) branch8482 .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7122 .nil) (Tr.node (0) branch5329
    branch9073))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) branch7898
    .nil) (Tr.node (0) branch5910 .nil)) (Tr.node (0) (Tr.node (276141384388807069219440354)
    branch6914 .nil) (Tr.node (0) .nil branch8896))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9529 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-107596298687325156014633096) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9530 : Tr ℤ :=
  (Tr.node (0) (Tr.node (539434523809523809523809525) (Tr.node (-361420900454357703428335399)
    (Tr.node (238549618320610687022900763) branch8088 .nil) (Tr.node (0) branch5536 .nil))
    (Tr.node (0) (Tr.node (0) branch7119 .nil) (Tr.node (0) branch4929 branch9129))) (Tr.node (0)
    (Tr.node (481204710144927536231884058) (Tr.node (306372549019607843137254901) .nil .nil)
    (Tr.node (0) branch5518 branch9529)) (Tr.node (0) (Tr.node (0) branch6502 .nil) (Tr.node (0)
    branch4528 branch8485))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9531 : Tr ℤ :=
  (Tr.node (0) (Tr.node (104166666666666666666666666) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-576044907075057828826673049`. -/
def branch9532 : Tr ℤ :=
  (Tr.node (-576044907075057828826673049) (Tr.node (0) (Tr.node (-387797311271975180972078594)
    (Tr.node (188253012048192771084337349) branch8077 .nil) (Tr.node (0) branch6314 .nil))
    (Tr.node (0) (Tr.node (-253549695740365111561866126) branch7298 .nil) (Tr.node (0) branch4764
    branch9531))) (Tr.node (0) (Tr.node (0) (Tr.node (-288184438040345821325648414) branch7903
    .nil) .nil) (Tr.node (0) (Tr.node (-254065040650406504065040650) branch6916 .nil) (Tr.node
    (0) branch4741 branch8900))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9533 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-376344086021505376344086022) (Tr.node
    (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch5914 .nil)) (Tr.node (0)
    (Tr.node (279017857142857142857142857) .nil .nil) (Tr.node (0) branch4933 branch9071)))
    (Tr.node (0) (Tr.node (410692951015531660692951017) (Tr.node (202265372168284789644012945)
    branch5930 .nil) (Tr.node (0) branch5338 branch9120)) (Tr.node (0) (Tr.node (0) branch5130
    .nil) (Tr.node (0) branch4532 branch8488))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9534 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-863348163948292871601661088) (Tr.node
    (1050885677736006683375104430) branch9524 branch9327) (Tr.node (0) branch9329 branch9121))
    (Tr.node (0) (Tr.node (-723510346166123540594200005) branch9526 branch9330) (Tr.node (0)
    branch9527 branch9126))) (Tr.node (0) (Tr.node (1835680942942182274502638985) (Tr.node
    (1108452197111344981019166485) branch9528 branch9333) (Tr.node (0) branch9335 branch9530))
    (Tr.node (0) (Tr.node (1376177362964201532396212651) branch9532 branch9133) (Tr.node (0)
    branch9336 branch9533))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `741095049130763416477702194`. -/
def branch9535 : Tr ℤ :=
  (Tr.node (741095049130763416477702194) (Tr.node (-452005259697567389875082183) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node
    (0) branch6509 .nil)) (Tr.node (0) (Tr.node (-244937949052906596995427825) branch7503 .nil)
    (Tr.node (0) branch4914 branch8806))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7906 .nil)
    (Tr.node (0) branch5325 .nil)) (Tr.node (0) (Tr.node (-294117647058823529411764706)
    branch6920 .nil) (Tr.node (0) branch4936 branch8903))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9536 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-74940047961630695443645083) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `668609457671957671957671959`. -/
def branch9537 : Tr ℤ :=
  (Tr.node (668609457671957671957671959) (Tr.node (442406692406692406692406694) (Tr.node
    (-379939209726443768996960487) (Tr.node (-248632521133764296369965191) branch8492 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch6337 .nil) (Tr.node (0) branch5336 branch9536))) (Tr.node (0)
    (Tr.node (426912568306010928961748634) .nil (Tr.node (0) branch5919 .nil)) (Tr.node (0)
    (Tr.node (-217013888888888888888888889) branch6922 .nil) (Tr.node (0) branch4938
    branch8907))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9538 : Tr ℤ :=
  (Tr.node (0) (Tr.node (687482595377332219437482596) (Tr.node (319809941520467836257309942)
    (Tr.node (-274876305662451896646509070) branch5921 .nil) (Tr.node (0) branch5921 .nil))
    (Tr.node (0) (Tr.node (-262605042016806722689075630) branch7128 .nil) (Tr.node (0) branch4609
    .nil))) (Tr.node (0) (Tr.node (491898148148148148148148149) (Tr.node (0) branch6504 .nil)
    (Tr.node (0) branch5532 branch8359)) (Tr.node (0) (Tr.node (325520833333333333333333333)
    branch6514 .nil) (Tr.node (0) .nil branch8495))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9539 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-109003706126008284281665576) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `670372315592903828197945848`. -/
def branch9540 : Tr ℤ :=
  (Tr.node (670372315592903828197945848) (Tr.node (0) (Tr.node (310945273631840796019900497)
    (Tr.node (-161082474226804123711340206) branch7323 .nil) (Tr.node (0) branch6516 .nil))
    (Tr.node (0) (Tr.node (228937728937728937728937729) .nil .nil) (Tr.node (0) branch5340
    branch9539))) (Tr.node (0) (Tr.node (-390450691655510932619366354) (Tr.node
    (-282326369282891022021456804) branch7911 .nil) .nil) (Tr.node (0) (Tr.node
    (297619047619047619047619047) branch6925 .nil) (Tr.node (0) branch4528 branch8912))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9541 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-109769484083424807903402854) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9542 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (385802469135802469135802469)
    (Tr.node (-250626566416040100250626566) .nil .nil) (Tr.node (0) branch6327 .nil)) (Tr.node
    (0) (Tr.node (210437710437710437710437710) branch5930 .nil) (Tr.node (0) .nil branch9541)))
    (Tr.node (0) (Tr.node (-407925407925407925407925409) (Tr.node (-201612903225806451612903225)
    branch7915 .nil) .nil) (Tr.node (0) (Tr.node (279017857142857142857142857) branch5921 .nil)
    (Tr.node (0) branch4942 branch8916))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-667323284229759049902934797`. -/
def branch9543 : Tr ℤ :=
  (Tr.node (-667323284229759049902934797) (Tr.node (591856060606060606060606061) (Tr.node (0)
    (Tr.node (0) branch8290 .nil) (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node
    (-264270613107822410147991543) branch7312 .nil) (Tr.node (0) branch5146 branch9347)))
    (Tr.node (0) (Tr.node (-352022529441884280593958015) (Tr.node (280583613916947250280583613)
    branch7720 .nil) (Tr.node (0) branch5721 .nil)) (Tr.node (0) (Tr.node (0) branch6722 .nil)
    (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9544 : Tr ℤ :=
  (Tr.node (0) (Tr.node (81168831168831168831168831) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9545 : Tr ℤ :=
  (Tr.node (0) (Tr.node (614134542705971277399848831) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) branch7676 .nil) (Tr.node (0) branch5926 .nil)) (Tr.node (0)
    (Tr.node (277777777777777777777777778) branch5695 .nil) (Tr.node (0) branch4945 .nil)))
    (Tr.node (0) (Tr.node (-434027777777777777777777778) (Tr.node (242248062015503875968992248)
    branch7513 .nil) (Tr.node (0) branch4749 branch9544)) (Tr.node (0) (Tr.node
    (-362318840579710144927536232) .nil .nil) (Tr.node (0) branch4441 branch8501))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3353362498065569843248057974`. -/
def branch9546 : Tr ℤ :=
  (Tr.node (3353362498065569843248057974) (Tr.node (-1272094185839505073311061706) (Tr.node (0)
    (Tr.node (0) branch9535 branch9339) (Tr.node (0) branch9341 branch9139)) (Tr.node (0)
    (Tr.node (-793457795337494585614886371) branch9537 branch9141) (Tr.node (0) branch9343
    branch9538))) (Tr.node (0) (Tr.node (1590170914802737679030244735) (Tr.node
    (1006064653953908339873252159) branch9540 branch9346) (Tr.node (0) branch8915 branch9143))
    (Tr.node (0) (Tr.node (-796559934647088014377205098) branch9542 branch9146) (Tr.node (0)
    branch9543 branch9545))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `620208400820645718604902281`. -/
def branch9547 : Tr ℤ :=
  (Tr.node (620208400820645718604902281) (Tr.node (-459251837007348029392117569) (Tr.node
    (355113636363636363636363636) (Tr.node (227479526842584167424931756) branch6788 .nil)
    (Tr.node (0) branch6524 .nil)) (Tr.node (0) (Tr.node (173611111111111111111111111) branch7516
    .nil) (Tr.node (0) branch5344 .nil))) (Tr.node (0) (Tr.node (413359788359788359788359789)
    (Tr.node (-281056773468240584598088813) branch7918 .nil) (Tr.node (0) branch5338 .nil))
    (Tr.node (0) (Tr.node (277777777777777777777777778) branch6932 .nil) (Tr.node (0) .nil
    branch8921))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9548 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-562277028075073677679540872) (Tr.node (-356125356125356125356125357)
    (Tr.node (-204248366013071895424836601) branch4764 .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) branch6925 .nil) (Tr.node (0) branch5151 branch9149))) (Tr.node
    (0) (Tr.node (0) (Tr.node (297619047619047619047619047) branch7519 .nil) (Tr.node (0)
    branch4560 .nil)) (Tr.node (0) (Tr.node (304383116883116883116883117) branch6527 .nil)
    (Tr.node (0) branch4551 branch8507))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-560144692797754022243818165`. -/
def branch9549 : Tr ℤ :=
  (Tr.node (-560144692797754022243818165) (Tr.node (-578703703703703703703703705) (Tr.node
    (303819444444444444444444445) (Tr.node (-257864878803506962351727694) branch7335 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch7320 .nil) (Tr.node (0) .nil branch9355))) (Tr.node (0)
    (Tr.node (402462121212121212121212122) (Tr.node (247279920870425321463897131) .nil .nil)
    (Tr.node (0) branch5730 .nil)) (Tr.node (0) (Tr.node (-320239111870196413321947054)
    branch6730 .nil) (Tr.node (0) branch4759 branch8711))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9550 : Tr ℤ :=
  (Tr.node (0) (Tr.node (102459016393442622950819672) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9551 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) branch8108 .nil)
    (Tr.node (0) branch5933 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0)
    branch4951 branch9154))) (Tr.node (0) (Tr.node (-431575643440050219711236662) (Tr.node
    (-321543408360128617363344051) branch6934 .nil) (Tr.node (0) .nil branch9550)) (Tr.node (0)
    (Tr.node (-297619047619047619047619047) branch6530 .nil) (Tr.node (0) branch4555
    branch8511))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9552 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-109194147193710417121642279) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `736868212197159565580618213`. -/
def branch9553 : Tr ℤ :=
  (Tr.node (736868212197159565580618213) (Tr.node (536941580756013745704467355) (Tr.node (0)
    (Tr.node (226449275362318840579710144) branch8513 .nil) (Tr.node (0) branch6337 .nil))
    (Tr.node (0) (Tr.node (236742424242424242424242424) branch7523 .nil) (Tr.node (0) branch5351
    branch9552))) (Tr.node (0) (Tr.node (343946540880503144654088051) (Tr.node (0) branch7922
    .nil) (Tr.node (0) branch5935 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466) .nil
    .nil) (Tr.node (0) branch4953 branch8924))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9554 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-427565392354124748490945677) (Tr.node (-336409073433294886582083814)
    (Tr.node (250000000000000000000000000) branch8111 .nil) (Tr.node (0) branch6098 .nil))
    (Tr.node (0) (Tr.node (271739130434782608695652173) branch5760 .nil) .nil)) (Tr.node (0)
    (Tr.node (-388340643274853801169590644) (Tr.node (267094017094017094017094017) branch7730
    .nil) (Tr.node (0) branch5733 .nil)) (Tr.node (0) (Tr.node (277777777777777777777777778)
    branch6732 .nil) (Tr.node (0) .nil branch8713))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9555 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-67204301075268817204301075) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9556 : Tr ℤ :=
  (Tr.node (0) (Tr.node (699759070294784580498866214) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) (Tr.node (0) branch6140 .nil)) (Tr.node (0)
    (Tr.node (260416666666666666666666667) .nil .nil) (Tr.node (0) branch4955 branch9156)))
    (Tr.node (0) (Tr.node (-418951858622790981109079830) (Tr.node (0) branch7525 .nil) (Tr.node
    (0) branch5546 branch9555)) (Tr.node (0) (Tr.node (337837837837837837837837838) branch6533
    .nil) (Tr.node (0) .nil branch8515))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9557 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-108436347863803947083062242) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9558 : Tr ℤ :=
  (Tr.node (0) (Tr.node (647597001763668430335097004) (Tr.node (357434640522875816993464053)
    (Tr.node (268528464017185821697099892) branch7903 .nil) (Tr.node (0) branch5940 .nil))
    (Tr.node (0) (Tr.node (0) branch6942 .nil) (Tr.node (0) branch4959 branch9160))) (Tr.node (0)
    (Tr.node (0) (Tr.node (228937728937728937728937729) .nil .nil) (Tr.node (0) .nil branch9557))
    (Tr.node (0) (Tr.node (-365141187925998052580331061) branch4914 .nil) (Tr.node (0) branch4560
    branch8518))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9559 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1671207005734760164979802435) (Tr.node (-991363643971626143821897188)
    (Tr.node (-860393737968108677490828523) branch9547 branch9352) (Tr.node (0) branch9353
    branch9548)) (Tr.node (0) (Tr.node (-1665143872060904224646914711) branch9354 branch9152)
    (Tr.node (0) branch9549 branch9551))) (Tr.node (0) (Tr.node (1931601675170480292274340969)
    (Tr.node (-659194090214823867136466823) branch9553 branch9554) (Tr.node (0) branch9359
    branch9556)) (Tr.node (0) (Tr.node (1484476269263857898632691405) branch9361 branch9159)
    (Tr.node (0) branch9362 branch9558))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9560 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-108577633007600434310532030) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `677585849154476605456997617`. -/
def branch9561 : Tr ℤ :=
  (Tr.node (677585849154476605456997617) (Tr.node (0) (Tr.node (339059674502712477396021700)
    (Tr.node (-173611111111111111111111111) branch8521 .nil) .nil) (Tr.node (0) (Tr.node
    (203583061889250814332247557) branch7528 .nil) (Tr.node (0) branch5550 branch9560))) (Tr.node
    (0) (Tr.node (347222222222222222222222223) (Tr.node (0) branch7929 .nil) .nil) (Tr.node (0)
    (Tr.node (-274122807017543859649122807) branch6945 .nil) (Tr.node (0) branch4438
    branch8932))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9562 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-480433263452131376659678547) (Tr.node (378787878787878787878787878)
    (Tr.node (0) branch8524 .nil) (Tr.node (0) branch6343 .nil)) (Tr.node (0) (Tr.node
    (-249833444370419720186542305) branch5695 .nil) (Tr.node (0) .nil branch8498))) (Tr.node (0)
    (Tr.node (425170068027210884353741497) (Tr.node (213310580204778156996587030) branch7933
    .nil) (Tr.node (0) branch4566 .nil)) (Tr.node (0) (Tr.node (284090909090909090909090909)
    branch6949 .nil) (Tr.node (0) branch4963 branch8748))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9563 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-605680868838763575605680870) (Tr.node (0) (Tr.node
    (251004016064257028112449799) branch8119 .nil) (Tr.node (0) branch5946 .nil)) (Tr.node (0)
    (Tr.node (-286478227654698242933537051) .nil .nil) (Tr.node (0) branch4966 branch9165)))
    (Tr.node (0) (Tr.node (397858796296296296296296298) (Tr.node (-208333333333333333333333333)
    .nil .nil) (Tr.node (0) branch5285 branch8674)) (Tr.node (0) (Tr.node
    (296208530805687203791469194) .nil .nil) (Tr.node (0) branch4568 branch8526))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `611772486772486772486772488`. -/
def branch9564 : Tr ℤ :=
  (Tr.node (611772486772486772486772488) (Tr.node (526094276094276094276094276) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) branch4905 .nil) (Tr.node (0) branch6542 .nil))
    (Tr.node (0) (Tr.node (0) branch7534 .nil) (Tr.node (0) branch5364 branch8393))) (Tr.node (0)
    (Tr.node (416666666666666666666666667) (Tr.node (234741784037558685446009389) .nil .nil)
    (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node (-297383029341792228390166534)
    branch6953 .nil) (Tr.node (0) branch4968 branch8938))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9565 : Tr ℤ :=
  (Tr.node (0) (Tr.node (101750101750101750101750101) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-660811072396438250096786685`. -/
def branch9566 : Tr ℤ :=
  (Tr.node (-660811072396438250096786685) (Tr.node (574945887445887445887445888) (Tr.node
    (320512820512820512820512821) (Tr.node (0) branch8311 .nil) (Tr.node (0) branch6049 .nil))
    (Tr.node (0) (Tr.node (-252525252525252525252525252) .nil .nil) (Tr.node (0) branch5367
    branch9565))) (Tr.node (0) (Tr.node (-406787540678754067875406788) (Tr.node (0) branch7939
    .nil) (Tr.node (0) branch5705 .nil)) (Tr.node (0) (Tr.node (0) branch6957 .nil) (Tr.node (0)
    branch4971 branch8943))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-657857705730046155578070475`. -/
def branch9567 : Tr ℤ :=
  (Tr.node (-657857705730046155578070475) (Tr.node (432027649769585253456221200) (Tr.node
    (303819444444444444444444445) (Tr.node (215331610680447889750215331) branch6547 .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) branch7341 .nil) (Tr.node (0) branch5164
    branch9375))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) branch7581
    .nil) (Tr.node (0) branch5288 .nil)) (Tr.node (0) (Tr.node (301932367149758454106280193) .nil
    .nil) (Tr.node (0) branch4779 branch8728))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9568 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-108201687946331962778619346) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9569 : Tr ℤ :=
  (Tr.node (0) (Tr.node (691688712522045855379188714) (Tr.node (325520833333333333333333334)
    (Tr.node (0) branch7335 .nil) (Tr.node (0) branch5952 .nil)) (Tr.node (0) (Tr.node
    (-217013888888888888888888889) branch6934 .nil) (Tr.node (0) branch4973 branch8735)))
    (Tr.node (0) (Tr.node (-436507936507936507936507937) (Tr.node (228658536585365853658536585)
    branch7539 .nil) (Tr.node (0) .nil branch9568)) (Tr.node (0) (Tr.node
    (361271676300578034682080924) branch6549 .nil) (Tr.node (0) branch4576 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9570 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2099891069327678413038290055) (Tr.node (0) (Tr.node
    (1000843502605720650833432791) branch9561 branch9365) (Tr.node (0) branch8934 branch8721))
    (Tr.node (0) (Tr.node (1144749500012657907394749502) branch9562 branch9367) (Tr.node (0)
    branch9368 branch9563))) (Tr.node (0) (Tr.node (-1097251647920946483608673560) (Tr.node
    (1086905088241436925647451966) branch9564 branch9370) (Tr.node (0) branch9372 branch9373))
    (Tr.node (0) (Tr.node (0) branch9566 branch9170) (Tr.node (0) branch9567 branch9569))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9571 : Tr ℤ :=
  (Tr.node (0) (Tr.node (104821802935010482180293501) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `682951025938830816879597369`. -/
def branch9572 : Tr ℤ :=
  (Tr.node (682951025938830816879597369) (Tr.node (-434027777777777777777777779) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) branch8532 .nil) (Tr.node (0) branch6552 .nil))
    (Tr.node (0) (Tr.node (-245901639344262295081967213) branch7542 .nil) (Tr.node (0) branch5370
    branch9571))) (Tr.node (0) (Tr.node (360082304526748971193415638) (Tr.node
    (210437710437710437710437710) branch7513 .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0)
    (Tr.node (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4584 branch8947))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9573 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-558637694560024657112035755) (Tr.node (380170316301703163017031630)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch6163 .nil)) (Tr.node
    (0) (Tr.node (-212585034013605442176870748) branch7155 .nil) (Tr.node (0) branch5169
    branch9176))) (Tr.node (0) (Tr.node (-405604719764011799410029500) (Tr.node (0) branch7544
    .nil) .nil) (Tr.node (0) (Tr.node (-348189415041782729805013928) branch6555 .nil) (Tr.node
    (0) branch4580 branch8535))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9574 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-488628287135749822316986498) (Tr.node (365497076023391812865497076)
    (Tr.node (235849056603773584905660377) branch8537 .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) branch7347 .nil) (Tr.node (0) branch4724 branch9122)))
    (Tr.node (0) (Tr.node (0) (Tr.node (264550264550264550264550264) branch7945 .nil) (Tr.node
    (0) branch5958 .nil)) (Tr.node (0) (Tr.node (-303152789005658852061438965) branch6964 .nil)
    (Tr.node (0) branch4977 branch8951))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9575 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-462962962962962962962962964) (Tr.node (-310019841269841269841269841)
    (Tr.node (-257599175682637815558990211) branch8319 .nil) .nil) (Tr.node (0) (Tr.node
    (-262421273617914625612316305) branch6583 .nil) (Tr.node (0) .nil branch9378))) (Tr.node (0)
    (Tr.node (-346696923852748361069087243) (Tr.node (222419928825622775800711743) branch7753
    .nil) (Tr.node (0) branch5754 .nil)) (Tr.node (0) (Tr.node (-229779411764705882352941176)
    branch5921 .nil) (Tr.node (0) branch4536 branch8733))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9576 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-108014689997839706200043205) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9577 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734747023809523809523809525) (Tr.node (347222222222222222222222223)
    (Tr.node (0) branch6900 .nil) (Tr.node (0) branch5961 .nil)) (Tr.node (0) (Tr.node (0)
    branch6967 .nil) (Tr.node (0) branch4979 branch9181))) (Tr.node (0) (Tr.node
    (-506365740740740740740740741) (Tr.node (293427230046948356807511737) .nil .nil) (Tr.node (0)
    branch5565 branch9576)) (Tr.node (0) (Tr.node (-358851674641148325358851675) branch6557 .nil)
    (Tr.node (0) branch4584 branch8540))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9578 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-109146474568871425452957869) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-523324322450960005545158386`. -/
def branch9579 : Tr ℤ :=
  (Tr.node (-523324322450960005545158386) (Tr.node (-491898148148148148148148149) (Tr.node
    (-376128385155466399197592779) (Tr.node (0) branch7544 .nil) (Tr.node (0) branch6356 .nil))
    (Tr.node (0) (Tr.node (217013888888888888888888889) branch7547 .nil) (Tr.node (0) branch5375
    branch9578))) (Tr.node (0) (Tr.node (-393612235717498875393612236) (Tr.node
    (-283286118980169971671388101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch5436 .nil) (Tr.node (0) branch4981 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9580 : Tr ℤ :=
  (Tr.node (0) (Tr.node (395275297619047619047619050) (Tr.node (0) (Tr.node
    (219876868953386103781882145) branch7676 .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch7158 .nil) (Tr.node (0) branch5175 branch9381)))
    (Tr.node (0) (Tr.node (0) (Tr.node (228937728937728937728937728) branch7757 .nil) (Tr.node
    (0) branch5195 .nil)) (Tr.node (0) (Tr.node (307881773399014778325123153) .nil .nil) (Tr.node
    (0) branch4586 branch8735))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9581 : Tr ℤ :=
  (Tr.node (0) (Tr.node (94126506024096385542168674) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9582 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-362318840579710144927536232) (Tr.node
    (-192901234567901234567901234) branch8132 .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (-284738041002277904328018223) branch7161 .nil) (Tr.node (0) branch4573
    branch8874))) (Tr.node (0) (Tr.node (-417425622343655130540376443) (Tr.node
    (-243664717348927875243664717) branch6962 .nil) (Tr.node (0) .nil branch9581)) (Tr.node (0)
    (Tr.node (-306372549019607843137254901) branch6560 .nil) (Tr.node (0) branch4589
    branch8544))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9583 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1828039300554131558274823032) (Tr.node (-2197496647059220921533248851)
    (Tr.node (-845686152703696563345686155) branch9572 branch9174) (Tr.node (0) branch9175
    branch9573)) (Tr.node (0) (Tr.node (0) branch9574 branch9179) (Tr.node (0) branch9575
    branch9577))) (Tr.node (0) (Tr.node (-1181518059688045848893889301) (Tr.node
    (1065244927715902948101090522) branch9579 branch9580) (Tr.node (0) branch9384 branch9582))
    (Tr.node (0) (Tr.node (-845528041658579206144183272) branch9386 branch9186) (Tr.node (0)
    branch9388 branch9189))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9584 : Tr ℤ :=
  (Tr.node (0) (Tr.node (81486310299869621903520208) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719934964726631393298059967`. -/
def branch9585 : Tr ℤ :=
  (Tr.node (719934964726631393298059967) (Tr.node (-453795379537953795379537955) (Tr.node
    (347222222222222222222222222) (Tr.node (-192901234567901234567901234) branch7768 .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) branch5903 .nil) (Tr.node (0) branch5572
    branch9584))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) branch7954
    .nil) (Tr.node (0) branch5970 .nil)) (Tr.node (0) (Tr.node (245098039215686274509803922)
    branch6975 .nil) (Tr.node (0) branch4987 branch8961))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9586 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-109433136353687896695119282) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-624268524614146733962402167`. -/
def branch9587 : Tr ℤ :=
  (Tr.node (-624268524614146733962402167) (Tr.node (0) (Tr.node (347222222222222222222222222)
    (Tr.node (-171703296703296703296703296) branch8553 .nil) (Tr.node (0) branch6364 .nil))
    (Tr.node (0) (Tr.node (241312741312741312741312741) branch6504 .nil) (Tr.node (0) .nil
    branch9586))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (237416904083570750237416904) branch7958 .nil) .nil) (Tr.node (0) (Tr.node
    (301932367149758454106280193) branch6978 .nil) (Tr.node (0) branch4675 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `862721880867042157364738013`. -/
def branch9588 : Tr ℤ :=
  (Tr.node (862721880867042157364738013) (Tr.node (426136363636363636363636365) (Tr.node
    (276199494949494949494949495) (Tr.node (-257069408740359897172236503) branch8329 .nil)
    (Tr.node (0) branch6367 .nil)) (Tr.node (0) (Tr.node (-217013888888888888888888888)
    branch7356 .nil) .nil)) (Tr.node (0) (Tr.node (469219219219219219219219220) (Tr.node
    (270562770562770562770562770) branch6788 .nil) .nil) (Tr.node (0) (Tr.node
    (294348508634222919937205652) branch6769 .nil) (Tr.node (0) .nil branch8748))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9589 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-84175084175084175084175084) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9590 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737158289241622574955908291) (Tr.node (393081761006289308176100629)
    (Tr.node (-179597701149425287356321839) branch6367 .nil) (Tr.node (0) branch4878 .nil))
    (Tr.node (0) (Tr.node (-287356321839080459770114943) .nil .nil) (Tr.node (0) branch4990
    branch9197))) (Tr.node (0) (Tr.node (402046783625730994152046785) (Tr.node
    (-320307495195387572069186418) branch6499 .nil) (Tr.node (0) branch5580 branch9589)) (Tr.node
    (0) (Tr.node (0) branch6569 .nil) (Tr.node (0) branch4601 branch8556))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-800367890211640211640211643`. -/
def branch9591 : Tr ℤ :=
  (Tr.node (-800367890211640211640211643) (Tr.node (-468643490115882753919563737) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) (Tr.node
    (0) branch6369 .nil)) (Tr.node (0) (Tr.node (0) branch7558 .nil) (Tr.node (0) branch5338
    branch9169))) (Tr.node (0) (Tr.node (-391498881431767337807606265) (Tr.node (0) branch7962
    .nil) (Tr.node (0) branch5976 .nil)) (Tr.node (0) (Tr.node (260416666666666666666666667)
    branch6981 .nil) (Tr.node (0) branch4992 branch8430))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9592 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-68530701754385964912280701) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-570313116954907999684119089`. -/
def branch9593 : Tr ℤ :=
  (Tr.node (-570313116954907999684119089) (Tr.node (454695767195767195767195768) (Tr.node
    (357142857142857142857142857) (Tr.node (208855472013366750208855472) branch8336 .nil)
    (Tr.node (0) branch6373 .nil)) (Tr.node (0) (Tr.node (0) branch7359 .nil) (Tr.node (0)
    branch5389 branch9592))) (Tr.node (0) (Tr.node (0) (Tr.node (274122807017543859649122807)
    .nil .nil) (Tr.node (0) branch5979 .nil)) (Tr.node (0) (Tr.node (292968750000000000000000000)
    branch5891 .nil) (Tr.node (0) branch4796 branch8969))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9594 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-375375375375375375375375376) (Tr.node
    (256937307297019527235354573) branch6367 .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0)
    (Tr.node (290697674418604651162790697) branch6985 .nil) .nil)) (Tr.node (0) (Tr.node
    (508860153256704980842911878) (Tr.node (-242718446601941747572815534) branch7561 .nil)
    (Tr.node (0) branch5275 branch9056)) (Tr.node (0) (Tr.node (-260416666666666666666666667)
    branch6573 .nil) (Tr.node (0) .nil branch8561))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2434287193566450115965637976`. -/
def branch9595 : Tr ℤ :=
  (Tr.node (-2434287193566450115965637976) (Tr.node (0) (Tr.node (-856261409472060187533580899)
    (Tr.node (-743939739155050159834848833) branch9585 branch9391) (Tr.node (0) branch9393
    branch9194)) (Tr.node (0) (Tr.node (1120472029189134452292347034) branch9587 branch9195)
    (Tr.node (0) branch9588 branch9590))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1099390679982785245943140683) branch9591 branch9397) (Tr.node (0) branch9399 branch9200))
    (Tr.node (0) (Tr.node (1350528340600968407042732646) branch9593 branch9202) (Tr.node (0)
    branch9400 branch9594))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `584795321637426900584795322`. -/
def branch9596 : Tr ℤ :=
  (Tr.node (584795321637426900584795322) (Tr.node (533383534136546184738955824) (Tr.node
    (-371655104063429137760158573) (Tr.node (-153186274509803921568627450) branch8564 .nil)
    (Tr.node (0) branch6576 .nil)) (Tr.node (0) (Tr.node (-246548323471400394477317554) .nil
    .nil) (Tr.node (0) branch5392 branch8416))) (Tr.node (0) (Tr.node
    (-355113636363636363636363636) (Tr.node (-231481481481481481481481481) branch7968 .nil)
    (Tr.node (0) branch5983 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9597 : Tr ℤ :=
  (Tr.node (0) (Tr.node (95858895705521472392638036) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `800028344671201814058956919`. -/
def branch9598 : Tr ℤ :=
  (Tr.node (800028344671201814058956919) (Tr.node (-492831541218637992831541219) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) branch8345 .nil) (Tr.node (0) branch5130 .nil))
    (Tr.node (0) (Tr.node (232919254658385093167701863) branch6190 .nil) (Tr.node (0) .nil
    branch9597))) (Tr.node (0) (Tr.node (368265993265993265993265994) (Tr.node
    (214776632302405498281786941) branch7768 .nil) .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481482) .nil .nil) (Tr.node (0) branch5000 branch8975))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9599 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) branch8347 .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-205592105263157894736842106)
    branch7367 .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node
    (320961718020541549953314661) (Tr.node (-297441998810232004759071980) branch7785 .nil) .nil)
    (Tr.node (0) (Tr.node (-297619047619047619047619047) branch6784 .nil) (Tr.node (0) branch4806
    branch8762))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9600 : Tr ℤ :=
  (Tr.node (0) (Tr.node (81063553826199740596627756) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9601 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628306878306878306878306880) (Tr.node (397582697201017811704834605)
    (Tr.node (-276395798783858485351022664) .nil .nil) (Tr.node (0) branch4966 .nil)) (Tr.node
    (0) (Tr.node (-289128758673862760215882806) branch6991 .nil) (Tr.node (0) branch4764
    branch9208))) (Tr.node (0) (Tr.node (479714912280701754385964913) (Tr.node (0) branch7568
    .nil) (Tr.node (0) branch5595 branch9600)) (Tr.node (0) (Tr.node
    (-360230547550432276657060518) branch5760 .nil) (Tr.node (0) branch4611 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9602 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-625206679894179894179894181) (Tr.node (-260416666666666666666666668)
    (Tr.node (198412698412698412698412698) branch8149 .nil) .nil) (Tr.node (0) (Tr.node
    (-272331154684095860566448802) .nil .nil) (Tr.node (0) branch5199 branch8359))) (Tr.node (0)
    (Tr.node (-376299945265462506841817189) (Tr.node (254841997961264016309887869) branch6962
    .nil) (Tr.node (0) branch5252 .nil)) (Tr.node (0) (Tr.node (0) branch6786 .nil) (Tr.node (0)
    branch4613 branch8764))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `940623162845385067607289832`. -/
def branch9603 : Tr ℤ :=
  (Tr.node (940623162845385067607289832) (Tr.node (0) (Tr.node (336021505376344086021505376)
    (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch6386 .nil)) (Tr.node
    (0) (Tr.node (250668449197860962566844920) branch7370 .nil) (Tr.node (0) branch5095 .nil)))
    (Tr.node (0) (Tr.node (462962962962962962962962963) (Tr.node (0) branch7789 .nil) (Tr.node
    (0) branch5779 .nil)) (Tr.node (0) (Tr.node (300480769230769230769230769) branch6788 .nil)
    (Tr.node (0) branch4808 branch8981))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9604 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-107735401853048911872441284) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9605 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-597297742626462349645740650) (Tr.node (-364128173116937161880982106)
    (Tr.node (264550264550264550264550264) branch8151 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch5436 .nil) (Tr.node (0) branch5003 branch8779))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-318674314850223072020395156) branch7571 .nil) (Tr.node (0) branch5598 branch9604)) (Tr.node
    (0) (Tr.node (-354777672658467360454115421) branch6580 .nil) (Tr.node (0) branch4616
    branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9606 : Tr ℤ :=
  (Tr.node (0) (Tr.node (100603621730382293762575452) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9607 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (360082304526748971193415638) (Tr.node
    (-173611111111111111111111111) branch7976 .nil) (Tr.node (0) branch4813 .nil)) (Tr.node (0)
    (Tr.node (270562770562770562770562770) branch6998 .nil) (Tr.node (0) branch4501 branch9213)))
    (Tr.node (0) (Tr.node (0) (Tr.node (213068181818181818181818182) branch6476 .nil) (Tr.node
    (0) .nil branch9606)) (Tr.node (0) (Tr.node (365497076023391812865497076) branch6583 .nil)
    (Tr.node (0) branch4401 branch8573))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9608 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2571808842019172465354274743) (Tr.node (-1196580867535093877583335169)
    (Tr.node (0) branch9596 branch9403) (Tr.node (0) branch9405 branch9206)) (Tr.node (0)
    (Tr.node (1389911575287123532737567827) branch9598 branch9207) (Tr.node (0) branch9599
    branch9601))) (Tr.node (0) (Tr.node (2056918478577545060859431864) (Tr.node
    (-672785720940902709757837271) branch8979 branch9602) (Tr.node (0) branch9603 branch9605))
    (Tr.node (0) (Tr.node (1349575124097931947727213886) branch9408 branch8767) (Tr.node (0)
    branch9410 branch9607))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3241673166741861931955141789`. -/
def branch9609 : Tr ℤ :=
  (Tr.node (3241673166741861931955141789) (Tr.node (-4140612310690122885338461387) (Tr.node
    (-2782373896824395386717572097) (Tr.node (3784226482757076986633314498) branch9426
    branch9436) (Tr.node (0) branch9446 branch9459)) (Tr.node (0) (Tr.node
    (-2778184067907344428382198868) branch9470 branch9481) (Tr.node (0) branch9494 branch9510)))
    (Tr.node (0) (Tr.node (-3936203870423997336502699811) (Tr.node
    (-2452268982019172621442351388) branch9522 branch9534) (Tr.node (0) branch9546 branch9559))
    (Tr.node (0) (Tr.node (0) branch9570 branch9583) (Tr.node (0) branch9595 branch9608))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9610 : Tr ℤ :=
  (Tr.node (0) (Tr.node (446428571428571428571428573) (Tr.node (0) (Tr.node
    (238095238095238095238095238) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (221631205673758865248226950) branch5095 .nil) (Tr.node (0) branch5008 .nil))) (Tr.node (0)
    (Tr.node (-358072916666666666666666667) (Tr.node (225225225225225225225225225) branch7578
    .nil) (Tr.node (0) .nil branch9073)) (Tr.node (0) .nil (Tr.node (0) branch4621 branch8577))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9611 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-107020547945205479452054794) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9612 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-350560897435897435897435898) (Tr.node
    (201938610662358642972536348) branch7980 .nil) (Tr.node (0) branch4895 .nil)) (Tr.node (0)
    (Tr.node (-279017857142857142857142857) branch6470 .nil) (Tr.node (0) branch5010
    branch8987))) (Tr.node (0) (Tr.node (-397858796296296296296296298) (Tr.node
    (272925764192139737991266375) branch7382 .nil) (Tr.node (0) .nil branch9611)) (Tr.node (0)
    (Tr.node (0) branch6394 .nil) (Tr.node (0) branch4406 branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9613 : Tr ℤ :=
  (Tr.node (0) (Tr.node (399436090225563909774436092) (Tr.node (307665260196905766526019692)
    (Tr.node (0) branch6512 .nil) .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424)
    branch6425 .nil) (Tr.node (0) branch5013 branch8989))) (Tr.node (0) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch7581 .nil) (Tr.node (0) branch4560 branch8834)) (Tr.node
    (0) (Tr.node (-334821428571428571428571429) branch6325 .nil) (Tr.node (0) branch4408
    branch8581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868331128747795414462081131`. -/
def branch9614 : Tr ℤ :=
  (Tr.node (868331128747795414462081131) (Tr.node (562050359712230215827338132) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) branch8159 .nil)
    (Tr.node (0) branch6203 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) .nil
    .nil) (Tr.node (0) branch5212 branch9221))) (Tr.node (0) (Tr.node
    (318287037037037037037037038) (Tr.node (-294811320754716981132075471) branch4966 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch6569 .nil) (Tr.node (0) branch4626 branch8774))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9615 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-105932203389830508474576271) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9616 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-331439393939393939393939395) (Tr.node (0) branch8162 .nil)
    (Tr.node (0) branch5999 .nil)) (Tr.node (0) (Tr.node (0) branch7006 .nil) (Tr.node (0)
    branch5016 branch9071))) (Tr.node (0) (Tr.node (347222222222222222222222223) (Tr.node
    (252525252525252525252525252) branch6026 .nil) (Tr.node (0) branch5607 branch9615)) (Tr.node
    (0) (Tr.node (329815303430079155672823218) branch6591 .nil) (Tr.node (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9617 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-434027777777777777777777780) (Tr.node (-304580896686159844054580897)
    (Tr.node (211505922165820642978003384) branch8164 .nil) (Tr.node (0) branch6206 .nil))
    (Tr.node (0) (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0) .nil
    branch9224))) (Tr.node (0) (Tr.node (0) (Tr.node (-190548780487804878048780487) branch7802
    .nil) (Tr.node (0) branch4415 .nil)) (Tr.node (0) (Tr.node (-312500000000000000000000000)
    branch6593 .nil) (Tr.node (0) branch4629 branch8777))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9618 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-107388316151202749140893470) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9619 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-567825814536340852130325815) (Tr.node (311609686609686609686609687)
    (Tr.node (251509054325955734406438631) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (0) branch7008 .nil) (Tr.node (0) branch5018 branch8995))) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0)
    branch5338 branch9618)) (Tr.node (0) (Tr.node (-349813432835820895522388060) branch5856 .nil)
    (Tr.node (0) branch4413 branch8362))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `831148431594860166288737719`. -/
def branch9620 : Tr ℤ :=
  (Tr.node (831148431594860166288737719) (Tr.node (434027777777777777777777780) (Tr.node
    (-319809941520467836257309942) (Tr.node (0) branch6499 .nil) (Tr.node (0) branch6209 .nil))
    (Tr.node (0) (Tr.node (-241312741312741312741312741) branch6217 .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (-368923611111111111111111112) (Tr.node
    (-297619047619047619047619047) branch7586 .nil) (Tr.node (0) branch5611 .nil)) (Tr.node (0)
    (Tr.node (267094017094017094017094017) branch6597 .nil) (Tr.node (0) .nil branch8457))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9621 : Tr ℤ :=
  (Tr.node (0) (Tr.node (684087737659166230594802026) (Tr.node (-372023809523809523809523809)
    (Tr.node (-172176308539944903581267217) branch7986 .nil) (Tr.node (0) branch5157 .nil))
    (Tr.node (0) (Tr.node (-289351851851851851851851852) .nil .nil) (Tr.node (0) branch4823
    branch9001))) (Tr.node (0) (Tr.node (491352201257861635220125786) (Tr.node
    (231481481481481481481481482) branch6848 .nil) (Tr.node (0) branch5411 branch9424)) (Tr.node
    (0) .nil (Tr.node (0) branch4417 branch8365))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1832031806819512783850103061`. -/
def branch9622 : Tr ℤ :=
  (Tr.node (-1832031806819512783850103061) (Tr.node (0) (Tr.node (-778883859477720271188762154)
    (Tr.node (-1244611818899099600853986823) branch9413 branch9610) (Tr.node (0) branch9219
    branch9612)) (Tr.node (0) (Tr.node (-679793905534037112984481410) branch9415 branch9613)
    (Tr.node (0) branch9614 branch8992))) (Tr.node (0) (Tr.node (1711177222218411826682978953)
    (Tr.node (-777147481799737438835183198) branch9419 branch9616) (Tr.node (0) branch9617
    branch9619)) (Tr.node (0) (Tr.node (1232108839016733753575858846) branch9422 branch8999)
    (Tr.node (0) branch9620 branch9621))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9623 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-498670212765957446808510640) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) branch5813 .nil) (Tr.node (0) branch6006 .nil)) (Tr.node (0)
    (Tr.node (0) branch6934 .nil) (Tr.node (0) branch5025 branch9227))) (Tr.node (0) (Tr.node
    (419628751974723538704581359) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0)
    branch5275 branch8943)) (Tr.node (0) (Tr.node (-327797202797202797202797203) branch5464 .nil)
    (Tr.node (0) .nil branch8587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9624 : Tr ℤ :=
  (Tr.node (0) (Tr.node (80385852090032154340836012) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9625 : Tr ℤ :=
  (Tr.node (0) (Tr.node (653108465608465608465608466) (Tr.node (0) (Tr.node
    (225225225225225225225225225) .nil .nil) (Tr.node (0) branch6009 .nil)) (Tr.node (0) (Tr.node
    (-280688622754491017964071856) branch5422 .nil) (Tr.node (0) .nil branch8872))) (Tr.node (0)
    (Tr.node (456871345029239766081871345) (Tr.node (235404896421845574387947269) branch5880
    .nil) (Tr.node (0) branch5415 branch9624)) (Tr.node (0) (Tr.node
    (325520833333333333333333333) .nil .nil) (Tr.node (0) branch4421 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9626 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-106473594548551959114139693) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9627 : Tr ℤ :=
  (Tr.node (0) (Tr.node (601708074534161490683229816) (Tr.node (324074074074074074074074075)
    (Tr.node (-173611111111111111111111111) branch7196 .nil) (Tr.node (0) branch6011 .nil))
    (Tr.node (0) (Tr.node (228102189781021897810218978) .nil .nil) (Tr.node (0) branch5029
    branch8991))) (Tr.node (0) (Tr.node (347222222222222222222222223) (Tr.node
    (289351851851851851851851851) branch6547 .nil) (Tr.node (0) branch5417 branch9626)) (Tr.node
    (0) (Tr.node (0) branch5157 .nil) (Tr.node (0) branch4423 branch8590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `837661453470276999688764400`. -/
def branch9628 : Tr ℤ :=
  (Tr.node (837661453470276999688764400) (Tr.node (550474254742547425474254743) (Tr.node
    (339305103148751357220412595) .nil (Tr.node (0) branch6217 .nil)) (Tr.node (0) (Tr.node
    (228658536585365853658536585) branch7206 .nil) (Tr.node (0) branch5221 branch9233))) (Tr.node
    (0) (Tr.node (-345130522088353413654618475) (Tr.node (0) branch7167 .nil) (Tr.node (0)
    branch4867 .nil)) (Tr.node (0) (Tr.node (-318877551020408163265306122) branch6604 .nil)
    (Tr.node (0) branch4478 branch8592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9629 : Tr ℤ :=
  (Tr.node (0) (Tr.node (676406926406926406926406928) (Tr.node (-368265993265993265993265994)
    (Tr.node (-275330396475770925110132158) branch5607 .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7014 .nil) (Tr.node (0) .nil branch9009))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-240384615384615384615384615) branch7395 .nil) (Tr.node (0) branch5420
    branch9430)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch5682 .nil) (Tr.node
    (0) branch4425 branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9630 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-421626984126984126984126985) (Tr.node (-310019841269841269841269841)
    (Tr.node (248015873015873015873015873) branch7561 .nil) (Tr.node (0) branch6014 .nil))
    (Tr.node (0) (Tr.node (-270953757225433526011560693) branch7016 .nil) (Tr.node (0) .nil
    branch9236))) (Tr.node (0) (Tr.node (-372023809523809523809523811) (Tr.node
    (228519195612431444241316270) .nil .nil) (Tr.node (0) branch4968 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch6606 .nil) (Tr.node (0) branch4638 branch8595))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868298708372237784002489889`. -/
def branch9631 : Tr ℤ :=
  (Tr.node (868298708372237784002489889) (Tr.node (0) (Tr.node (-311609686609686609686609687)
    (Tr.node (-255102040816326530612244897) branch7925 .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) branch7209 .nil) (Tr.node (0) branch5226 branch8806)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-293427230046948356807511737) branch6593 .nil) (Tr.node
    (0) branch5221 .nil)) (Tr.node (0) (Tr.node (-314597315436241610738255034) branch5265 .nil)
    (Tr.node (0) branch4640 branch8790))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9632 : Tr ℤ :=
  (Tr.node (0) (Tr.node (698953823953823953823953825) (Tr.node (-347222222222222222222222222)
    (Tr.node (0) branch7995 .nil) (Tr.node (0) branch4715 .nil)) (Tr.node (0) (Tr.node
    (-223214285714285714285714286) branch7018 .nil) (Tr.node (0) branch4829 branch9013)))
    (Tr.node (0) (Tr.node (-415157004830917874396135267) (Tr.node (226449275362318840579710145)
    branch7398 .nil) (Tr.node (0) branch5422 .nil)) (Tr.node (0) (Tr.node
    (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-758636788048552754435107380`. -/
def branch9633 : Tr ℤ :=
  (Tr.node (-758636788048552754435107380) (Tr.node (0) (Tr.node (297619047619047619047619048)
    (Tr.node (-161498708010335917312661498) branch8180 .nil) (Tr.node (0) branch6222 .nil))
    (Tr.node (0) (Tr.node (250000000000000000000000000) branch7212 .nil) (Tr.node (0) branch4528
    .nil))) (Tr.node (0) (Tr.node (-411184210526315789473684211) (Tr.node
    (-299043062200956937799043062) branch6060 .nil) (Tr.node (0) .nil branch9097)) (Tr.node (0)
    (Tr.node (322997416020671834625322997) branch6610 .nil) (Tr.node (0) branch4644
    branch8599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9634 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1185009540050524254621309398) (Tr.node (1466259138784855353316354019)
    (Tr.node (-824543998886104149262044001) branch9428 branch9623) (Tr.node (0) branch9230
    branch9625)) (Tr.node (0) (Tr.node (0) branch9231 branch9627) (Tr.node (0) branch9628
    branch9629))) (Tr.node (0) (Tr.node (-1103486774387761586546023927) (Tr.node (0) branch9432
    branch9630) (Tr.node (0) branch9631 branch9632)) (Tr.node (0) (Tr.node
    (1319443630235731456525376813) branch9434 branch8792) (Tr.node (0) branch9633 branch9435))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9635 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-105663567202028740490278951) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9636 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-614872685185185185185185186) (Tr.node (-326980568011958146487294470)
    (Tr.node (195618153364632237871674491) branch8184 .nil) (Tr.node (0) branch6020 .nil))
    (Tr.node (0) (Tr.node (233208955223880597014925373) .nil .nil) (Tr.node (0) branch5037
    branch9241))) (Tr.node (0) (Tr.node (341021825396825396825396827) (Tr.node
    (-301204819277108433734939759) branch7599 .nil) (Tr.node (0) branch5621 branch9635)) (Tr.node
    (0) (Tr.node (0) branch5436 .nil) (Tr.node (0) branch4458 branch8602))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9637 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-546262808921036769138034962) (Tr.node (376506024096385542168674699)
    (Tr.node (0) branch6660 .nil) .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil
    .nil) (Tr.node (0) branch4705 branch9021))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-313283208020050125313283208) branch7367 .nil) (Tr.node (0) .nil branch8655)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) branch6416 .nil) (Tr.node (0) branch4433
    branch8604))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9638 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-73789846517119244391971664) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9639 : Tr ℤ :=
  (Tr.node (0) (Tr.node (559807256235827664399092972) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) branch8003 .nil) (Tr.node (0) branch6023 .nil)) (Tr.node (0)
    (Tr.node (252695417789757412398921833) branch6871 .nil) (Tr.node (0) branch5041 branch9023)))
    (Tr.node (0) (Tr.node (353652263374485596707818931) (Tr.node (162760416666666666666666666)
    branch7602 .nil) (Tr.node (0) branch5624 branch9638)) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-627988909238909238909238912`. -/
def branch9640 : Tr ℤ :=
  (Tr.node (-627988909238909238909238912) (Tr.node (-455097087378640776699029128) (Tr.node
    (-315656565656565656565656566) (Tr.node (-198412698412698412698412698) branch8186 .nil)
    (Tr.node (0) branch6229 .nil)) (Tr.node (0) (Tr.node (0) branch7219 .nil) (Tr.node (0)
    branch5234 branch9247))) (Tr.node (0) (Tr.node (-405092592592592592592592592) (Tr.node
    (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5626 .nil)) (Tr.node (0) (Tr.node
    (277366863905325443786982249) branch6614 .nil) (Tr.node (0) branch4651 branch8796))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9641 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (348883572567783094098883573) (Tr.node
    (205930807248764415156507413) branch7110 .nil) .nil) (Tr.node (0) (Tr.node
    (238549618320610687022900763) branch7026 .nil) (Tr.node (0) branch4840 branch8644))) (Tr.node
    (0) (Tr.node (389739229024943310657596373) (Tr.node (231481481481481481481481482) branch5903
    .nil) (Tr.node (0) .nil branch9439)) (Tr.node (0) (Tr.node (356125356125356125356125356)
    branch6418 .nil) (Tr.node (0) branch4438 branch8381))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9642 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-106022052586938083121289228) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9643 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-416993720565149136577708009) (Tr.node (311609686609686609686609687)
    (Tr.node (252525252525252525252525252) branch8006 .nil) (Tr.node (0) branch6026 .nil))
    (Tr.node (0) (Tr.node (0) branch7029 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-434027777777777777777777778) (Tr.node (287356321839080459770114942) branch6788
    .nil) (Tr.node (0) branch4686 branch9642)) (Tr.node (0) (Tr.node
    (316722972972972972972972973) branch6616 .nil) (Tr.node (0) .nil branch8608))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9644 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-310283687943262411347517730) (Tr.node
    (144675925925925925925925925) branch7077 .nil) .nil) (Tr.node (0) (Tr.node
    (-258264462809917355371900827) branch7221 .nil) (Tr.node (0) branch5239 branch8644)))
    (Tr.node (0) (Tr.node (-426413255360623781676413256) (Tr.node (243664717348927875243664717)
    branch5921 .nil) .nil) (Tr.node (0) (Tr.node (313283208020050125313283208) branch6618 .nil)
    (Tr.node (0) branch4654 branch8800))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9645 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-70382882882882882882882882) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9646 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-575396825396825396825396827) (Tr.node (384378843788437884378843789)
    (Tr.node (-272331154684095860566448801) .nil .nil) (Tr.node (0) branch6028 .nil)) (Tr.node
    (0) (Tr.node (-283232628398791540785498489) branch7032 .nil) (Tr.node (0) branch4844
    branch8666))) (Tr.node (0) (Tr.node (374455337690631808278867104) (Tr.node (0) branch7412
    .nil) (Tr.node (0) branch5285 branch9645)) (Tr.node (0) (Tr.node
    (-252016129032258064516129032) branch5839 .nil) (Tr.node (0) branch4441 branch8384))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `685524575327206906154274576`. -/
def branch9647 : Tr ℤ :=
  (Tr.node (685524575327206906154274576) (Tr.node (-498188405797101449275362321) (Tr.node
    (367647058823529411764705883) (Tr.node (231910946196660482374768089) branch8193 .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) branch7223 .nil) (Tr.node (0) branch4867
    branch9441))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 .nil)) (Tr.node (0)
    (Tr.node (254065040650406504065040650) branch6824 .nil) (Tr.node (0) branch4492
    branch8802))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9648 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539684) (Tr.node (301308539944903581267217631)
    (Tr.node (0) branch4764 .nil) (Tr.node (0) branch6031 .nil)) (Tr.node (0) (Tr.node
    (-276548672566371681415929204) branch7034 .nil) (Tr.node (0) branch5045 branch8448)))
    (Tr.node (0) (Tr.node (0) (Tr.node (283446712018140589569160997) branch6209 .nil) (Tr.node
    (0) branch5436 branch8463)) (Tr.node (0) (Tr.node (340599455040871934604904632) branch5880
    .nil) (Tr.node (0) branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1963054500146405882217344775`. -/
def branch9649 : Tr ℤ :=
  (Tr.node (-1963054500146405882217344775) (Tr.node (2200485020372553859211032502) (Tr.node
    (1401253245461677278093714509) (Tr.node (1076649958228905597326649959) branch8794 branch9636)
    (Tr.node (0) branch9244 branch9637)) (Tr.node (0) (Tr.node (1084327770183033340928077776)
    branch9437 branch9639) (Tr.node (0) branch9640 branch9641))) (Tr.node (0) (Tr.node
    (1567218086990894246224222028) (Tr.node (1053968570415938836991468574) branch9249 branch9643)
    (Tr.node (0) branch9644 branch9646)) (Tr.node (0) (Tr.node (-786078882875415803661715558)
    branch9647 branch9648) (Tr.node (0) branch9443 branch9445))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9650 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-504032258064516129032258066) (Tr.node (-325520833333333333333333334)
    (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node
    (0) (Tr.node (-268624641833810888252148997) branch6425 .nil) (Tr.node (0) branch5048
    branch9256))) (Tr.node (0) (Tr.node (413359788359788359788359789) .nil (Tr.node (0)
    branch5634 branch9227)) (Tr.node (0) (Tr.node (315656565656565656565656565) .nil .nil)
    (Tr.node (0) branch4657 branch8614))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9651 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-107296137339055793991416309) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9652 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-714521919879062736205593350) (Tr.node (324074074074074074074074075)
    (Tr.node (203252032520325203252032520) branch7578 .nil) (Tr.node (0) branch5020 .nil))
    (Tr.node (0) (Tr.node (-281531531531531531531531532) .nil .nil) (Tr.node (0) branch5050
    branch9035))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7419 .nil) (Tr.node (0) branch5441
    branch9651)) (Tr.node (0) (Tr.node (0) branch6430 .nil) (Tr.node (0) branch4448
    branch8393))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9653 : Tr ℤ :=
  (Tr.node (0) (Tr.node (97580015612802498048399687) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9654 : Tr ℤ :=
  (Tr.node (0) (Tr.node (546647230320699708454810496) (Tr.node (315656565656565656565656566)
    (Tr.node (0) branch6833 .nil) (Tr.node (0) branch6037 .nil)) (Tr.node (0) (Tr.node (0)
    branch7040 .nil) (Tr.node (0) .nil branch9037))) (Tr.node (0) (Tr.node
    (444932998324958123953098828) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0)
    branch5275 branch9653)) (Tr.node (0) (Tr.node (281531531531531531531531532) branch6626 .nil)
    (Tr.node (0) .nil branch8616))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9655 : Tr ℤ :=
  (Tr.node (0) (Tr.node (482804232804232804232804235) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) branch7581 .nil) (Tr.node (0) branch5037 .nil)) (Tr.node (0)
    (Tr.node (274122807017543859649122807) branch6325 .nil) (Tr.node (0) branch4856 branch9040)))
    (Tr.node (0) (Tr.node (-430764411027568922305764411) (Tr.node (-224014336917562724014336917)
    branch7422 .nil) (Tr.node (0) branch4834 branch9451)) (Tr.node (0) (Tr.node
    (-359195402298850574712643678) .nil .nil) (Tr.node (0) branch4450 branch8397))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9656 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (359195402298850574712643678) (Tr.node
    (-182215743440233236151603498) branch8018 .nil) .nil) (Tr.node (0) (Tr.node
    (260416666666666666666666667) branch7044 .nil) (Tr.node (0) branch4642 branch8644))) (Tr.node
    (0) (Tr.node (-374455337690631808278867104) (Tr.node (-305623471882640586797066014)
    branch5880 .nil) (Tr.node (0) .nil branch9122)) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) branch6629 .nil) (Tr.node (0) branch4452 branch8618))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `847763347763347763347763351`. -/
def branch9657 : Tr ℤ :=
  (Tr.node (847763347763347763347763351) (Tr.node (-446428571428571428571428573) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) branch8201 .nil) (Tr.node (0) branch5244 .nil))
    (Tr.node (0) (Tr.node (-259695290858725761772853186) branch7234 .nil) (Tr.node (0) branch5252
    branch9262))) (Tr.node (0) (Tr.node (375859106529209621993127148) (Tr.node
    (-200320512820512820512820512) branch7618 .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4664 branch8816))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9658 : Tr ℤ :=
  (Tr.node (0) (Tr.node (661375661375661375661375663) (Tr.node (-362769485903814262023217248)
    (Tr.node (-210437710437710437710437710) branch6383 .nil) (Tr.node (0) branch6040 .nil))
    (Tr.node (0) (Tr.node (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859
    .nil))) (Tr.node (0) (Tr.node (-492680180180180180180180181) (Tr.node
    (208333333333333333333333333) branch7426 .nil) (Tr.node (0) branch5278 branch8991)) (Tr.node
    (0) (Tr.node (326655052264808362369337979) branch6046 .nil) (Tr.node (0) .nil branch8401))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9659 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-105485232067510548523206751) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-781625781625781625781625784`. -/
def branch9660 : Tr ℤ :=
  (Tr.node (-781625781625781625781625784) (Tr.node (0) (Tr.node (282622739018087855297157623)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) branch6046 .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7622 .nil) (Tr.node (0) branch5642
    branch9659)) (Tr.node (0) (Tr.node (-324394463667820069204152249) branch6597 .nil) (Tr.node
    (0) branch4668 branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9661 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2429473262267064956019298832) (Tr.node (-972298958510633333363783784)
    (Tr.node (-1302015346526037315510999726) branch9447 branch9650) (Tr.node (0) branch8808
    branch9652)) (Tr.node (0) (Tr.node (-832021959058299910430236247) branch9449 branch9654)
    (Tr.node (0) branch9450 branch9655))) (Tr.node (0) (Tr.node (-1280052394421546864640683949)
    (Tr.node (-652602149312675628465102152) branch9453 branch9656) (Tr.node (0) branch9657
    branch9658)) (Tr.node (0) (Tr.node (0) branch9265 branch9045) (Tr.node (0) branch9660
    branch9458))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9662 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-105618926911702577101816645) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9663 : Tr ℤ :=
  (Tr.node (0) (Tr.node (568181818181818181818181819) (Tr.node (-326249067859806114839671887)
    (Tr.node (-198412698412698412698412698) branch6888 .nil) (Tr.node (0) branch6046 .nil))
    (Tr.node (0) (Tr.node (266524520255863539445628997) branch7238 .nil) (Tr.node (0) branch5025
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-300842358604091456077015643) branch7625 .nil)
    (Tr.node (0) branch5223 branch9662)) (Tr.node (0) (Tr.node (0) branch4759 .nil) (Tr.node (0)
    .nil branch8624))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9664 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-73356807511737089201877934) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9665 : Tr ℤ :=
  (Tr.node (0) (Tr.node (612289186507936507936507938) (Tr.node (-325520833333333333333333334)
    (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch6049 .nil)) (Tr.node (0)
    (Tr.node (-279433681073025335320417287) branch7051 .nil) (Tr.node (0) branch4878
    branch9049))) (Tr.node (0) (Tr.node (376918859649122807017543861) (Tr.node (0) branch6156
    .nil) (Tr.node (0) .nil branch9664)) (Tr.node (0) (Tr.node (318877551020408163265306122)
    branch6443 .nil) (Tr.node (0) branch4462 branch8626))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-610208422708422708422708424`. -/
def branch9666 : Tr ℤ :=
  (Tr.node (-610208422708422708422708424) (Tr.node (542534722222222222222222223) (Tr.node
    (-378787878787878787878787879) (Tr.node (-248262164846077457795431976) branch8410 .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) branch6784 .nil) (Tr.node (0) branch5261
    branch9462))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) branch6949
    .nil) (Tr.node (0) branch5837 .nil)) (Tr.node (0) (Tr.node (289351851851851851851851852)
    branch6848 .nil) (Tr.node (0) branch4867 branch8826))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9667 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-106337728626116546150574223) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9668 : Tr ℤ :=
  (Tr.node (0) (Tr.node (591422466422466422466422467) (Tr.node (-338360402165506573859242073)
    (Tr.node (0) branch8025 .nil) .nil) (Tr.node (0) (Tr.node (262605042016806722689075630)
    branch7053 .nil) (Tr.node (0) branch4977 branch9051))) (Tr.node (0) (Tr.node
    (419061302681992337164750958) (Tr.node (-306748466257668711656441717) branch6900 .nil)
    (Tr.node (0) branch5646 branch9667)) (Tr.node (0) (Tr.node (-277777777777777777777777777)
    branch6273 .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9669 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-452898550724637681159420290) (Tr.node (337108953613807982740021575)
    (Tr.node (224014336917562724014336917) branch8211 .nil) (Tr.node (0) branch6251 .nil))
    (Tr.node (0) (Tr.node (0) branch7244 .nil) (Tr.node (0) .nil branch9178))) (Tr.node (0)
    (Tr.node (314789377289377289377289378) (Tr.node (221238938053097345132743362) branch7629
    .nil) (Tr.node (0) branch5648 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047)
    branch6637 .nil) (Tr.node (0) branch4672 branch8829))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9670 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-603563103563103563103563105) (Tr.node (-347222222222222222222222222)
    (Tr.node (-274423710208562019758507135) branch6367 .nil) (Tr.node (0) branch5839 .nil))
    (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4501 branch9053))) (Tr.node (0)
    (Tr.node (0) (Tr.node (229779411764705882352941176) .nil .nil) (Tr.node (0) branch5454 .nil))
    (Tr.node (0) (Tr.node (0) branch6445 .nil) (Tr.node (0) branch4467 branch8413))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9671 : Tr ℤ :=
  (Tr.node (0) (Tr.node (60916179337231968810916179) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9672 : Tr ℤ :=
  (Tr.node (0) (Tr.node (473484848484848484848484850) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) branch8028 .nil) (Tr.node (0) branch6053 .nil)) (Tr.node (0)
    (Tr.node (235552763819095477386934674) .nil .nil) (Tr.node (0) branch5063 branch9273)))
    (Tr.node (0) (Tr.node (335038986354775828460038987) (Tr.node (227686703096539162112932604)
    branch5880 .nil) (Tr.node (0) branch4510 branch9671)) (Tr.node (0) (Tr.node
    (-330687830687830687830687831) .nil .nil) (Tr.node (0) branch4675 branch8629))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-658809979930669585841999638`. -/
def branch9673 : Tr ℤ :=
  (Tr.node (-658809979930669585841999638) (Tr.node (-436046511627906976744186048) (Tr.node
    (270061728395061728395061729) (Tr.node (-254323499491353001017293997) branch6547 .nil)
    (Tr.node (0) branch6254 .nil)) (Tr.node (0) (Tr.node (0) branch6897 .nil) (Tr.node (0)
    branch4732 branch9275))) (Tr.node (0) (Tr.node (454876273653566229985443960) (Tr.node
    (270562770562770562770562770) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node
    (260416666666666666666666667) branch6639 .nil) (Tr.node (0) branch4677 branch8832))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9674 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-358312858312858312858312859) (Tr.node (0) branch8030 .nil)
    (Tr.node (0) branch5640 .nil)) (Tr.node (0) (Tr.node (258264462809917355371900827) branch7058
    .nil) (Tr.node (0) branch4573 branch9056))) (Tr.node (0) (Tr.node
    (465029761904761904761904763) (Tr.node (-237041719342604298356510746) branch7228 .nil)
    (Tr.node (0) .nil branch8991)) (Tr.node (0) (Tr.node (-325520833333333333333333333)
    branch5813 .nil) (Tr.node (0) branch4441 branch8416))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `736139866574649183344835522`. -/
def branch9675 : Tr ℤ :=
  (Tr.node (736139866574649183344835522) (Tr.node (454695767195767195767195768) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch6256 .nil)) (Tr.node (0) (Tr.node (-252355316285329744279946164) branch5695 .nil)
    (Tr.node (0) branch5265 branch9467))) (Tr.node (0) (Tr.node (-372023809523809523809523810)
    (Tr.node (0) branch6817 .nil) (Tr.node (0) branch5844 .nil)) (Tr.node (0) (Tr.node
    (-304878048780487804878048780) branch6470 .nil) (Tr.node (0) branch4874 branch8834))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9676 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-106700810926163038839095177) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9677 : Tr ℤ :=
  (Tr.node (0) (Tr.node (421626984126984126984126985) (Tr.node (324074074074074074074074075)
    (Tr.node (-267379679144385026737967914) branch7298 .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) (Tr.node (0) branch5066 branch9058))) (Tr.node (0)
    (Tr.node (0) (Tr.node (270562770562770562770562770) branch7635 .nil) (Tr.node (0) .nil
    branch9676)) (Tr.node (0) (Tr.node (-340290381125226860254083485) branch6450 .nil) (Tr.node
    (0) branch4471 branch8631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-653224904985468365750055894`. -/
def branch9678 : Tr ℤ :=
  (Tr.node (-653224904985468365750055894) (Tr.node (-610853909465020576131687243) (Tr.node
    (300068587105624142661179699) (Tr.node (193798449612403100775193798) branch8216 .nil) .nil)
    (Tr.node (0) (Tr.node (-263713080168776371308016878) .nil .nil) (Tr.node (0) branch5068
    branch8735))) (Tr.node (0) (Tr.node (-350407747196738022426095821) (Tr.node
    (-224014336917562724014336917) branch7637 .nil) (Tr.node (0) branch5653 branch8498)) (Tr.node
    (0) (Tr.node (0) branch6642 .nil) (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9679 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1545669240001759860545216452) (Tr.node (1401848964741906298834672906)
    (Tr.node (-714418320934611661428704037) branch9461 branch9663) (Tr.node (0) branch9270
    branch9665)) (Tr.node (0) (Tr.node (1150814747305975376150814751) branch9666 branch9668)
    (Tr.node (0) branch9669 branch9670))) (Tr.node (0) (Tr.node (1632853861070261700972389325)
    (Tr.node (978873717360559465822623722) branch9466 branch9672) (Tr.node (0) branch9673
    branch9674)) (Tr.node (0) (Tr.node (1255269624868963437158117411) branch9675 branch9677)
    (Tr.node (0) branch9678 branch9062))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-487159633501096915731062076`. -/
def branch9680 : Tr ℤ :=
  (Tr.node (-487159633501096915731062076) (Tr.node (424382716049382716049382717) (Tr.node
    (-369822485207100591715976331) (Tr.node (0) branch8422 .nil) (Tr.node (0) branch6453 .nil))
    (Tr.node (0) (Tr.node (0) branch7440 .nil) (Tr.node (0) branch5269 branch9471))) (Tr.node (0)
    (Tr.node (-408496732026143790849673202) (Tr.node (245098039215686274509803921) .nil .nil)
    (Tr.node (0) branch5392 .nil)) (Tr.node (0) (Tr.node (-295275590551181102362204725)
    branch6859 .nil) (Tr.node (0) branch4878 branch8839))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9681 : Tr ℤ :=
  (Tr.node (0) (Tr.node (98116169544740973312401883) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9682 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-253182870370370370370370371) (Tr.node
    (-183823529411764705882352941) branch8219 .nil) (Tr.node (0) branch6058 .nil)) (Tr.node (0)
    (Tr.node (-202922077922077922077922078) branch7061 .nil) (Tr.node (0) branch4501
    branch9280))) (Tr.node (0) (Tr.node (-363756613756613756613756614) (Tr.node
    (-302297460701330108827085852) branch7642 .nil) (Tr.node (0) .nil branch9681)) (Tr.node (0)
    (Tr.node (328083989501312335958005249) branch6646 .nil) (Tr.node (0) branch4682 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9683 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-107250107250107250107250107) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9684 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-556835637480798771121351768) (Tr.node (337577160493827160493827161)
    (Tr.node (-270855904658721560130010834) branch6547 .nil) (Tr.node (0) branch6060 .nil))
    (Tr.node (0) (Tr.node (-244140625000000000000000000) branch7063 .nil) (Tr.node (0) branch4528
    .nil))) (Tr.node (0) (Tr.node (-421626984126984126984126985) .nil (Tr.node (0) branch5461
    branch9683)) (Tr.node (0) (Tr.node (289351851851851851851851852) branch5265 .nil) (Tr.node
    (0) .nil branch8424))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9685 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-728818574213311055416318575) (Tr.node (-369198312236286919831223629)
    (Tr.node (0) branch8040 .nil) .nil) (Tr.node (0) (Tr.node (271739130434782608695652174)
    branch6470 .nil) (Tr.node (0) branch4882 branch9067))) (Tr.node (0) (Tr.node
    (389739229024943310657596373) (Tr.node (-173611111111111111111111111) branch7444 .nil)
    (Tr.node (0) branch5464 branch8699)) (Tr.node (0) (Tr.node (-330687830687830687830687830)
    branch5157 .nil) (Tr.node (0) branch4480 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9686 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-106157112526539278131634819) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9687 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539683) (Tr.node (319809941520467836257309942)
    (Tr.node (230627306273062730627306273) branch8042 .nil) (Tr.node (0) branch6065 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch5076 branch9288))) (Tr.node (0) (Tr.node
    (431910569105691056910569105) .nil (Tr.node (0) branch5663 branch9686)) (Tr.node (0) (Tr.node
    (-333037300177619893428063943) branch5422 .nil) (Tr.node (0) branch4482 branch8640))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-690559858481545228533180342`. -/
def branch9688 : Tr ℤ :=
  (Tr.node (-690559858481545228533180342) (Tr.node (554078014184397163120567377) (Tr.node
    (-312276945039257673090649537) (Tr.node (0) branch8225 .nil) (Tr.node (0) branch5244 .nil))
    (Tr.node (0) (Tr.node (0) branch7253 .nil) (Tr.node (0) branch5278 branch8602))) (Tr.node (0)
    (Tr.node (382965686274509803921568628) (Tr.node (283446712018140589569160997) branch7648
    .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node (-288018433179723502304147465)
    .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9689 : Tr ℤ :=
  (Tr.node (0) (Tr.node (89031339031339031339031339) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9690 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-662667410714285714285714287) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) branch8045 .nil) (Tr.node (0) branch4796 .nil)) (Tr.node (0)
    (Tr.node (-277777777777777777777777778) .nil .nil) (Tr.node (0) branch4817 branch9071)))
    (Tr.node (0) (Tr.node (-393757159221076746849942728) (Tr.node (0) branch7651 .nil) (Tr.node
    (0) branch5469 branch9689)) (Tr.node (0) (Tr.node (0) branch6461 .nil) (Tr.node (0) .nil
    branch8642))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9691 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-75757575757575757575757575) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1007220017636684303350970022`. -/
def branch9692 : Tr ℤ :=
  (Tr.node (1007220017636684303350970022) (Tr.node (446428571428571428571428573) (Tr.node
    (346068660022148394241417497) (Tr.node (-259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch6070 .nil)) (Tr.node (0) (Tr.node (242248062015503875968992248) branch5869 .nil)
    (Tr.node (0) .nil branch9292))) (Tr.node (0) (Tr.node (-354747162022703818369453046) (Tr.node
    (0) branch7653 .nil) (Tr.node (0) branch5667 branch9691)) (Tr.node (0) (Tr.node
    (269396551724137931034482759) branch6656 .nil) (Tr.node (0) branch4691 branch8644))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9693 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1741872028136185003776301954) (Tr.node (-956496586737458788977000492)
    (Tr.node (1048809813886568272533184817) branch9680 branch9682) (Tr.node (0) branch9283
    branch9684)) (Tr.node (0) (Tr.node (0) branch9474 branch9066) (Tr.node (0) branch9475
    branch9685))) (Tr.node (0) (Tr.node (0) (Tr.node (1073349013316118579276474016) branch9287
    branch9687) (Tr.node (0) branch9688 branch9478)) (Tr.node (0) (Tr.node
    (-833449069634885217484980653) branch9291 branch9690) (Tr.node (0) branch9692 branch9480))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-479365079365079365079365081`. -/
def branch9694 : Tr ℤ :=
  (Tr.node (-479365079365079365079365081) (Tr.node (523915187376725838264299803) (Tr.node
    (-274122807017543859649122807) (Tr.node (183553597650513950073421439) branch8438 .nil)
    (Tr.node (0) branch6466 .nil)) (Tr.node (0) (Tr.node (-195312500000000000000000000) .nil
    .nil) (Tr.node (0) branch5474 branch9482))) (Tr.node (0) (Tr.node
    (-382764654418197725284339458) (Tr.node (-279955207166853303471444568) branch6817 .nil)
    (Tr.node (0) branch5859 .nil)) (Tr.node (0) (Tr.node (0) branch6869 .nil) (Tr.node (0)
    branch4891 branch8851))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9695 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-88778409090909090909090909) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9696 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-663442460317460317460317461) (Tr.node (325520833333333333333333334)
    (Tr.node (0) branch7345 .nil) (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node (0)
    branch7075 .nil) (Tr.node (0) branch5081 branch9077))) (Tr.node (0) (Tr.node
    (374455337690631808278867104) (Tr.node (-313676286072772898368883312) branch7455 .nil)
    (Tr.node (0) branch5477 branch9695)) (Tr.node (0) (Tr.node (-300480769230769230769230769)
    branch5449 .nil) (Tr.node (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9697 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-438687035507844756399669697) (Tr.node (0) (Tr.node
    (257201646090534979423868312) branch6524 .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0)
    (Tr.node (-248015873015873015873015873) branch7077 .nil) (Tr.node (0) branch5084 .nil)))
    (Tr.node (0) (Tr.node (440505804311774461028192372) (Tr.node (-307503075030750307503075030)
    branch7426 .nil) (Tr.node (0) branch5479 branch8739)) (Tr.node (0) (Tr.node
    (315656565656565656565656565) branch6663 .nil) (Tr.node (0) .nil branch8650))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9698 : Tr ℤ :=
  (Tr.node (0) (Tr.node (97125097125097125097125097) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9699 : Tr ℤ :=
  (Tr.node (0) (Tr.node (571871310507674144037780403) (Tr.node (-333714721586575133485888635)
    (Tr.node (144675925925925925925925925) branch7776 .nil) (Tr.node (0) branch6079 .nil))
    (Tr.node (0) (Tr.node (254065040650406504065040650) .nil .nil) (Tr.node (0) branch4730
    branch9300))) (Tr.node (0) (Tr.node (-372023809523809523809523811) (Tr.node (0) branch6932
    .nil) (Tr.node (0) branch5672 branch9698)) (Tr.node (0) (Tr.node (0) branch5436 .nil)
    (Tr.node (0) branch4701 branch8655))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `891116680590364800891116682`. -/
def branch9700 : Tr ℤ :=
  (Tr.node (891116680590364800891116682) (Tr.node (411184210526315789473684211) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) (Tr.node (0) branch6273 .nil)) (Tr.node
    (0) (Tr.node (239158163265306122448979592) branch6547 .nil) (Tr.node (0) branch4686
    branch9302))) (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node (0) branch7869
    .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node (-244140625000000000000000000)
    branch6668 .nil) (Tr.node (0) branch4703 branch8666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9701 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-688932980599647266313932982) (Tr.node (-360082304526748971193415638)
    (Tr.node (257731958762886597938144329) branch8055 .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch6425 .nil) (Tr.node (0) branch4897 branch9083))) (Tr.node
    (0) (Tr.node (0) (Tr.node (197784810126582278481012658) branch7462 .nil) (Tr.node (0) .nil
    branch9262)) (Tr.node (0) (Tr.node (-351782363977485928705440900) branch6174 .nil) (Tr.node
    (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9702 : Tr ℤ :=
  (Tr.node (0) (Tr.node (80076873798846893017296604) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9703 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-459956709956709956709956712) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) branch8057 .nil) (Tr.node (0) branch6083 .nil)) (Tr.node (0)
    (Tr.node (-276957163958641063515509601) branch7085 .nil) (Tr.node (0) branch5089
    branch8629))) (Tr.node (0) (Tr.node (-391069397042093287827076224) (Tr.node
    (-219298245614035087719298245) branch6470 .nil) (Tr.node (0) branch4891 branch9702)) (Tr.node
    (0) (Tr.node (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4495 branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9704 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-105351875263379688158449220) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9705 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-475888324873096446700507614) (Tr.node (-321927888153053715967623252)
    (Tr.node (243664717348927875243664717) branch8237 .nil) (Tr.node (0) branch5760 .nil))
    (Tr.node (0) (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4452 branch9304))) (Tr.node (0)
    (Tr.node (408026113671274961597542243) (Tr.node (-298685782556750298685782556) .nil .nil)
    (Tr.node (0) branch4686 branch9704)) (Tr.node (0) (Tr.node (306372549019607843137254902) .nil
    .nil) (Tr.node (0) branch4413 branch8659))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1906973510448051503138652301`. -/
def branch9706 : Tr ℤ :=
  (Tr.node (-1906973510448051503138652301) (Tr.node (2132817600061896504794855745) (Tr.node
    (1439144559394657877740980823) (Tr.node (0) branch9694 branch9295) (Tr.node (0) branch8854
    branch9696)) (Tr.node (0) (Tr.node (-699393334627252755907726672) branch9485 branch9697)
    (Tr.node (0) branch9486 branch9488))) (Tr.node (0) (Tr.node (-878509701986832652341640322)
    (Tr.node (-713932845263530467105442284) branch9081 branch9699) (Tr.node (0) branch9700
    branch9701)) (Tr.node (0) (Tr.node (0) branch9491 branch9703) (Tr.node (0) branch9705
    branch9493))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9707 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-506756756756756756756756759) (Tr.node (315656565656565656565656566)
    (Tr.node (253036437246963562753036437) branch8240 .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) branch7088 .nil) (Tr.node (0) branch4813 branch9307))) (Tr.node
    (0) (Tr.node (0) (Tr.node (-303030303030303030303030303) branch7666 .nil) (Tr.node (0)
    branch5678 branch8498)) (Tr.node (0) (Tr.node (0) branch5380 .nil) (Tr.node (0) branch4584
    branch8662))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `820059891240446796002351560`. -/
def branch9708 : Tr ℤ :=
  (Tr.node (820059891240446796002351560) (Tr.node (0) (Tr.node (294018817204301075268817204)
    (Tr.node (-175070028011204481792717086) branch7571 .nil) (Tr.node (0) branch6278 .nil))
    (Tr.node (0) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch5297
    branch9309))) (Tr.node (0) (Tr.node (368265993265993265993265994) (Tr.node
    (277777777777777777777777777) branch7877 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6675
    .nil) (Tr.node (0) branch4710 branch8865))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9709 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-343137254901960784313725491) (Tr.node
    (200000000000000000000000000) branch6176 .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0)
    (Tr.node (240384615384615384615384615) branch7092 .nil) (Tr.node (0) branch4942 branch9095)))
    (Tr.node (0) (Tr.node (-385802469135802469135802470) (Tr.node (257201646090534979423868312)
    branch7670 .nil) (Tr.node (0) .nil branch8991)) (Tr.node (0) (Tr.node
    (-306372549019607843137254901) branch5768 .nil) (Tr.node (0) branch4503 branch8664))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9710 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-528617773143320588576063029) (Tr.node (-371077184054283290924512298)
    (Tr.node (-217013888888888888888888888) branch8064 .nil) (Tr.node (0) branch5880 .nil))
    (Tr.node (0) (Tr.node (-239463601532567049808429118) branch6885 .nil) (Tr.node (0) branch4907
    .nil))) (Tr.node (0) (Tr.node (500235404896421845574387948) (Tr.node
    (223214285714285714285714286) .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-359884836852207293666026872) branch5682 .nil) (Tr.node (0) .nil branch8457))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `702908478206097253716301337`. -/
def branch9711 : Tr ℤ :=
  (Tr.node (702908478206097253716301337) (Tr.node (0) (Tr.node (-377263581488933601609657948)
    (Tr.node (-154320987654320987654320987) branch6512 .nil) (Tr.node (0) branch5265 .nil))
    (Tr.node (0) (Tr.node (-249003984063745019920318725) branch6888 .nil) (Tr.node (0) branch5302
    branch9502))) (Tr.node (0) (Tr.node (0) (Tr.node (262605042016806722689075630) branch7879
    .nil) .nil) (Tr.node (0) (Tr.node (0) branch6367 .nil) (Tr.node (0) branch4909 branch8869))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9712 : Tr ℤ :=
  (Tr.node (0) (Tr.node (79668578712555768005098789) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9713 : Tr ℤ :=
  (Tr.node (0) (Tr.node (525210084033613445378151262) (Tr.node (360438292964244521337946944)
    (Tr.node (-264550264550264550264550264) .nil .nil) (Tr.node (0) branch6090 .nil)) (Tr.node
    (0) (Tr.node (-208333333333333333333333333) branch5436 .nil) (Tr.node (0) branch5098
    branch9097))) (Tr.node (0) (Tr.node (353652263374485596707818931) (Tr.node (0) branch7568
    .nil) (Tr.node (0) branch5682 branch9712)) (Tr.node (0) (Tr.node
    (-334224598930481283422459893) branch6679 .nil) (Tr.node (0) branch4505 branch8668))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `837466931216931216931216933`. -/
def branch9714 : Tr ℤ :=
  (Tr.node (837466931216931216931216933) (Tr.node (537367724867724867724867726) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) branch7077 .nil) (Tr.node (0) branch6288 .nil))
    (Tr.node (0) (Tr.node (0) branch7272 .nil) (Tr.node (0) branch5304 .nil))) (Tr.node (0)
    (Tr.node (393518518518518518518518519) (Tr.node (-212585034013605442176870748) branch7676
    .nil) (Tr.node (0) branch5684 .nil)) (Tr.node (0) (Tr.node (-316188870151770657672849915)
    branch6174 .nil) (Tr.node (0) .nil branch8872))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9715 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713365243004418262150220915) (Tr.node (317028985507246376811594204)
    (Tr.node (205254515599343185550082101) branch7341 .nil) (Tr.node (0) branch5640 .nil))
    (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-419719169719169719169719171) (Tr.node (230343980343980343980343981) branch7473 .nil)
    (Tr.node (0) branch5493 branch9506)) (Tr.node (0) (Tr.node (0) branch6482 .nil) (Tr.node (0)
    branch4406 branch8461))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9716 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-471384205856255545696539487) (Tr.node (-349720223820943245403677059)
    (Tr.node (224014336917562724014336917) branch6233 .nil) (Tr.node (0) branch6046 .nil))
    (Tr.node (0) (Tr.node (0) branch7097 .nil) (Tr.node (0) branch5102 branch8393))) (Tr.node (0)
    (Tr.node (434027777777777777777777777) (Tr.node (-312109862671660424469413233) .nil .nil)
    (Tr.node (0) branch5278 branch9120)) (Tr.node (0) (Tr.node (-344036697247706422018348624)
    .nil .nil) (Tr.node (0) branch4510 branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9717 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2687681607667854335916262469) (Tr.node (0) (Tr.node
    (-763513315452373624118776475) branch9496 branch9707) (Tr.node (0) branch9708 branch9497))
    (Tr.node (0) (Tr.node (-928534689767038932635851767) branch9499 branch9709) (Tr.node (0)
    branch9500 branch9710))) (Tr.node (0) (Tr.node (-1232350959430671314903946208) (Tr.node
    (-1446949975497907828734896408) branch9711 branch9713) (Tr.node (0) branch9714 branch9715))
    (Tr.node (0) (Tr.node (-857656420656528092618750526) branch9314 branch9716) (Tr.node (0)
    branch9316 branch9509))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9718 : Tr ℤ :=
  (Tr.node (0) (Tr.node (99561927518916766228594185) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9719 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325884543761638733705772813) (Tr.node
    (195312500000000000000000000) branch8253 .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0)
    (Tr.node (255102040816326530612244898) .nil .nil) (Tr.node (0) branch5106 .nil))) (Tr.node
    (0) (Tr.node (-358633281168492436098069902) (Tr.node (0) branch7682 .nil) (Tr.node (0) .nil
    branch9718)) (Tr.node (0) (Tr.node (-297619047619047619047619047) branch6686 .nil) (Tr.node
    (0) branch4718 branch8674))))

end TernaryGoldbach.MinorArcs.SmallG2
