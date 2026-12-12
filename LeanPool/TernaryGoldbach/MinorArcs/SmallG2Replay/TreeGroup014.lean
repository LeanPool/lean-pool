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
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7560 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-631313131313131313131313134) (Tr.node (0) (Tr.node
    (227066303360581289736603088) .nil .nil) (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node
    (357142857142857142857142857) branch7175 .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (237642585551330798479087452) branch6367 .nil)
    (Tr.node (0) branch4732 .nil)) (Tr.node (0) (Tr.node (-352112676056338028169014085) .nil
    .nil) (Tr.node (0) branch4604 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-86805555555555555555555555`. -/
def branch7561 : Tr ℤ :=
  (Tr.node (-86805555555555555555555555) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7562 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-482625482625482625482625483) (Tr.node
    (256937307297019527235354573) .nil .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node
    (290697674418604651162790697) branch6985 .nil) .nil)) (Tr.node (0) (Tr.node
    (508860153256704980842911878) (Tr.node (-323624595469255663430420711) branch7561 .nil)
    (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667)
    branch6573 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2800770517690379842196814091`. -/
def branch7563 : Tr ℤ :=
  (Tr.node (-2800770517690379842196814091) (Tr.node (0) (Tr.node (-1048105177167221071548954076)
    (Tr.node (-809638593729502820411911325) branch7554 branch6766) (Tr.node (0) branch7555
    branch7168)) (Tr.node (0) (Tr.node (1301974554441659704817599558) branch7556 branch7170)
    (Tr.node (0) branch7357 branch7557))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1241732804232804232804232807) branch7559 branch7173) (Tr.node (0) branch7358 branch7560))
    (Tr.node (0) (Tr.node (1489002388125195142739002393) branch7360 branch7179) (Tr.node (0)
    branch7361 branch7562))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `783208020050125313283208020`. -/
def branch7564 : Tr ℤ :=
  (Tr.node (783208020050125313283208020) (Tr.node (533383534136546184738955824) (Tr.node
    (-371655104063429137760158573) (Tr.node (-153186274509803921568627450) .nil .nil) (Tr.node
    (0) branch6576 .nil)) (Tr.node (0) (Tr.node (-328731097961867192636423405) .nil .nil)
    (Tr.node (0) branch5392 .nil))) (Tr.node (0) (Tr.node (-355113636363636363636363636) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5983 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `114626318202659330582301696`. -/
def branch7565 : Tr ℤ :=
  (Tr.node (114626318202659330582301696) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7566 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (434027777777777777777777778)
    .nil (Tr.node (0) branch5375 .nil)) (Tr.node (0) (Tr.node (-376222723852520692249811888)
    branch7184 .nil) (Tr.node (0) branch5195 .nil))) (Tr.node (0) (Tr.node
    (486111111111111111111111112) (Tr.node (-315457413249211356466876971) branch7565 .nil)
    (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node (248015873015873015873015873) .nil .nil)
    (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `889314058956916099773242633`. -/
def branch7567 : Tr ℤ :=
  (Tr.node (889314058956916099773242633) (Tr.node (-492831541218637992831541219) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) .nil .nil) (Tr.node (0) branch5130 .nil)) (Tr.node
    (0) (Tr.node (310559006211180124223602484) branch6190 .nil) .nil)) (Tr.node (0) (Tr.node
    (368265993265993265993265994) (Tr.node (214776632302405498281786941) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-308641975308641975308641975) .nil .nil) (Tr.node (0) branch5000
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `131578947368421052631578947`. -/
def branch7568 : Tr ℤ :=
  (Tr.node (131578947368421052631578947) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7569 : Tr ℤ :=
  (Tr.node (0) (Tr.node (712481962481962481962481964) (Tr.node (477099236641221374045801526)
    (Tr.node (-276395798783858485351022664) .nil .nil) (Tr.node (0) branch4966 .nil)) (Tr.node
    (0) (Tr.node (-385505011565150346954510408) branch6991 .nil) (Tr.node (0) branch4764 .nil)))
    (Tr.node (0) (Tr.node (479714912280701754385964913) (Tr.node (0) branch7568 .nil) (Tr.node
    (0) branch5595 .nil)) (Tr.node (0) (Tr.node (-360230547550432276657060518) branch5760 .nil)
    (Tr.node (0) branch4611 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1037073780129335684891240449`. -/
def branch7570 : Tr ℤ :=
  (Tr.node (1037073780129335684891240449) (Tr.node (0) (Tr.node (403225806451612903225806451)
    (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch6386 .nil)) (Tr.node
    (0) (Tr.node (334224598930481283422459893) branch7370 .nil) (Tr.node (0) branch5095 .nil)))
    (Tr.node (0) (Tr.node (462962962962962962962962963) .nil (Tr.node (0) branch5779 .nil))
    (Tr.node (0) (Tr.node (300480769230769230769230769) branch6788 .nil) (Tr.node (0) branch4808
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `103648424543946932006633499`. -/
def branch7571 : Tr ℤ :=
  (Tr.node (103648424543946932006633499) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7572 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-648788927335640138408304499) (Tr.node (-468164794007490636704119850)
    (Tr.node (264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch5436
    .nil) (Tr.node (0) branch5003 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-318674314850223072020395156) branch7571 .nil) (Tr.node (0) branch5598 .nil)) (Tr.node (0)
    (Tr.node (-354777672658467360454115421) branch6580 .nil) (Tr.node (0) branch4616 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-137023842148533844889010687`. -/
def branch7573 : Tr ℤ :=
  (Tr.node (-137023842148533844889010687) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7574 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-584112149532710280373831779) (Tr.node (0) (Tr.node
    (260416666666666666666666666) .nil .nil) (Tr.node (0) branch6194 .nil)) (Tr.node (0) (Tr.node
    (-371747211895910780669144981) branch5760 .nil) (Tr.node (0) branch5202 .nil))) (Tr.node (0)
    (Tr.node (-505488157134604274985557481) (Tr.node (-212585034013605442176870748) branch7573
    .nil) (Tr.node (0) branch5395 .nil)) (Tr.node (0) (Tr.node (300480769230769230769230769) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7575 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (462962962962962962962962963) (Tr.node
    (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch4813 .nil)) (Tr.node (0)
    (Tr.node (360750360750360750360750360) branch6998 .nil) (Tr.node (0) branch4501 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (284090909090909090909090909) branch6476 .nil) .nil)
    (Tr.node (0) (Tr.node (365497076023391812865497076) branch6583 .nil) (Tr.node (0) branch4401
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7576 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3374026184955902613506964152) (Tr.node (-1017317694011716272573077099)
    (Tr.node (0) branch7564 branch7182) (Tr.node (0) branch7365 branch7566)) (Tr.node (0)
    (Tr.node (1385089044422926001873370298) branch7567 branch7187) (Tr.node (0) branch7368
    branch7569))) (Tr.node (0) (Tr.node (2158257102896514263777637726) (Tr.node
    (-928007303482072879793986687) branch7188 branch6787) (Tr.node (0) branch7570 branch7572))
    (Tr.node (0) (Tr.node (1630743921039973671552618925) branch7373 branch7574) (Tr.node (0)
    branch7376 branch7575))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4184779835177882201786248407`. -/
def branch7577 : Tr ℤ :=
  (Tr.node (4184779835177882201786248407) (Tr.node (-4328989890221651182467442917) (Tr.node
    (-3721214643351623212693453181) (Tr.node (4540491773582117181858673372) branch7391
    branch7403) (Tr.node (0) branch7415 branch7430)) (Tr.node (0) (Tr.node
    (-2517495810012959532017402096) branch7439 branch7453) (Tr.node (0) branch7468 branch7476)))
    (Tr.node (0) (Tr.node (-4546624173205177179936953697) (Tr.node
    (-3358983100402546117624336515) branch7490 branch7502) (Tr.node (0) branch7515 branch7527))
    (Tr.node (0) (Tr.node (0) branch7541 branch7553) (Tr.node (0) branch7563 branch7576))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `124875124875124875124875124`. -/
def branch7578 : Tr ℤ :=
  (Tr.node (124875124875124875124875124) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7579 : Tr ℤ :=
  (Tr.node (0) (Tr.node (545634920634920634920634922) (Tr.node (0) (Tr.node
    (238095238095238095238095238) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (295508274231678486997635933) branch5095 .nil) (Tr.node (0) branch5008 .nil))) (Tr.node (0)
    (Tr.node (-455729166666666666666666667) (Tr.node (225225225225225225225225225) branch7578
    .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4621 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `922619047619047619047619049`. -/
def branch7580 : Tr ℤ :=
  (Tr.node (922619047619047619047619049) (Tr.node (528381642512077294685990339) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) (Tr.node (0)
    branch5362 .nil)) (Tr.node (0) (Tr.node (318877551020408163265306122) branch5325 .nil)
    (Tr.node (0) branch5209 .nil))) (Tr.node (0) (Tr.node (-396286231884057971014492754) .nil
    (Tr.node (0) branch5640 .nil)) (Tr.node (0) (Tr.node (250000000000000000000000000) .nil .nil)
    (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-93005952380952380952380952`. -/
def branch7581 : Tr ℤ :=
  (Tr.node (-93005952380952380952380952) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7582 : Tr ℤ :=
  (Tr.node (0) (Tr.node (603070175438596491228070176) (Tr.node (395569620253164556962025317) .nil
    .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424) branch6425 .nil) (Tr.node (0)
    branch5013 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (283446712018140589569160997)
    branch7581 .nil) (Tr.node (0) branch4560 .nil)) (Tr.node (0) (Tr.node
    (-334821428571428571428571429) branch6325 .nil) (Tr.node (0) branch4408 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868331128747795414462081131`. -/
def branch7583 : Tr ℤ :=
  (Tr.node (868331128747795414462081131) (Tr.node (636990407673860911270983215) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) .nil .nil) (Tr.node (0)
    branch6203 .nil)) (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node
    (0) branch5212 .nil))) (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node
    (-294811320754716981132075471) branch4966 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6569
    .nil) (Tr.node (0) branch4626 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7584 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-426136363636363636363636364) .nil (Tr.node (0) branch5999
    .nil)) (Tr.node (0) (Tr.node (0) branch7006 .nil) (Tr.node (0) branch5016 .nil))) (Tr.node
    (0) (Tr.node (441919191919191919191919192) (Tr.node (252525252525252525252525252) branch6026
    .nil) (Tr.node (0) branch5607 .nil)) (Tr.node (0) (Tr.node (329815303430079155672823218)
    branch6591 .nil) (Tr.node (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7585 : Tr ℤ :=
  (Tr.node (0) (Tr.node (616039426523297491039426524) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6003 .nil)) (Tr.node (0)
    (Tr.node (-367647058823529411764705882) branch5760 .nil) (Tr.node (0) branch5020 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7122 .nil) (Tr.node (0) branch5409 .nil))
    (Tr.node (0) (Tr.node (-339673913043478260869565217) branch6176 .nil) (Tr.node (0) branch4415
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `72337962962962962962962962`. -/
def branch7586 : Tr ℤ :=
  (Tr.node (72337962962962962962962962) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `961356764928193499622071052`. -/
def branch7587 : Tr ℤ :=
  (Tr.node (961356764928193499622071052) (Tr.node (530478395061728395061728397) (Tr.node
    (-411184210526315789473684211) .nil (Tr.node (0) branch6209 .nil)) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) branch6217 .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (-434027777777777777777777778) (Tr.node (-297619047619047619047619047) branch7586
    .nil) (Tr.node (0) branch5611 .nil)) (Tr.node (0) (Tr.node (267094017094017094017094017)
    branch6597 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7588 : Tr ℤ :=
  (Tr.node (0) (Tr.node (760400313971742543171114602) (Tr.node (-478316326530612244897959183)
    (Tr.node (-172176308539944903581267217) .nil .nil) (Tr.node (0) branch5157 .nil)) (Tr.node
    (0) (Tr.node (-385802469135802469135802469) .nil .nil) (Tr.node (0) branch4823 .nil)))
    (Tr.node (0) (Tr.node (491352201257861635220125786) (Tr.node (308641975308641975308641975)
    branch6848 .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4417
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1871829394132500544702153649`. -/
def branch7589 : Tr ℤ :=
  (Tr.node (-1871829394132500544702153649) (Tr.node (0) (Tr.node (-1059476737930685299106351741)
    (Tr.node (-1377865961199294532627865964) branch7380 branch7579) (Tr.node (0) branch7381
    branch7383)) (Tr.node (0) (Tr.node (-1030679998607630186577555002) branch7580 branch7582)
    (Tr.node (0) branch7583 branch7386))) (Tr.node (0) (Tr.node (1883223471273589453289176988)
    (Tr.node (-828195861678004535147392293) branch7387 branch7584) (Tr.node (0) branch7388
    branch7009)) (Tr.node (0) (Tr.node (1244968921321260502547052261) branch7389 branch7585)
    (Tr.node (0) branch7587 branch7588))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-670561434450323339212228103`. -/
def branch7590 : Tr ℤ :=
  (Tr.node (-670561434450323339212228103) (Tr.node (454695767195767195767195768) (Tr.node
    (332446808510638297872340425) (Tr.node (-187687687687687687687687687) .nil .nil) (Tr.node (0)
    branch5869 .nil)) (Tr.node (0) (Tr.node (250501002004008016032064128) branch7204 .nil)
    (Tr.node (0) branch4448 .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (274122807017543859649122807) .nil .nil) (Tr.node (0) branch5799 .nil)) (Tr.node (0) (Tr.node
    (290247678018575851393188855) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7591 : Tr ℤ :=
  (Tr.node (0) (Tr.node (769927536231884057971014494) (Tr.node (416666666666666666666666667)
    (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch6011 .nil)) (Tr.node
    (0) (Tr.node (304136253041362530413625304) .nil .nil) (Tr.node (0) branch5029 .nil)))
    (Tr.node (0) (Tr.node (441919191919191919191919192) (Tr.node (289351851851851851851851851)
    branch6547 .nil) (Tr.node (0) branch5417 .nil)) (Tr.node (0) (Tr.node (0) branch5157 .nil)
    (Tr.node (0) branch4423 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `995953937130407718643012765`. -/
def branch7592 : Tr ℤ :=
  (Tr.node (995953937130407718643012765) (Tr.node (635162601626016260162601626) (Tr.node
    (407166123778501628664495114) .nil (Tr.node (0) branch6217 .nil)) (Tr.node (0) (Tr.node
    (304878048780487804878048780) branch7206 .nil) (Tr.node (0) branch5221 .nil))) (Tr.node (0)
    (Tr.node (-439257028112449799196787149) (Tr.node (0) branch7167 .nil) (Tr.node (0) branch4867
    .nil)) (Tr.node (0) (Tr.node (-318877551020408163265306122) branch6604 .nil) (Tr.node (0)
    branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-744047619047619047619047619`. -/
def branch7593 : Tr ℤ :=
  (Tr.node (-744047619047619047619047619) (Tr.node (0) (Tr.node (-375000000000000000000000000)
    (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node
    (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch5223 .nil)))
    (Tr.node (0) (Tr.node (-392025089605734767025089606) (Tr.node (-204248366013071895424836601)
    .nil .nil) (Tr.node (0) branch5801 .nil)) (Tr.node (0) (Tr.node (0) branch6810 .nil) (Tr.node
    (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-973462301587301587301587304`. -/
def branch7594 : Tr ℤ :=
  (Tr.node (-973462301587301587301587304) (Tr.node (-502558479532163742690058480) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) (Tr.node (0) branch6220 .nil)) (Tr.node (0)
    (Tr.node (308641975308641975308641975) branch6817 .nil) (Tr.node (0) branch5228 .nil)))
    (Tr.node (0) (Tr.node (-409644194756554307116104870) (Tr.node (-198412698412698412698412698)
    .nil .nil) (Tr.node (0) branch5805 .nil)) (Tr.node (0) (Tr.node
    (-306372549019607843137254902) .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `102543068088597210828547990`. -/
def branch7595 : Tr ℤ :=
  (Tr.node (102543068088597210828547990) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7596 : Tr ℤ :=
  (Tr.node (0) (Tr.node (683922558922558922558922560) (Tr.node (422297297297297297297297298)
    (Tr.node (-268240343347639484978540772) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) branch7021 .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (534188034188034188034188035) (Tr.node (258799171842650103519668737) branch7595
    .nil) (Tr.node (0) branch5425 .nil)) (Tr.node (0) (Tr.node (298566878980891719745222930)
    branch6407 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-842889239028944911297852478`. -/
def branch7597 : Tr ℤ :=
  (Tr.node (-842889239028944911297852478) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (-161498708010335917312661498) .nil .nil) (Tr.node (0) branch6222 .nil)) (Tr.node
    (0) (Tr.node (333333333333333333333333333) branch7212 .nil) (Tr.node (0) branch4528 .nil)))
    (Tr.node (0) (Tr.node (-411184210526315789473684211) (Tr.node (-299043062200956937799043062)
    branch6060 .nil) .nil) (Tr.node (0) (Tr.node (322997416020671834625322997) branch6610 .nil)
    (Tr.node (0) branch4644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7598 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1801878216668866492348187233) (Tr.node (1677648864977213124621493746)
    (Tr.node (-686177248677248677248677252) branch7393 branch7012) (Tr.node (0) branch7203
    branch7394)) (Tr.node (0) (Tr.node (0) branch7590 branch7591) (Tr.node (0) branch7592
    branch7396))) (Tr.node (0) (Tr.node (-1517894896063823333372918915) (Tr.node (0) branch7593
    branch7017) (Tr.node (0) branch7397 branch7399)) (Tr.node (0) (Tr.node
    (1550480638826503488157623498) branch7594 branch7596) (Tr.node (0) branch7597 branch7402))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `112309074573225516621743036`. -/
def branch7599 : Tr ℤ :=
  (Tr.node (112309074573225516621743036) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7600 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-614872685185185185185185186) (Tr.node (-420403587443946188340807175)
    (Tr.node (195618153364632237871674491) .nil .nil) (Tr.node (0) branch6020 .nil)) (Tr.node (0)
    (Tr.node (310945273631840796019900497) .nil .nil) (Tr.node (0) branch5037 .nil))) (Tr.node
    (0) (Tr.node (434027777777777777777777779) (Tr.node (-301204819277108433734939759) branch7599
    .nil) (Tr.node (0) branch5621 .nil)) (Tr.node (0) (Tr.node (0) branch5436 .nil) (Tr.node (0)
    branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-658369408369408369408369409`. -/
def branch7601 : Tr ℤ :=
  (Tr.node (-658369408369408369408369409) (Tr.node (556865828092243186582809224) (Tr.node (0)
    .nil (Tr.node (0) branch5221 .nil)) (Tr.node (0) (Tr.node (-333333333333333333333333333)
    branch7217 .nil) .nil)) (Tr.node (0) (Tr.node (-303819444444444444444444445) (Tr.node
    (-284738041002277904328018223) .nil .nil) (Tr.node (0) branch5813 .nil)) (Tr.node (0)
    (Tr.node (301204819277108433734939759) branch5449 .nil) (Tr.node (0) branch4837 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-136017410228509249183895538`. -/
def branch7602 : Tr ℤ :=
  (Tr.node (-136017410228509249183895538) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7603 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047620) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) .nil .nil) (Tr.node (0) branch6023 .nil)) (Tr.node (0)
    (Tr.node (336927223719676549865229110) branch6871 .nil) (Tr.node (0) branch5041 .nil)))
    (Tr.node (0) (Tr.node (450102880658436213991769548) (Tr.node (162760416666666666666666666)
    branch7602 .nil) (Tr.node (0) branch5624 .nil)) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7604 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-629578754578754578754578756) (Tr.node (400641025641025641025641026)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6026 .nil)) (Tr.node (0)
    (Tr.node (0) branch7029 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node
    (-434027777777777777777777778) (Tr.node (287356321839080459770114942) branch6788 .nil)
    (Tr.node (0) branch4686 .nil)) (Tr.node (0) (Tr.node (316722972972972972972972973) branch6616
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `818017265385686438318017266`. -/
def branch7605 : Tr ℤ :=
  (Tr.node (818017265385686438318017266) (Tr.node (-498188405797101449275362321) (Tr.node
    (367647058823529411764705883) (Tr.node (231910946196660482374768089) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) branch7223 .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 .nil)) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch6824 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7606 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539684) (Tr.node (387396694214876033057851239)
    .nil (Tr.node (0) branch6031 .nil)) (Tr.node (0) (Tr.node (-368731563421828908554572271)
    branch7034 .nil) (Tr.node (0) branch5045 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch6209 .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (340599455040871934604904632) branch5880 .nil) (Tr.node (0) branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `122910521140609636184857423`. -/
def branch7607 : Tr ℤ :=
  (Tr.node (122910521140609636184857423) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7608 : Tr ℤ :=
  (Tr.node (0) (Tr.node (639619883040935672514619883) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) branch6606 .nil) .nil)) (Tr.node (0) (Tr.node
    (-447341513292433537832310839) (Tr.node (223613595706618962432915921) branch7607 .nil)
    (Tr.node (0) branch5630 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6622
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7609 : Tr ℤ :=
  (Tr.node (0) (Tr.node (725676072898295120517342741) (Tr.node (-480769230769230769230769231)
    (Tr.node (-277161862527716186252771618) .nil .nil) (Tr.node (0) branch5822 .nil)) (Tr.node
    (0) (Tr.node (0) branch6827 .nil) (Tr.node (0) branch4848 .nil))) (Tr.node (0) (Tr.node
    (505952380952380952380952381) (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0)
    branch5212 .nil)) (Tr.node (0) (Tr.node (340909090909090909090909091) branch6425 .nil)
    (Tr.node (0) branch4445 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2268494928493993572990621932`. -/
def branch7610 : Tr ℤ :=
  (Tr.node (-2268494928493993572990621932) (Tr.node (2630590680723722055704763906) (Tr.node
    (1625467524516642607568847905) (Tr.node (1133432539682539682539682541) branch7405 branch7600)
    (Tr.node (0) branch7406 branch7407)) (Tr.node (0) (Tr.node (1355981519659363462419489589)
    branch7601 branch7603) (Tr.node (0) branch7408 branch7409))) (Tr.node (0) (Tr.node
    (1915741107957892804259194627) (Tr.node (1176196488696488696488696492) branch7411 branch7604)
    (Tr.node (0) branch7222 branch7413)) (Tr.node (0) (Tr.node (-858687038569310037454081776)
    branch7605 branch7606) (Tr.node (0) branch7608 branch7609))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-707455113192818110850897737`. -/
def branch7611 : Tr ℤ :=
  (Tr.node (-707455113192818110850897737) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch6243 .nil)) (Tr.node (0)
    (Tr.node (299760191846522781774580335) branch7416 .nil) (Tr.node (0) branch5244 .nil)))
    (Tr.node (0) (Tr.node (-496031746031746031746031746) (Tr.node (-280898876404494382022471910)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch6618 .nil) (Tr.node (0) branch4851 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7612 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-482253086419753086419753087) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node
    (0) (Tr.node (316455696202531645569620253) branch7230 .nil) .nil)) (Tr.node (0) (Tr.node
    (-402854511970534069981583794) (Tr.node (-178062678062678062678062678) .nil .nil) (Tr.node
    (0) branch4813 .nil)) (Tr.node (0) (Tr.node (264830508474576271186440678) branch6833 .nil)
    (Tr.node (0) branch4854 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7613 : Tr ℤ :=
  (Tr.node (0) (Tr.node (637755102040816326530612245) (Tr.node (405844155844155844155844156) .nil
    (Tr.node (0) branch6037 .nil)) (Tr.node (0) (Tr.node (0) branch7040 .nil) .nil)) (Tr.node (0)
    (Tr.node (523450586264656616415410385) (Tr.node (297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node (281531531531531531531531532) branch6626
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `984071869488536155202821872`. -/
def branch7614 : Tr ℤ :=
  (Tr.node (984071869488536155202821872) (Tr.node (655864197530864197530864198) (Tr.node
    (-409388646288209606986899564) .nil (Tr.node (0) branch6237 .nil)) (Tr.node (0) (Tr.node
    (291375291375291375291375291) branch7232 .nil) (Tr.node (0) branch5249 .nil))) (Tr.node (0)
    (Tr.node (-441919191919191919191919192) (Tr.node (-234962406015037593984962406) branch6367
    .nil) .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch5856 .nil) (Tr.node
    (0) branch4662 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7615 : Tr ℤ :=
  (Tr.node (0) (Tr.node (505952380952380952380952383) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) .nil .nil) (Tr.node (0) branch5037 .nil)) (Tr.node (0)
    (Tr.node (365497076023391812865497076) branch6325 .nil) (Tr.node (0) branch4856 .nil)))
    (Tr.node (0) (Tr.node (-430764411027568922305764411) (Tr.node (-224014336917562724014336917)
    branch7422 .nil) (Tr.node (0) branch4834 .nil)) (Tr.node (0) (Tr.node
    (-359195402298850574712643678) .nil .nil) (Tr.node (0) branch4450 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063493`. -/
def branch7616 : Tr ℤ :=
  (Tr.node (-992063492063492063492063493) (Tr.node (-473484848484848484848484849) (Tr.node
    (343406593406593406593406593) (Tr.node (216262975778546712802768166) .nil .nil) (Tr.node (0)
    branch6240 .nil)) (Tr.node (0) (Tr.node (0) branch7424 .nil) (Tr.node (0) branch5066 .nil)))
    (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node (-283446712018140589569160997)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-399361022364217252396166134) branch6838 .nil)
    (Tr.node (0) branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7617 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (359195402298850574712643678) (Tr.node
    (-182215743440233236151603498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) branch7044 .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0)
    (Tr.node (-476579520697167755991285404) (Tr.node (-305623471882640586797066014) branch5880
    .nil) .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch6629 .nil) (Tr.node
    (0) branch4452 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111`. -/
def branch7618 : Tr ℤ :=
  (Tr.node (111111111111111111111111111) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1018217893217893217893217895`. -/
def branch7619 : Tr ℤ :=
  (Tr.node (1018217893217893217893217895) (Tr.node (-545634920634920634920634922) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) .nil .nil) (Tr.node (0) branch5244 .nil)) (Tr.node
    (0) (Tr.node (-346260387811634349030470914) branch7234 .nil) (Tr.node (0) branch5252 .nil)))
    (Tr.node (0) (Tr.node (375859106529209621993127148) (Tr.node (-200320512820512820512820512)
    branch7618 .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4664
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `683421516754850088183421519`. -/
def branch7620 : Tr ℤ :=
  (Tr.node (683421516754850088183421519) (Tr.node (-591856060606060606060606060) (Tr.node
    (372023809523809523809523810) .nil (Tr.node (0) branch6243 .nil)) (Tr.node (0) (Tr.node
    (313283208020050125313283208) .nil .nil) (Tr.node (0) branch5254 .nil))) (Tr.node (0)
    (Tr.node (440140845070422535211267606) (Tr.node (-288683602771362586605080831) .nil .nil)
    (Tr.node (0) branch5436 .nil)) (Tr.node (0) (Tr.node (0) branch6840 .nil) (Tr.node (0)
    branch4666 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7621 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-578703703703703703703703705) (Tr.node (448028673835125448028673835)
    (Tr.node (-268817204301075268817204301) .nil .nil) (Tr.node (0) branch5532 .nil)) (Tr.node
    (0) (Tr.node (0) branch7047 .nil) .nil)) (Tr.node (0) (Tr.node (470430107526881720430107528)
    (Tr.node (233644859813084112149532710) branch7204 .nil) (Tr.node (0) branch5447 .nil))
    (Tr.node (0) (Tr.node (328947368421052631578947369) branch6300 .nil) (Tr.node (0) branch4456
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `100887812752219531880548829`. -/
def branch7622 : Tr ℤ :=
  (Tr.node (100887812752219531880548829) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-868431337181337181337181340`. -/
def branch7623 : Tr ℤ :=
  (Tr.node (-868431337181337181337181340) (Tr.node (0) (Tr.node (363372093023255813953488372)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) branch6046 .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7622 .nil) (Tr.node (0) branch5642
    .nil)) (Tr.node (0) (Tr.node (-324394463667820069204152249) branch6597 .nil) (Tr.node (0)
    branch4668 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7624 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2826342299852823850836016339) (Tr.node (-1088563918525593348323798742)
    (Tr.node (-1432550016534391534391534395) branch7611 branch7037) (Tr.node (0) branch7418
    branch7420)) (Tr.node (0) (Tr.node (-900915257118264637061629545) branch7612 branch7613)
    (Tr.node (0) branch7614 branch7615))) (Tr.node (0) (Tr.node (-1337806843851800388461459232)
    (Tr.node (-900167084377610693400167086) branch7616 branch7617) (Tr.node (0) branch7619
    branch7427)) (Tr.node (0) (Tr.node (0) branch7620 branch7621) (Tr.node (0) branch7623
    branch7429))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `101050929668552950687146321`. -/
def branch7625 : Tr ℤ :=
  (Tr.node (101050929668552950687146321) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7626 : Tr ℤ :=
  (Tr.node (0) (Tr.node (662878787878787878787878788) (Tr.node (-419463087248322147651006711)
    (Tr.node (-198412698412698412698412698) .nil .nil) (Tr.node (0) branch6046 .nil)) (Tr.node
    (0) (Tr.node (266524520255863539445628997) branch7238 .nil) (Tr.node (0) branch5025 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-300842358604091456077015643) branch7625 .nil) (Tr.node
    (0) branch5223 .nil)) (Tr.node (0) (Tr.node (0) branch4759 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-777563277563277563277563279`. -/
def branch7627 : Tr ℤ :=
  (Tr.node (-777563277563277563277563279) (Tr.node (542534722222222222222222223) (Tr.node
    (-378787878787878787878787879) (Tr.node (-248262164846077457795431976) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) branch6784 .nil) (Tr.node (0) branch5261
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) .nil .nil) (Tr.node
    (0) branch5837 .nil)) (Tr.node (0) (Tr.node (289351851851851851851851852) branch6848 .nil)
    (Tr.node (0) branch4867 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7628 : Tr ℤ :=
  (Tr.node (0) (Tr.node (756766381766381766381766382) (Tr.node (-435034802784222737819025522)
    .nil .nil) (Tr.node (0) (Tr.node (350140056022408963585434173) branch7053 .nil) (Tr.node (0)
    branch4977 .nil))) (Tr.node (0) (Tr.node (419061302681992337164750958) (Tr.node
    (-306748466257668711656441717) branch6900 .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0)
    (Tr.node (-277777777777777777777777777) branch6273 .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `116822429906542056074766355`. -/
def branch7629 : Tr ℤ :=
  (Tr.node (116822429906542056074766355) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7630 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553542673107890499194847021) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) .nil .nil) (Tr.node (0) branch6251 .nil)) (Tr.node (0)
    (Tr.node (0) branch7244 .nil) .nil)) (Tr.node (0) (Tr.node (400641025641025641025641026)
    (Tr.node (221238938053097345132743362) branch7629 .nil) (Tr.node (0) branch5648 .nil))
    (Tr.node (0) (Tr.node (297619047619047619047619047) branch6637 .nil) (Tr.node (0) branch4672
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7631 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-530719280719280719280719283) (Tr.node (-347222222222222222222222222)
    (Tr.node (-274423710208562019758507135) .nil .nil) (Tr.node (0) branch5839 .nil)) (Tr.node
    (0) (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node (0)
    (Tr.node (306372549019607843137254901) .nil .nil) (Tr.node (0) branch5454 .nil)) (Tr.node (0)
    (Tr.node (0) branch6445 .nil) (Tr.node (0) branch4467 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7632 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-542534722222222222222222222) (Tr.node (-372763419483101391650099403)
    .nil (Tr.node (0) branch5130 .nil)) (Tr.node (0) (Tr.node (274122807017543859649122807)
    branch7434 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node
    (-388888888888888888888888889) (Tr.node (-281848928974069898534385569) .nil .nil) (Tr.node
    (0) branch5841 .nil)) (Tr.node (0) (Tr.node (0) branch6851 .nil) (Tr.node (0) branch4870
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7633 : Tr ℤ :=
  (Tr.node (0) (Tr.node (578703703703703703703703705) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) .nil .nil) (Tr.node (0) branch6053 .nil)) (Tr.node (0)
    (Tr.node (314070351758793969849246231) .nil .nil) (Tr.node (0) branch5063 .nil))) (Tr.node
    (0) (Tr.node (426413255360623781676413256) (Tr.node (227686703096539162112932604) branch5880
    .nil) (Tr.node (0) branch4510 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687831)
    .nil .nil) (Tr.node (0) branch4675 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `902202668507016333103289627`. -/
def branch7634 : Tr ℤ :=
  (Tr.node (902202668507016333103289627) (Tr.node (454695767195767195767195768) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch6256 .nil)) (Tr.node (0) (Tr.node (-336473755047106325706594885) branch5695 .nil)
    (Tr.node (0) branch5265 .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) .nil
    (Tr.node (0) branch5844 .nil)) (Tr.node (0) (Tr.node (-304878048780487804878048780)
    branch6470 .nil) (Tr.node (0) branch4874 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `102375102375102375102375102`. -/
def branch7635 : Tr ℤ :=
  (Tr.node (102375102375102375102375102) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7636 : Tr ℤ :=
  (Tr.node (0) (Tr.node (520833333333333333333333334) (Tr.node (416666666666666666666666667)
    (Tr.node (-267379679144385026737967914) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) (Tr.node (0) branch5066 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (270562770562770562770562770) branch7635 .nil) .nil) (Tr.node (0)
    (Tr.node (-340290381125226860254083485) branch6450 .nil) (Tr.node (0) branch4471 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-134192163177670424047235641`. -/
def branch7637 : Tr ℤ :=
  (Tr.node (-134192163177670424047235641) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-807274200760116253073999555`. -/
def branch7638 : Tr ℤ :=
  (Tr.node (-807274200760116253073999555) (Tr.node (-675154320987654320987654321) (Tr.node
    (385802469135802469135802469) (Tr.node (193798449612403100775193798) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-351617440225035161744022503) .nil .nil) (Tr.node (0) branch5068
    .nil))) (Tr.node (0) (Tr.node (-445973496432212028542303772) (Tr.node
    (-224014336917562724014336917) branch7637 .nil) (Tr.node (0) branch5653 .nil)) (Tr.node (0)
    (Tr.node (0) branch6642 .nil) (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7639 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) (Tr.node
    (263713080168776371308016877) .nil .nil) (Tr.node (0) branch5847 .nil)) (Tr.node (0) (Tr.node
    (357142857142857142857142857) branch5464 .nil) .nil)) (Tr.node (0) (Tr.node
    (-435678073510773130544993663) (Tr.node (241779497098646034816247582) branch5120 .nil)
    (Tr.node (0) branch5458 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4474 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7640 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1509758159501142432855016024) (Tr.node (1615634014991784415343312590)
    (Tr.node (-777510078105316200554295795) branch7431 branch7626) (Tr.node (0) branch7432
    branch7433)) (Tr.node (0) (Tr.node (1462713496704724774900213499) branch7627 branch7628)
    (Tr.node (0) branch7630 branch7631))) (Tr.node (0) (Tr.node (1801611315593585071834775795)
    (Tr.node (1154614435864435864435864440) branch7632 branch7633) (Tr.node (0) branch7436
    branch7437)) (Tr.node (0) (Tr.node (1385089044422926001873370299) branch7634 branch7636)
    (Tr.node (0) branch7638 branch7639))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-701703445605884630274874180`. -/
def branch7641 : Tr ℤ :=
  (Tr.node (-701703445605884630274874180) (Tr.node (424382716049382716049382717) (Tr.node
    (-369822485207100591715976331) .nil (Tr.node (0) branch6453 .nil)) (Tr.node (0) (Tr.node (0)
    branch7440 .nil) (Tr.node (0) branch5269 .nil))) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0)
    branch5392 .nil)) (Tr.node (0) (Tr.node (-393700787401574803149606299) branch6859 .nil)
    (Tr.node (0) branch4878 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `123639960435212660731948565`. -/
def branch7642 : Tr ℤ :=
  (Tr.node (123639960435212660731948565) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7643 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (-183823529411764705882352941) .nil .nil) (Tr.node (0) branch6058 .nil)) (Tr.node (0)
    (Tr.node (-270562770562770562770562770) branch7061 .nil) (Tr.node (0) branch4501 .nil)))
    (Tr.node (0) (Tr.node (-462962962962962962962962963) (Tr.node (-302297460701330108827085852)
    branch7642 .nil) .nil) (Tr.node (0) (Tr.node (328083989501312335958005249) branch6646 .nil)
    (Tr.node (0) branch4682 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7644 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-670077972709551656920077973) (Tr.node (438596491228070175438596491)
    (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0) branch6063 .nil)) (Tr.node (0)
    (Tr.node (-366032210834553440702781844) branch7065 .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-217013888888888888888888888) branch5880 .nil)
    (Tr.node (0) branch4651 .nil)) (Tr.node (0) (Tr.node (294811320754716981132075471) branch6650
    .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1018931878306878306878306879`. -/
def branch7645 : Tr ℤ :=
  (Tr.node (1018931878306878306878306879) (Tr.node (-564449917898193760262725781) (Tr.node
    (339673913043478260869565217) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) branch6817 .nil) (Tr.node (0) branch5275
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) branch6949 .nil)
    (Tr.node (0) branch5660 .nil)) (Tr.node (0) (Tr.node (-319420783645655877342419080)
    branch5449 .nil) (Tr.node (0) branch4686 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7646 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-789734753550543024227234754) (Tr.node (-474683544303797468354430380)
    .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) branch6470 .nil) (Tr.node (0)
    branch4882 .nil))) (Tr.node (0) (Tr.node (389739229024943310657596373) (Tr.node
    (-231481481481481481481481481) branch7444 .nil) (Tr.node (0) branch5464 .nil)) (Tr.node (0)
    (Tr.node (-330687830687830687830687830) branch5157 .nil) (Tr.node (0) branch4480 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7647 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-471536351165980795610425242) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) .nil .nil) (Tr.node (0) branch6263 .nil)) (Tr.node (0)
    (Tr.node (-331125827814569536423841059) branch7446 .nil) .nil)) (Tr.node (0) (Tr.node
    (-393081761006289308176100630) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch5682 .nil)) (Tr.node (0) (Tr.node (378787878787878787878787878) branch6176 .nil)
    (Tr.node (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-133333333333333333333333333`. -/
def branch7648 : Tr ℤ :=
  (Tr.node (-133333333333333333333333333) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-816061866513673742589405241`. -/
def branch7649 : Tr ℤ :=
  (Tr.node (-816061866513673742589405241) (Tr.node (627955082742316784869976360) (Tr.node
    (-401498929336188436830835118) .nil (Tr.node (0) branch5244 .nil)) (Tr.node (0) (Tr.node (0)
    branch7253 .nil) (Tr.node (0) branch5278 .nil))) (Tr.node (0) (Tr.node
    (459558823529411764705882353) (Tr.node (283446712018140589569160997) branch7648 .nil)
    (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node (-288018433179723502304147465) .nil
    .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `863921957671957671957671960`. -/
def branch7650 : Tr ℤ :=
  (Tr.node (863921957671957671957671960) (Tr.node (-504772393538913362701908958) (Tr.node
    (-388198757763975155279503106) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) branch6610 .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-394570707070707070707070707) (Tr.node
    (-288350634371395617070357554) .nil .nil) (Tr.node (0) branch5856 .nil)) (Tr.node (0)
    (Tr.node (267857142857142857142857143) branch6425 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-136836343732895457033388067`. -/
def branch7651 : Tr ℤ :=
  (Tr.node (-136836343732895457033388067) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7652 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-732421875000000000000000001) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) .nil .nil) (Tr.node (0) branch4796 .nil)) (Tr.node (0)
    (Tr.node (-370370370370370370370370370) .nil .nil) (Tr.node (0) branch4817 .nil))) (Tr.node
    (0) (Tr.node (-501145475372279495990836198) (Tr.node (0) branch7651 .nil) (Tr.node (0)
    branch5469 .nil)) (Tr.node (0) (Tr.node (0) branch6461 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `112007168458781362007168458`. -/
def branch7653 : Tr ℤ :=
  (Tr.node (112007168458781362007168458) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1128747795414462081128747799`. -/
def branch7654 : Tr ℤ :=
  (Tr.node (1128747795414462081128747799) (Tr.node (545634920634920634920634922) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch6070 .nil)) (Tr.node (0) (Tr.node (322997416020671834625322997) branch5869 .nil) .nil))
    (Tr.node (0) (Tr.node (-451496388028895768833849330) (Tr.node (0) branch7653 .nil) (Tr.node
    (0) branch5667 .nil)) (Tr.node (0) (Tr.node (269396551724137931034482759) branch6656 .nil)
    (Tr.node (0) branch4691 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7655 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1632946629361339330101224946) (Tr.node (-1176847559403246269579295909)
    (Tr.node (1005842151675485008818342156) branch7641 branch7643) (Tr.node (0) branch7442
    branch7064)) (Tr.node (0) (Tr.node (0) branch7443 branch7644) (Tr.node (0) branch7645
    branch7646))) (Tr.node (0) (Tr.node (0) (Tr.node (1302496693121693121693121695) branch7647
    branch7068) (Tr.node (0) branch7649 branch7449)) (Tr.node (0) (Tr.node
    (-899220001663610686167077148) branch7650 branch7652) (Tr.node (0) branch7654 branch7452))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-690476190476190476190476192`. -/
def branch7656 : Tr ℤ :=
  (Tr.node (-690476190476190476190476192) (Tr.node (523915187376725838264299803) (Tr.node
    (-274122807017543859649122807) (Tr.node (183553597650513950073421439) .nil .nil) (Tr.node (0)
    branch6466 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node
    (0) branch5474 .nil))) (Tr.node (0) (Tr.node (-492125984251968503937007874) (Tr.node
    (-279955207166853303471444568) .nil .nil) (Tr.node (0) branch5859 .nil)) (Tr.node (0)
    (Tr.node (0) branch6869 .nil) (Tr.node (0) branch4891 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-134916351861845655693470048`. -/
def branch7657 : Tr ℤ :=
  (Tr.node (-134916351861845655693470048) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7658 : Tr ℤ :=
  (Tr.node (0) (Tr.node (685307017543859649122807018) (Tr.node (420875420875420875420875420)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-356633380884450784593437945) branch7073 .nil) .nil)) (Tr.node (0) (Tr.node
    (400641025641025641025641026) (Tr.node (165343915343915343915343915) branch7657 .nil)
    (Tr.node (0) branch5344 .nil)) (Tr.node (0) (Tr.node (312500000000000000000000000) branch6660
    .nil) (Tr.node (0) branch4694 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-923170194003527336860670195`. -/
def branch7659 : Tr ℤ :=
  (Tr.node (-923170194003527336860670195) (Tr.node (-483473980309423347398030944) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) .nil .nil) (Tr.node (0) branch6267 .nil)) (Tr.node
    (0) (Tr.node (277777777777777777777777777) branch6383 .nil) .nil)) (Tr.node (0) (Tr.node
    (-399543378995433789954337899) (Tr.node (-186011904761904761904761904) .nil .nil) (Tr.node
    (0) branch5411 .nil)) (Tr.node (0) (Tr.node (279017857142857142857142857) .nil .nil) (Tr.node
    (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7660 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-662331406551059730250481697) (Tr.node (0) (Tr.node
    (257201646090534979423868312) .nil .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch7077 .nil) (Tr.node (0) branch5084 .nil))) (Tr.node (0)
    (Tr.node (518242122719734660033167496) (Tr.node (-307503075030750307503075030) branch7426
    .nil) (Tr.node (0) branch5479 .nil)) (Tr.node (0) (Tr.node (315656565656565656565656565)
    branch6663 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7661 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-538247213779128672745694025) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5865 .nil)) (Tr.node (0) (Tr.node
    (334224598930481283422459893) branch7079 .nil) (Tr.node (0) branch4895 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (0) branch7458 .nil) (Tr.node (0) branch5482 .nil)) (Tr.node (0)
    (Tr.node (-357142857142857142857142857) branch6470 .nil) (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-737688237688237688237688238`. -/
def branch7662 : Tr ℤ :=
  (Tr.node (-737688237688237688237688238) (Tr.node (424382716049382716049382717) (Tr.node
    (-374251497005988023952095808) (Tr.node (-246791707798617966436327739) .nil .nil) (Tr.node
    (0) branch5760 .nil)) (Tr.node (0) (Tr.node (247524752475247524752475247) branch5880 .nil)
    .nil)) (Tr.node (0) (Tr.node (-361689814814814814814814815) (Tr.node
    (-282485875706214689265536723) .nil .nil) (Tr.node (0) branch5867 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) branch6875 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7663 : Tr ℤ :=
  (Tr.node (0) (Tr.node (731749311294765840220385675) (Tr.node (-429061784897025171624713959)
    (Tr.node (144675925925925925925925925) .nil .nil) (Tr.node (0) branch6079 .nil)) (Tr.node (0)
    (Tr.node (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4730 .nil))) (Tr.node
    (0) (Tr.node (-446428571428571428571428572) (Tr.node (0) branch6932 .nil) (Tr.node (0)
    branch5672 .nil)) (Tr.node (0) (Tr.node (0) branch5436 .nil) (Tr.node (0) branch4701 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7664 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-568181818181818181818181820) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch6083 .nil)) (Tr.node (0)
    (Tr.node (-369276218611521418020679468) branch7085 .nil) (Tr.node (0) branch5089 .nil)))
    (Tr.node (0) (Tr.node (-497724687144482366325369739) (Tr.node (-219298245614035087719298245)
    branch6470 .nil) (Tr.node (0) branch4891 .nil)) (Tr.node (0) (Tr.node
    (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4495 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2406279618902773017450169326`. -/
def branch7665 : Tr ℤ :=
  (Tr.node (-2406279618902773017450169326) (Tr.node (2599751291659456942621954409) (Tr.node
    (1746030796121580879173786176) (Tr.node (0) branch7656 branch7658) (Tr.node (0) branch7454
    branch7456)) (Tr.node (0) (Tr.node (-967116866239673257217116870) branch7659 branch7660)
    (Tr.node (0) branch7262 branch7661))) (Tr.node (0) (Tr.node (-1239229549539242176908448853)
    (Tr.node (-973345312967954477388439657) branch7662 branch7663) (Tr.node (0) branch7461
    branch7463)) (Tr.node (0) (Tr.node (0) branch7464 branch7664) (Tr.node (0) branch7267
    branch7467))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `77160493827160493827160493`. -/
def branch7666 : Tr ℤ :=
  (Tr.node (77160493827160493827160493) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7667 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-619369369369369369369369371) (Tr.node (405844155844155844155844156)
    (Tr.node (253036437246963562753036437) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) branch7088 .nil) (Tr.node (0) branch4813 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-303030303030303030303030303) branch7666 .nil) (Tr.node (0) branch5678
    .nil)) (Tr.node (0) (Tr.node (0) branch5380 .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `916510508524397413286302177`. -/
def branch7668 : Tr ℤ :=
  (Tr.node (916510508524397413286302177) (Tr.node (0) (Tr.node (378024193548387096774193548)
    (Tr.node (-175070028011204481792717086) .nil .nil) (Tr.node (0) branch6278 .nil)) (Tr.node
    (0) (Tr.node (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5297 .nil)))
    (Tr.node (0) (Tr.node (368265993265993265993265994) (Tr.node (277777777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch6675 .nil) (Tr.node (0) branch4710 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-689720332577475434618291763`. -/
def branch7669 : Tr ℤ :=
  (Tr.node (-689720332577475434618291763) (Tr.node (0) (Tr.node (-289351851851851851851851852)
    (Tr.node (-249750249750249750249750249) .nil .nil) (Tr.node (0) branch6280 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4445 .nil))) (Tr.node (0) (Tr.node (-391604010025062656641604010)
    (Tr.node (-286368843069873997709049255) .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node
    (0) (Tr.node (-303889789303079416531604538) branch6882 .nil) (Tr.node (0) branch4905 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-136388434260774686306601200`. -/
def branch7670 : Tr ℤ :=
  (Tr.node (-136388434260774686306601200) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7671 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-441176470588235294117647059) (Tr.node
    (200000000000000000000000000) .nil .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0) (Tr.node
    (320512820512820512820512820) branch7092 .nil) (Tr.node (0) branch4942 .nil))) (Tr.node (0)
    (Tr.node (-491021324354657687991021325) (Tr.node (257201646090534979423868312) branch7670
    .nil) .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch5768 .nil) (Tr.node
    (0) branch4503 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-134048257372654155495978552`. -/
def branch7672 : Tr ℤ :=
  (Tr.node (-134048257372654155495978552) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1036605118237771298995788795`. -/
def branch7673 : Tr ℤ :=
  (Tr.node (1036605118237771298995788795) (Tr.node (516141141141141141141141143) (Tr.node (0)
    .nil (Tr.node (0) branch6283 .nil)) (Tr.node (0) (Tr.node (-350631136044880785413744740)
    branch7270 .nil) (Tr.node (0) branch5095 .nil))) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (-208333333333333333333333333) branch7672 .nil)
    (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node (-320512820512820512820512821) .nil
    .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7674 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553962460896767466110531804) (Tr.node (-477099236641221374045801526)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch5880 .nil)) (Tr.node
    (0) (Tr.node (-239463601532567049808429118) branch6885 .nil) (Tr.node (0) branch4907 .nil)))
    (Tr.node (0) (Tr.node (500235404896421845574387948) (Tr.node (297619047619047619047619047)
    .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-359884836852207293666026872) branch5682 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7675 : Tr ℤ :=
  (Tr.node (0) (Tr.node (714869281045751633986928105) (Tr.node (432525951557093425605536332)
    (Tr.node (-264550264550264550264550264) .nil .nil) (Tr.node (0) branch6090 .nil)) (Tr.node
    (0) (Tr.node (-277777777777777777777777777) branch5436 .nil) (Tr.node (0) branch5098 .nil)))
    (Tr.node (0) (Tr.node (450102880658436213991769548) (Tr.node (0) branch7568 .nil) (Tr.node
    (0) branch5682 .nil)) (Tr.node (0) (Tr.node (-334224598930481283422459893) branch6679 .nil)
    (Tr.node (0) branch4505 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-91374269005847953216374269`. -/
def branch7676 : Tr ℤ :=
  (Tr.node (-91374269005847953216374269) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `930059523809523809523809525`. -/
def branch7677 : Tr ℤ :=
  (Tr.node (930059523809523809523809525) (Tr.node (620039682539682539682539683) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) .nil .nil) (Tr.node (0) branch6288 .nil)) (Tr.node
    (0) (Tr.node (0) branch7272 .nil) (Tr.node (0) branch5304 .nil))) (Tr.node (0) (Tr.node
    (462962962962962962962962963) (Tr.node (-212585034013605442176870748) branch7676 .nil)
    (Tr.node (0) branch5684 .nil)) (Tr.node (0) (Tr.node (-316188870151770657672849915)
    branch6174 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7678 : Tr ℤ :=
  (Tr.node (0) (Tr.node (477430555555555555555555556) (Tr.node (389408099688473520249221183) .nil
    (Tr.node (0) branch5908 .nil)) (Tr.node (0) (Tr.node (296208530805687203791469194) branch7274
    .nil) .nil)) (Tr.node (0) (Tr.node (385802469135802469135802470) (Tr.node
    (216637781629116117850953206) .nil .nil) (Tr.node (0) branch5883 .nil)) (Tr.node (0) (Tr.node
    (256147540983606557377049181) branch6888 .nil) (Tr.node (0) branch4713 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `117702448210922787193973634`. -/
def branch7679 : Tr ℤ :=
  (Tr.node (117702448210922787193973634) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1062552213868003341687552214`. -/
def branch7680 : Tr ℤ :=
  (Tr.node (1062552213868003341687552214) (Tr.node (686369509043927648578811370) (Tr.node
    (347222222222222222222222222) .nil (Tr.node (0) branch6094 .nil)) (Tr.node (0) (Tr.node
    (-354609929078014184397163120) branch7277 .nil) (Tr.node (0) branch4808 .nil))) (Tr.node (0)
    (Tr.node (-454309449636552440290758049) (Tr.node (-300120048019207683073229291) branch7679
    .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0) (Tr.node (324675324675324675324675324)
    branch6683 .nil) (Tr.node (0) branch4715 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7681 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3135879601516208030798299748) (Tr.node (0) (Tr.node
    (-813666109718741297688666111) branch7269 branch7667) (Tr.node (0) branch7668 branch7091))
    (Tr.node (0) (Tr.node (-922888799974807676989961975) branch7669 branch7671) (Tr.node (0)
    branch7673 branch7674))) (Tr.node (0) (Tr.node (-1255409782935803206090488089) (Tr.node
    (-1647456314397103870788081317) branch7471 branch7675) (Tr.node (0) branch7677 branch7474))
    (Tr.node (0) (Tr.node (-1153634008498442310244543104) branch7678 branch7276) (Tr.node (0)
    branch7680 branch7475))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `130821559392987964416535845`. -/
def branch7682 : Tr ℤ :=
  (Tr.node (130821559392987964416535845) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7683 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-418994413407821229050279330) (Tr.node
    (195312500000000000000000000) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node
    (340136054421768707482993197) .nil .nil) (Tr.node (0) branch5106 .nil))) (Tr.node (0)
    (Tr.node (-456442357850808555033907147) (Tr.node (0) branch7682 .nil) .nil) (Tr.node (0)
    (Tr.node (-297619047619047619047619047) branch6686 .nil) (Tr.node (0) branch4718 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `870811287477954144620811289`. -/
def branch7684 : Tr ℤ :=
  (Tr.node (870811287477954144620811289) (Tr.node (-491898148148148148148148149) (Tr.node
    (330105633802816901408450704) (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4955 .nil)) (Tr.node (0) (Tr.node (276854928017718715393133997) .nil .nil) (Tr.node (0)
    branch5312 .nil))) (Tr.node (0) (Tr.node (365497076023391812865497076) (Tr.node
    (-284252416145537237066515065) .nil .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0)
    (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `118821292775665399239543726`. -/
def branch7685 : Tr ℤ :=
  (Tr.node (118821292775665399239543726) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7686 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-652896486229819563152896486) (Tr.node (0) .nil (Tr.node (0) branch6101
    .nil)) (Tr.node (0) (Tr.node (-363636363636363636363636363) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-480505216913783635365183966) (Tr.node (229779411764705882352941176) branch7685
    .nil) (Tr.node (0) branch5691 .nil)) (Tr.node (0) (Tr.node (-335120643431635388739946380)
    branch4905 .nil) (Tr.node (0) branch4514 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-83333333333333333333333333`. -/
def branch7687 : Tr ℤ :=
  (Tr.node (-83333333333333333333333333) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-720961864829789358091244887`. -/
def branch7688 : Tr ℤ :=
  (Tr.node (-720961864829789358091244887) (Tr.node (-552208835341365461847389559) (Tr.node
    (378787878787878787878787879) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) branch6784 .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-294985250737463126843657817) branch7687 .nil) (Tr.node (0) branch5693
    .nil)) (Tr.node (0) (Tr.node (-236742424242424242424242424) branch5436 .nil) (Tr.node (0)
    branch4722 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7689 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720796130952380952380952383) (Tr.node (-469336670838548185231539424)
    .nil (Tr.node (0) branch5894 .nil)) (Tr.node (0) (Tr.node (-381388253241800152555301296)
    branch5493 .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0) (Tr.node
    (-488281250000000000000000000) (Tr.node (295159386068476977567886658) branch7482 .nil)
    (Tr.node (0) branch5501 .nil)) (Tr.node (0) (Tr.node (-328947368421052631578947368)
    branch6491 .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-774092970521541950113378687`. -/
def branch7690 : Tr ℤ :=
  (Tr.node (-774092970521541950113378687) (Tr.node (-620039682539682539682539683) (Tr.node
    (-297619047619047619047619047) .nil (Tr.node (0) branch6298 .nil)) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) branch7283 .nil) (Tr.node (0) branch5316 .nil))) (Tr.node (0)
    (Tr.node (-424551188743328481319747696) (Tr.node (267094017094017094017094017) .nil .nil)
    (Tr.node (0) branch5695 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    branch6693 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `863921957671957671957671959`. -/
def branch7691 : Tr ℤ :=
  (Tr.node (863921957671957671957671959) (Tr.node (0) (Tr.node (-384615384615384615384615384)
    (Tr.node (218531468531468531468531468) .nil .nil) (Tr.node (0) branch6300 .nil)) (Tr.node (0)
    (Tr.node (252016129032258064516129032) branch7285 .nil) (Tr.node (0) branch5318 .nil)))
    (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node (-220458553791887125220458553)
    .nil .nil) (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (289351851851851851851851852)
    branch6174 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7692 : Tr ℤ :=
  (Tr.node (0) (Tr.node (697544642857142857142857144) (Tr.node (-442739079102715466351829988)
    (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch5856 .nil)) (Tr.node
    (0) (Tr.node (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch5116 .nil)))
    (Tr.node (0) (Tr.node (-493513818386914833615341230) (Tr.node (-309597523219814241486068111)
    .nil .nil) (Tr.node (0) branch5506 .nil)) (Tr.node (0) (Tr.node (0) branch6696 .nil) (Tr.node
    (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1297949735449735449735449738`. -/
def branch7693 : Tr ℤ :=
  (Tr.node (-1297949735449735449735449738) (Tr.node (-574352548036758563074352548) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) (Tr.node (0)
    branch5887 .nil)) (Tr.node (0) (Tr.node (292397660818713450292397660) branch6932 .nil)
    (Tr.node (0) branch4966 .nil))) (Tr.node (0) (Tr.node (-337577160493827160493827161) (Tr.node
    (0) branch6705 .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node
    (-321336760925449871465295630) branch6698 .nil) (Tr.node (0) branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2023806840595851776618764147`. -/
def branch7694 : Tr ℤ :=
  (Tr.node (-2023806840595851776618764147) (Tr.node (-1482386680791700694398615673) (Tr.node (0)
    (Tr.node (1114349096119929453262786598) branch7478 branch7683) (Tr.node (0) branch7479
    branch7480)) (Tr.node (0) (Tr.node (0) branch7684 branch7686) (Tr.node (0) branch7688
    branch7689))) (Tr.node (0) (Tr.node (1800399236461847255315746283) (Tr.node
    (1240079365079365079365079366) branch7484 branch7104) (Tr.node (0) branch7690 branch7486))
    (Tr.node (0) (Tr.node (-826078670016045099322914116) branch7691 branch7692) (Tr.node (0)
    branch7693 branch7489))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `639329805996472663139329807`. -/
def branch7695 : Tr ℤ :=
  (Tr.node (639329805996472663139329807) (Tr.node (-536151960784313725490196078) (Tr.node
    (-369458128078817733990147783) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    branch7491 .nil) (Tr.node (0) branch5511 .nil))) (Tr.node (0) (Tr.node
    (469924812030075187969924812) (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch5903 .nil)) (Tr.node (0) (Tr.node (0) branch6907 .nil) (Tr.node (0) branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `112460638776428250112460638`. -/
def branch7696 : Tr ℤ :=
  (Tr.node (112460638776428250112460638) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7697 : Tr ℤ :=
  (Tr.node (0) (Tr.node (675154320987654320987654322) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) .nil .nil) (Tr.node (0) branch6109 .nil)) (Tr.node (0)
    (Tr.node (-357398141529664045746962115) branch7108 .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node (226449275362318840579710144)
    branch7696 .nil) (Tr.node (0) branch5701 .nil)) (Tr.node (0) (Tr.node
    (272925764192139737991266376) .nil .nil) (Tr.node (0) branch4730 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-971395502645502645502645504`. -/
def branch7698 : Tr ℤ :=
  (Tr.node (-971395502645502645502645504) (Tr.node (-486553432413305024769992924) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) (Tr.node
    (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch7292 .nil) (Tr.node (0) branch5325
    .nil))) (Tr.node (0) (Tr.node (-401192113709307657038055938) .nil (Tr.node (0) branch4724
    .nil)) (Tr.node (0) (Tr.node (-302663438256658595641646489) branch6911 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `102124183006535947712418300`. -/
def branch7699 : Tr ℤ :=
  (Tr.node (102124183006535947712418300) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7700 : Tr ℤ :=
  (Tr.node (0) (Tr.node (754830917874396135265700483) (Tr.node (-438596491228070175438596491)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) branch7112 .nil) (Tr.node (0)
    branch4560 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-231481481481481481481481481)
    branch7699 .nil) (Tr.node (0) branch5508 .nil)) (Tr.node (0) (Tr.node
    (-337533753375337533753375338) branch6703 .nil) (Tr.node (0) branch4524 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `917658730158730158730158733`. -/
def branch7701 : Tr ℤ :=
  (Tr.node (917658730158730158730158733) (Tr.node (651041666666666666666666667) (Tr.node
    (372023809523809523809523810) (Tr.node (137061403508771929824561403) .nil .nil) (Tr.node (0)
    branch5499 .nil)) (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil .nil) (Tr.node
    (0) branch5327 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296384113811499703615886188)
    branch6563 .nil) (Tr.node (0) branch5705 .nil)) (Tr.node (0) (Tr.node (0) branch6705 .nil)
    (Tr.node (0) branch4735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7702 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-544034818228366615463389659) (Tr.node (-434027777777777777777777777)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0)
    (Tr.node (319284802043422733077905491) branch7114 .nil) .nil)) (Tr.node (0) (Tr.node
    (-428348909657320872274143303) (Tr.node (240384615384615384615384615) branch7496 .nil)
    (Tr.node (0) branch5515 .nil)) (Tr.node (0) (Tr.node (-279017857142857142857142857)
    branch6499 .nil) (Tr.node (0) branch4526 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `132485426603073661897191308`. -/
def branch7703 : Tr ℤ :=
  (Tr.node (132485426603073661897191308) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7704 : Tr ℤ :=
  (Tr.node (0) (Tr.node (737847222222222222222222222) (Tr.node (-430539609644087256027554535)
    .nil (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    branch7116 .nil) (Tr.node (0) branch5127 .nil))) (Tr.node (0) (Tr.node
    (-474254742547425474254742548) (Tr.node (292397660818713450292397660) branch7703 .nil) .nil)
    (Tr.node (0) (Tr.node (332446808510638297872340425) branch6707 .nil) (Tr.node (0) branch4737
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-136798905608755129958960328`. -/
def branch7705 : Tr ℤ :=
  (Tr.node (-136798905608755129958960328) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7706 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-573394495412844036697247708) (Tr.node (-405844155844155844155844155)
    .nil (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (355618776671408250355618776)
    branch7122 .nil) (Tr.node (0) branch5130 .nil))) (Tr.node (0) (Tr.node
    (534188034188034188034188034) (Tr.node (0) branch7705 .nil) (Tr.node (0) branch5521 .nil))
    (Tr.node (0) (Tr.node (312500000000000000000000000) branch6504 .nil) (Tr.node (0) branch4530
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-96749226006191950464396284`. -/
def branch7707 : Tr ℤ :=
  (Tr.node (-96749226006191950464396284) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-849132863021751910640799532`. -/
def branch7708 : Tr ℤ :=
  (Tr.node (-849132863021751910640799532) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) .nil .nil) (Tr.node (0) branch6316 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132 .nil)))
    (Tr.node (0) (Tr.node (482253086419753086419753086) (Tr.node (276854928017718715393133997)
    branch7707 .nil) (Tr.node (0) branch5116 .nil)) (Tr.node (0) (Tr.node
    (282379518072289156626506024) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7709 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1060753361353490276799066285) (Tr.node
    (1068018353174603174603174606) branch7695 branch7697) (Tr.node (0) branch7493 branch7494))
    (Tr.node (0) (Tr.node (-869849213769358959921573355) branch7698 branch7700) (Tr.node (0)
    branch7701 branch7702))) (Tr.node (0) (Tr.node (2179618573628393972066245733) (Tr.node
    (1232205845301083396321491562) branch7498 branch7704) (Tr.node (0) branch7499 branch7120))
    (Tr.node (0) (Tr.node (1412646363646911892525927620) branch7299 branch7706) (Tr.node (0)
    branch7708 branch7501))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-88276836158192090395480225`. -/
def branch7710 : Tr ℤ :=
  (Tr.node (-88276836158192090395480225) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7711 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-604661389621811785400175903) (Tr.node (388198757763975155279503106)
    (Tr.node (228102189781021897810218978) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (192901234567901234567901234) branch6530 .nil) (Tr.node (0) branch5135 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (289351851851851851851851851) branch7710 .nil) (Tr.node (0) branch5711
    .nil)) (Tr.node (0) (Tr.node (-326939843068875326939843069) branch6713 .nil) (Tr.node (0)
    branch4744 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `603505291005291005291005293`. -/
def branch7712 : Tr ℤ :=
  (Tr.node (603505291005291005291005293) (Tr.node (442406692406692406692406694) (Tr.node
    (-379939209726443768996960487) (Tr.node (-248632521133764296369965191) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch6337 .nil) (Tr.node (0) branch5336 .nil))) (Tr.node (0)
    (Tr.node (426912568306010928961748634) .nil (Tr.node (0) branch5919 .nil)) (Tr.node (0)
    (Tr.node (-217013888888888888888888889) branch6922 .nil) (Tr.node (0) branch4938 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-136054421768707482993197278`. -/
def branch7713 : Tr ℤ :=
  (Tr.node (-136054421768707482993197278) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7714 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (408496732026143790849673203) (Tr.node
    (-165343915343915343915343915) .nil .nil) (Tr.node (0) branch6123 .nil)) (Tr.node (0)
    (Tr.node (-364697301239970824215900802) branch6934 .nil) (Tr.node (0) branch5139 .nil)))
    (Tr.node (0) (Tr.node (516528925619834710743801653) (Tr.node (-307314074984634296250768285)
    branch7713 .nil) .nil) (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil)
    (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-133725595078898101096549879`. -/
def branch7715 : Tr ℤ :=
  (Tr.node (-133725595078898101096549879) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `976800976800976800976800980`. -/
def branch7716 : Tr ℤ :=
  (Tr.node (976800976800976800976800980) (Tr.node (-557583130575831305758313058) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) (Tr.node (0) branch6322 .nil)) (Tr.node (0)
    (Tr.node (328947368421052631578947368) branch6833 .nil) (Tr.node (0) branch5338 .nil)))
    (Tr.node (0) (Tr.node (414299242424242424242424242) (Tr.node (0) branch7715 .nil) (Tr.node
    (0) branch4951 .nil)) (Tr.node (0) (Tr.node (-318066157760814249363867684) .nil .nil)
    (Tr.node (0) branch4749 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7717 : Tr ℤ :=
  (Tr.node (0) (Tr.node (687482595377332219437482596) (Tr.node (411184210526315789473684211)
    (Tr.node (-274876305662451896646509070) .nil .nil) (Tr.node (0) branch5921 .nil)) (Tr.node
    (0) (Tr.node (-262605042016806722689075630) branch7128 .nil) (Tr.node (0) branch4609 .nil)))
    (Tr.node (0) (Tr.node (578703703703703703703703704) (Tr.node (0) branch6504 .nil) (Tr.node
    (0) branch5532 .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) branch6514 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `864408263305322128851540618`. -/
def branch7718 : Tr ℤ :=
  (Tr.node (864408263305322128851540618) (Tr.node (0) (Tr.node (310945273631840796019900497)
    (Tr.node (-161082474226804123711340206) .nil .nil) (Tr.node (0) branch6516 .nil)) (Tr.node
    (0) (Tr.node (305250305250305250305250305) .nil .nil) (Tr.node (0) branch5340 .nil)))
    (Tr.node (0) (Tr.node (-390450691655510932619366354) (Tr.node (-282326369282891022021456804)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6925 .nil)
    (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7719 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (385802469135802469135802469)
    (Tr.node (-250626566416040100250626566) .nil .nil) (Tr.node (0) branch6327 .nil)) (Tr.node
    (0) (Tr.node (280583613916947250280583613) branch5930 .nil) .nil)) (Tr.node (0) (Tr.node
    (-407925407925407925407925409) (Tr.node (-201612903225806451612903225) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (279017857142857142857142857) branch5921 .nil) (Tr.node (0) branch4942
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111856823266219239373601789`. -/
def branch7720 : Tr ℤ :=
  (Tr.node (111856823266219239373601789) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-824697384949183510334589473`. -/
def branch7721 : Tr ℤ :=
  (Tr.node (-824697384949183510334589473) (Tr.node (670770202020202020202020202) (Tr.node (0)
    .nil (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node (-352360817477096546863988724)
    branch7312 .nil) (Tr.node (0) branch5146 .nil))) (Tr.node (0) (Tr.node
    (-448028673835125448028673836) (Tr.node (280583613916947250280583613) branch7720 .nil)
    (Tr.node (0) branch5721 .nil)) (Tr.node (0) (Tr.node (0) branch6722 .nil) (Tr.node (0)
    branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7722 : Tr ℤ :=
  (Tr.node (0) (Tr.node (637755102040816326530612247) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) .nil .nil) (Tr.node (0) branch5926 .nil)) (Tr.node (0)
    (Tr.node (370370370370370370370370370) branch5695 .nil) (Tr.node (0) branch4945 .nil)))
    (Tr.node (0) (Tr.node (-434027777777777777777777778) (Tr.node (242248062015503875968992248)
    branch7513 .nil) (Tr.node (0) branch4749 .nil)) (Tr.node (0) (Tr.node
    (-362318840579710144927536232) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3901060473482992775436757356`. -/
def branch7723 : Tr ℤ :=
  (Tr.node (3901060473482992775436757356) (Tr.node (-1622453729756722064099974547) (Tr.node (0)
    (Tr.node (0) branch7504 branch7711) (Tr.node (0) branch7304 branch7505)) (Tr.node (0)
    (Tr.node (-956489208368907617027917783) branch7712 branch7714) (Tr.node (0) branch7716
    branch7717))) (Tr.node (0) (Tr.node (1982241246741378052155522932) (Tr.node
    (1259025022045855379188712526) branch7718 branch7131) (Tr.node (0) branch7508 branch7510))
    (Tr.node (0) (Tr.node (-870136199083567504620136202) branch7719 branch7512) (Tr.node (0)
    branch7721 branch7722))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `125313283208020050125313283`. -/
def branch7724 : Tr ℤ :=
  (Tr.node (125313283208020050125313283) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7725 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-632440476190476190476190477) (Tr.node (353107344632768361581920904)
    (Tr.node (-186011904761904761904761904) .nil .nil) (Tr.node (0) branch6134 .nil)) (Tr.node
    (0) (Tr.node (-358422939068100358422939068) .nil .nil) (Tr.node (0) branch5149 .nil)))
    (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node (-302846759539672925499697153)
    branch7724 .nil) (Tr.node (0) branch5725 .nil)) (Tr.node (0) (Tr.node (0) branch6726 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-136351240796291246250340878`. -/
def branch7726 : Tr ℤ :=
  (Tr.node (-136351240796291246250340878) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7727 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553097345132743362831858409) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node
    (0) branch6897 .nil) (Tr.node (0) branch5153 .nil))) (Tr.node (0) (Tr.node
    (462962962962962962962962963) (Tr.node (-212585034013605442176870748) branch7726 .nil)
    (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node (-338753387533875338753387534) .nil
    .nil) (Tr.node (0) branch4553 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7728 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) .nil .nil)
    (Tr.node (0) branch5933 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0)
    branch4951 .nil))) (Tr.node (0) (Tr.node (-431575643440050219711236662) (Tr.node
    (-321543408360128617363344051) branch6934 .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) branch6530 .nil) (Tr.node (0) branch4555 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `910479323308270676691729324`. -/
def branch7729 : Tr ℤ :=
  (Tr.node (910479323308270676691729324) (Tr.node (536941580756013745704467355) (Tr.node (0)
    (Tr.node (226449275362318840579710144) .nil .nil) (Tr.node (0) branch6337 .nil)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) branch7523 .nil) (Tr.node (0) branch5351 .nil)))
    (Tr.node (0) (Tr.node (343946540880503144654088051) .nil (Tr.node (0) branch5935 .nil))
    (Tr.node (0) (Tr.node (384024577572964669738863287) .nil .nil) (Tr.node (0) branch4953
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-84688346883468834688346883`. -/
def branch7730 : Tr ℤ :=
  (Tr.node (-84688346883468834688346883) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7731 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-645539906103286384976525823) (Tr.node (-432525951557093425605536332)
    (Tr.node (250000000000000000000000000) .nil .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (271739130434782608695652173) branch5760 .nil) .nil)) (Tr.node (0) (Tr.node
    (-456871345029239766081871345) (Tr.node (267094017094017094017094017) branch7730 .nil)
    (Tr.node (0) branch5733 .nil)) (Tr.node (0) (Tr.node (277777777777777777777777778) branch6732
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7732 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-402792696025778732545649839) (Tr.node
    (191717791411042944785276073) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node
    (288350634371395617070357554) branch6504 .nil) (Tr.node (0) branch5354 .nil))) (Tr.node (0)
    (Tr.node (405092592592592592592592593) (Tr.node (284090909090909090909090909) branch4759
    .nil) .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6734 .nil) (Tr.node
    (0) branch4762 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-614570614570614570614570616`. -/
def branch7733 : Tr ℤ :=
  (Tr.node (-614570614570614570614570616) (Tr.node (471536351165980795610425242) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch7323 .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288850375505488157134604274) .nil .nil) (Tr.node (0) branch5938
    .nil)) (Tr.node (0) (Tr.node (-307629204265791632485643970) branch6174 .nil) (Tr.node (0)
    branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7734 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-592161929371231696813092163) (Tr.node (416666666666666666666666666)
    (Tr.node (216450216450216450216450216) .nil .nil) (Tr.node (0) branch4938 .nil)) (Tr.node (0)
    (Tr.node (-279017857142857142857142857) branch7326 .nil) .nil)) (Tr.node (0) (Tr.node
    (484496124031007751937984496) (Tr.node (-204248366013071895424836601) branch5760 .nil)
    (Tr.node (0) branch5736 .nil)) (Tr.node (0) (Tr.node (-324675324675324675324675324)
    branch6738 .nil) (Tr.node (0) branch4766 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7735 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1489640397773884746372992852) (Tr.node (-977422882481845046197662309)
    (Tr.node (-716011042097998619737750177) branch7517 branch7725) (Tr.node (0) branch7518
    branch7520)) (Tr.node (0) (Tr.node (-1801782246546500932465844751) branch7521 branch7727)
    (Tr.node (0) branch7321 branch7728))) (Tr.node (0) (Tr.node (2140525133991143060305530053)
    (Tr.node (-909259681189505750909259686) branch7729 branch7731) (Tr.node (0) branch7732
    branch7526)) (Tr.node (0) (Tr.node (1641852223677881572618414726) branch7733 branch7325)
    (Tr.node (0) branch7734 branch7144))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-134807225667295767053114046`. -/
def branch7736 : Tr ℤ :=
  (Tr.node (-134807225667295767053114046) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7737 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-601487314085739282589676292) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) (Tr.node (0) branch6147 .nil)) (Tr.node
    (0) (Tr.node (0) branch7329 .nil) (Tr.node (0) branch5157 .nil))) (Tr.node (0) (Tr.node
    (428921568627450980392156863) (Tr.node (0) branch7736 .nil) (Tr.node (0) branch4878 .nil))
    (Tr.node (0) (Tr.node (-326370757180156657963446475) branch6741 .nil) (Tr.node (0) branch4642
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7738 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-480433263452131376659678547) (Tr.node (378787878787878787878787878)
    .nil (Tr.node (0) branch6343 .nil)) (Tr.node (0) (Tr.node (-333111259160559626915389740)
    branch5695 .nil) .nil)) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (213310580204778156996587030) .nil .nil) (Tr.node (0) branch4566 .nil)) (Tr.node (0) (Tr.node
    (284090909090909090909090909) branch6949 .nil) (Tr.node (0) branch4963 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-133654103180967655707030205`. -/
def branch7739 : Tr ℤ :=
  (Tr.node (-133654103180967655707030205) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-730146092407238904054190680`. -/
def branch7740 : Tr ℤ :=
  (Tr.node (-730146092407238904054190680) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch6159
    .nil)) (Tr.node (0) (Tr.node (0) branch7335 .nil) (Tr.node (0) branch5362 .nil))) (Tr.node
    (0) (Tr.node (379774305555555555555555556) (Tr.node (245821042281219272369714847) branch7739
    .nil) (Tr.node (0) branch5743 .nil)) (Tr.node (0) (Tr.node (317258883248730964467005076)
    branch6425 .nil) (Tr.node (0) branch4773 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7741 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-532581453634085213032581455) (Tr.node (0) (Tr.node
    (251004016064257028112449799) .nil .nil) (Tr.node (0) branch5946 .nil)) (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) (Tr.node (0) branch4966 .nil))) (Tr.node (0)
    (Tr.node (506365740740740740740740742) (Tr.node (-208333333333333333333333333) .nil .nil)
    (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil)
    (Tr.node (0) branch4568 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `811688311688311688311688312`. -/
def branch7742 : Tr ℤ :=
  (Tr.node (811688311688311688311688312) (Tr.node (526094276094276094276094276) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) .nil .nil) (Tr.node (0) branch6542 .nil)) (Tr.node
    (0) (Tr.node (0) branch7534 .nil) (Tr.node (0) branch5364 .nil))) (Tr.node (0) (Tr.node
    (416666666666666666666666667) (Tr.node (234741784037558685446009389) .nil .nil) (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (-396510705789056304520222045) branch6953 .nil)
    (Tr.node (0) branch4968 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7743 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-427594070695553021664766248) (Tr.node
    (-171703296703296703296703296) .nil .nil) (Tr.node (0) branch6153 .nil)) (Tr.node (0)
    (Tr.node (-359971202303815694744420446) branch6833 .nil) .nil)) (Tr.node (0) (Tr.node
    (437937937937937937937937938) (Tr.node (-248015873015873015873015873) branch6998 .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6748 .nil) (Tr.node (0) branch4589
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-136574706364381316580169352`. -/
def branch7744 : Tr ℤ :=
  (Tr.node (-136574706364381316580169352) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7745 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-694444444444444444444444445) (Tr.node (443262411347517730496453900)
    (Tr.node (257997936016511867905056759) .nil .nil) (Tr.node (0) branch6159 .nil)) (Tr.node (0)
    (Tr.node (-368459837877671333824613117) branch6831 .nil) .nil)) (Tr.node (0) (Tr.node
    (450102880658436213991769548) (Tr.node (0) branch7744 .nil) (Tr.node (0) branch5559 .nil))
    (Tr.node (0) (Tr.node (325520833333333333333333333) branch6547 .nil) (Tr.node (0) branch4573
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-812999549701677361251829340`. -/
def branch7746 : Tr ℤ :=
  (Tr.node (-812999549701677361251829340) (Tr.node (528033794162826420890937021) (Tr.node
    (390625000000000000000000000) (Tr.node (215331610680447889750215331) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) branch7341 .nil) (Tr.node (0) branch5164
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) branch7581 .nil)
    (Tr.node (0) branch5288 .nil)) (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil)
    (Tr.node (0) branch4779 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7747 : Tr ℤ :=
  (Tr.node (0) (Tr.node (768849206349206349206349207) (Tr.node (418526785714285714285714286) .nil
    (Tr.node (0) branch5952 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    branch6934 .nil) (Tr.node (0) branch4973 .nil))) (Tr.node (0) (Tr.node
    (-436507936507936507936507937) (Tr.node (304878048780487804878048780) branch7539 .nil) .nil)
    (Tr.node (0) (Tr.node (361271676300578034682080924) branch6549 .nil) (Tr.node (0) branch4576
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7748 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2326602565760131906284764722) (Tr.node (0) (Tr.node
    (1110166288737717309145880577) branch7529 branch7737) (Tr.node (0) branch7530 branch7532))
    (Tr.node (0) (Tr.node (1440232525758841548315232527) branch7738 branch7148) (Tr.node (0)
    branch7740 branch7741))) (Tr.node (0) (Tr.node (-952322653056143962410260672) (Tr.node
    (1212952628968253968253968256) branch7742 branch7743) (Tr.node (0) branch7536 branch7537))
    (Tr.node (0) (Tr.node (0) branch7538 branch7745) (Tr.node (0) branch7746 branch7747))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `101296596434359805510534846`. -/
def branch7749 : Tr ℤ :=
  (Tr.node (101296596434359805510534846) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7750 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444446) (Tr.node (403225806451612903225806452)
    (Tr.node (239463601532567049808429118) .nil .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5167 .nil))) (Tr.node (0) (Tr.node (496031746031746031746031746)
    (Tr.node (251762336354481369587109768) branch7749 .nil) (Tr.node (0) branch5752 .nil))
    (Tr.node (0) (Tr.node (-328659070990359333917616126) branch5695 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7751 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-488628287135749822316986498) (Tr.node (365497076023391812865497076)
    (Tr.node (235849056603773584905660377) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) branch7347 .nil) (Tr.node (0) branch4724 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (264550264550264550264550264) .nil .nil) (Tr.node (0) branch5958 .nil))
    (Tr.node (0) (Tr.node (-303152789005658852061438965) branch6964 .nil) (Tr.node (0) branch4977
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7752 : Tr ℤ :=
  (Tr.node (0) (Tr.node (685307017543859649122807018) (Tr.node (-325520833333333333333333333)
    .nil (Tr.node (0) branch6166 .nil)) (Tr.node (0) (Tr.node (-366300366300366300366300366) .nil
    .nil) (Tr.node (0) branch5171 .nil))) (Tr.node (0) (Tr.node (-488553880513679508654383026)
    (Tr.node (269396551724137931034482758) branch5760 .nil) (Tr.node (0) branch4914 .nil))
    (Tr.node (0) (Tr.node (337837837837837837837837837) branch5157 .nil) (Tr.node (0) branch4582
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111557340473003123605533244`. -/
def branch7753 : Tr ℤ :=
  (Tr.node (111557340473003123605533244) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7754 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-565843621399176954732510289) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-349895031490552834149755073) branch6583 .nil) .nil)) (Tr.node (0) (Tr.node
    (-441250630358043368633383763) (Tr.node (222419928825622775800711743) branch7753 .nil)
    (Tr.node (0) branch5754 .nil)) (Tr.node (0) (Tr.node (-229779411764705882352941176)
    branch5921 .nil) (Tr.node (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7755 : Tr ℤ :=
  (Tr.node (0) (Tr.node (669642857142857142857142859) (Tr.node (446428571428571428571428572) .nil
    (Tr.node (0) branch5961 .nil)) (Tr.node (0) (Tr.node (0) branch6967 .nil) (Tr.node (0)
    branch4979 .nil))) (Tr.node (0) (Tr.node (-506365740740740740740740741) (Tr.node
    (293427230046948356807511737) .nil .nil) (Tr.node (0) branch5565 .nil)) (Tr.node (0) (Tr.node
    (-358851674641148325358851675) branch6557 .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-753794967768766895404449991`. -/
def branch7756 : Tr ℤ :=
  (Tr.node (-753794967768766895404449991) (Tr.node (-491898148148148148148148149) (Tr.node
    (-376128385155466399197592779) .nil (Tr.node (0) branch6356 .nil)) (Tr.node (0) (Tr.node
    (289351851851851851851851851) branch7547 .nil) (Tr.node (0) branch5375 .nil))) (Tr.node (0)
    (Tr.node (-393612235717498875393612236) (Tr.node (-283286118980169971671388101) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-248015873015873015873015873) branch5436 .nil) (Tr.node (0)
    branch4981 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-135685210312075983717774762`. -/
def branch7757 : Tr ℤ :=
  (Tr.node (-135685210312075983717774762) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7758 : Tr ℤ :=
  (Tr.node (0) (Tr.node (596788194444444444444444446) (Tr.node (0) (Tr.node
    (219876868953386103781882145) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0) (Tr.node
    (330687830687830687830687830) branch7158 .nil) (Tr.node (0) branch5175 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (228937728937728937728937728) branch7757 .nil) (Tr.node (0) branch5195
    .nil)) (Tr.node (0) (Tr.node (307881773399014778325123153) .nil .nil) (Tr.node (0) branch4586
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `848514911014911014911014913`. -/
def branch7759 : Tr ℤ :=
  (Tr.node (848514911014911014911014913) (Tr.node (572344322344322344322344323) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-338524035206499661475964793) branch5760 .nil) (Tr.node (0) branch5380
    .nil))) (Tr.node (0) (Tr.node (378787878787878787878787879) .nil (Tr.node (0) branch5964
    .nil)) (Tr.node (0) (Tr.node (-307125307125307125307125307) branch6970 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-85382513661202185792349726`. -/
def branch7760 : Tr ℤ :=
  (Tr.node (-85382513661202185792349726) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7761 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (390625000000000000000000000) .nil
    .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) branch7163 .nil) (Tr.node (0)
    branch5178 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-311526479750778816199376947)
    branch7760 .nil) (Tr.node (0) branch5568 .nil)) (Tr.node (0) (Tr.node
    (-260416666666666666666666667) branch6213 .nil) (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-134517083669626042507398439`. -/
def branch7762 : Tr ℤ :=
  (Tr.node (-134517083669626042507398439) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1093413188320595728003135414`. -/
def branch7763 : Tr ℤ :=
  (Tr.node (1093413188320595728003135414) (Tr.node (-685307017543859649122807018) (Tr.node
    (-416204217536071032186459489) (Tr.node (194704049844236760124610591) .nil .nil) (Tr.node (0)
    branch6170 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0) (Tr.node
    (-452196382428940568475452197) (Tr.node (289351851851851851851851851) branch7762 .nil)
    (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch6159 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7764 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1566141562385544257580528371) (Tr.node (-2394987664862738725051052367)
    (Tr.node (-703771537104870438203771539) branch7543 branch7750) (Tr.node (0) branch7346
    branch7545)) (Tr.node (0) (Tr.node (0) branch7751 branch7752) (Tr.node (0) branch7754
    branch7755))) (Tr.node (0) (Tr.node (-1496897774738813531240519015) (Tr.node
    (1236336091454125509853064038) branch7756 branch7758) (Tr.node (0) branch7549 branch7550))
    (Tr.node (0) (Tr.node (-912252175600764464227469571) branch7759 branch7761) (Tr.node (0)
    branch7763 branch7552))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `816385582010582010582010584`. -/
def branch7765 : Tr ℤ :=
  (Tr.node (816385582010582010582010584) (Tr.node (-453795379537953795379537955) (Tr.node
    (347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) branch5903 .nil) (Tr.node (0) branch5572
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node
    (0) branch5970 .nil)) (Tr.node (0) (Tr.node (326797385620915032679738562) branch6975 .nil)
    (Tr.node (0) branch4987 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7766 : Tr ℤ :=
  (Tr.node (0) (Tr.node (702711640211640211640211641) (Tr.node (-421822272215973003374578178)
    .nil (Tr.node (0) branch6174 .nil)) (Tr.node (0) (Tr.node (-356887937187723054960742326) .nil
    .nil) (Tr.node (0) branch5182 .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778)
    (Tr.node (-301750150875075437537718768) branch4759 .nil) (Tr.node (0) branch5764 .nil))
    (Tr.node (0) (Tr.node (-284090909090909090909090909) branch6765 .nil) (Tr.node (0) branch4789
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-667471289591105259308024287`. -/
def branch7767 : Tr ℤ :=
  (Tr.node (-667471289591105259308024287) (Tr.node (0) (Tr.node (347222222222222222222222222)
    (Tr.node (-171703296703296703296703296) .nil .nil) (Tr.node (0) branch6364 .nil)) (Tr.node
    (0) (Tr.node (321750321750321750321750321) branch6504 .nil) .nil)) (Tr.node (0) (Tr.node
    (379774305555555555555555556) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301932367149758454106280193) branch6978 .nil) (Tr.node (0) branch4675
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-104427736006683375104427736`. -/
def branch7768 : Tr ℤ :=
  (Tr.node (-104427736006683375104427736) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7769 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (437062937062937062937062937)
    (Tr.node (-265816055289739500265816055) .nil .nil) (Tr.node (0) branch6178 .nil)) (Tr.node
    (0) (Tr.node (-289351851851851851851851851) branch7169 .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (-485302273987798114254021077) (Tr.node (0) branch7768 .nil) (Tr.node
    (0) branch5577 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4599 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `952327615634067246970472780`. -/
def branch7770 : Tr ℤ :=
  (Tr.node (952327615634067246970472780) (Tr.node (520833333333333333333333334) (Tr.node
    (355113636363636363636363636) (Tr.node (-257069408740359897172236503) .nil .nil) (Tr.node (0)
    branch6367 .nil)) (Tr.node (0) (Tr.node (-217013888888888888888888888) branch7356 .nil)
    .nil)) (Tr.node (0) (Tr.node (469219219219219219219219220) (Tr.node
    (270562770562770562770562770) branch6788 .nil) .nil) (Tr.node (0) (Tr.node
    (294348508634222919937205652) branch6769 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-937810019841269841269841271`. -/
def branch7771 : Tr ℤ :=
  (Tr.node (-937810019841269841269841271) (Tr.node (-468643490115882753919563737) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) (Tr.node
    (0) branch6369 .nil)) (Tr.node (0) (Tr.node (0) branch7558 .nil) (Tr.node (0) branch5338
    .nil))) (Tr.node (0) (Tr.node (-391498881431767337807606265) .nil (Tr.node (0) branch5976
    .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch6981 .nil) (Tr.node (0)
    branch4992 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `101626016260162601626016260`. -/
def branch7772 : Tr ℤ :=
  (Tr.node (101626016260162601626016260) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7773 : Tr ℤ :=
  (Tr.node (0) (Tr.node (701121794871794871794871795) (Tr.node (357142857142857142857142857)
    (Tr.node (-263574064312071692145492883) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch7172 .nil) (Tr.node (0) branch5190 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (286368843069873997709049255) branch7772 .nil) .nil) (Tr.node (0)
    (Tr.node (318336162988115449915110357) branch6771 .nil) (Tr.node (0) branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-720603332543631051093737663`. -/
def branch7774 : Tr ℤ :=
  (Tr.node (-720603332543631051093737663) (Tr.node (454695767195767195767195768) (Tr.node
    (357142857142857142857142857) (Tr.node (208855472013366750208855472) .nil .nil) (Tr.node (0)
    branch6373 .nil)) (Tr.node (0) (Tr.node (0) branch7359 .nil) (Tr.node (0) branch5389 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0)
    branch5979 .nil)) (Tr.node (0) (Tr.node (292968750000000000000000000) branch5891 .nil)
    (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7775 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-182748538011695906432748538) .nil .nil)
    (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node (307503075030750307503075030) branch7178
    .nil) .nil)) (Tr.node (0) (Tr.node (434027777777777777777777779) (Tr.node
    (-310752019888129272840273461) branch5903 .nil) .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) branch6063 .nil) (Tr.node (0) branch4606 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `117481203007518796992481203`. -/
def branch7776 : Tr ℤ :=
  (Tr.node (117481203007518796992481203) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1345486111111111111111111114`. -/
def branch7777 : Tr ℤ :=
  (Tr.node (-1345486111111111111111111114) (Tr.node (659282700421940928270042195) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) .nil .nil) (Tr.node (0) branch6375 .nil)) (Tr.node
    (0) (Tr.node (-352858151023288637967537050) .nil .nil) (Tr.node (0) branch5192 .nil)))
    (Tr.node (0) (Tr.node (-449409347714432460195172059) (Tr.node (-186011904761904761904761904)
    branch7776 .nil) (Tr.node (0) branch5770 .nil)) (Tr.node (0) (Tr.node
    (294811320754716981132075471) .nil .nil) (Tr.node (0) branch4798 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2456479122771744780192576461`. -/
def branch7778 : Tr ℤ :=
  (Tr.node (-2456479122771744780192576461) (Tr.node (0) (Tr.node (-1152532913173904446653381812)
    (Tr.node (-680506362324544142725960912) branch7765 branch7766) (Tr.node (0) branch7555
    branch7168)) (Tr.node (0) (Tr.node (1301974554441659704817599558) branch7767 branch7769)
    (Tr.node (0) branch7770 branch7557))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1328538359788359788359788362) branch7771 branch7773) (Tr.node (0) branch7358 branch7560))
    (Tr.node (0) (Tr.node (1566162881952355636566162886) branch7774 branch7775) (Tr.node (0)
    branch7777 branch7562))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-135244793075466594536110359`. -/
def branch7779 : Tr ℤ :=
  (Tr.node (-135244793075466594536110359) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7780 : Tr ℤ :=
  (Tr.node (0) (Tr.node (561683006535947712418300655) (Tr.node (425170068027210884353741496)
    (Tr.node (242954324586977648202137998) .nil .nil) (Tr.node (0) branch6187 .nil)) (Tr.node (0)
    (Tr.node (298685782556750298685782556) branch7181 .nil) .nil)) (Tr.node (0) (Tr.node
    (-466666666666666666666666667) (Tr.node (-197784810126582278481012658) branch7779 .nil)
    (Tr.node (0) branch5773 .nil)) (Tr.node (0) (Tr.node (-329815303430079155672823219)
    branch6779 .nil) (Tr.node (0) branch4801 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-765346157295309837682719041`. -/
def branch7781 : Tr ℤ :=
  (Tr.node (-765346157295309837682719041) (Tr.node (598659003831417624521072798) (Tr.node
    (-396825396825396825396825397) (Tr.node (244140625000000000000000000) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) branch7364 .nil) .nil)) (Tr.node (0)
    (Tr.node (0) .nil (Tr.node (0) branch5775 .nil)) (Tr.node (0) (Tr.node (0) branch5958 .nil)
    (Tr.node (0) branch4803 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `889314058956916099773242633`. -/
def branch7782 : Tr ℤ :=
  (Tr.node (889314058956916099773242633) (Tr.node (-492831541218637992831541219) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) .nil .nil) (Tr.node (0) branch5130 .nil)) (Tr.node
    (0) (Tr.node (310559006211180124223602484) branch6190 .nil) .nil)) (Tr.node (0) (Tr.node
    (368265993265993265993265994) (Tr.node (214776632302405498281786941) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481482) .nil .nil) (Tr.node (0) branch5000
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-89285714285714285714285714`. -/
def branch7783 : Tr ℤ :=
  (Tr.node (-89285714285714285714285714) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7784 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-556379821958456973293768548) (Tr.node (-441696113074204946996466431)
    (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch6190 .nil)) (Tr.node
    (0) (Tr.node (275330396475770925110132158) branch7186 .nil) (Tr.node (0) branch4501 .nil)))
    (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node (298685782556750298685782556)
    branch7783 .nil) (Tr.node (0) branch5593 .nil)) (Tr.node (0) (Tr.node (0) branch6782 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-134084204880665057656208098`. -/
def branch7785 : Tr ℤ :=
  (Tr.node (-134084204880665057656208098) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7786 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) .nil .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-274122807017543859649122807)
    branch7367 .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node
    (408496732026143790849673204) (Tr.node (-297441998810232004759071980) branch7785 .nil) .nil)
    (Tr.node (0) (Tr.node (-297619047619047619047619047) branch6784 .nil) (Tr.node (0) branch4806
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-767195767195767195767195769`. -/
def branch7787 : Tr ℤ :=
  (Tr.node (-767195767195767195767195769) (Tr.node (0) (Tr.node (314070351758793969849246231)
    (Tr.node (239234449760765550239234449) .nil .nil) (Tr.node (0) branch6383 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5395 .nil))) (Tr.node
    (0) (Tr.node (423441734417344173441734417) (Tr.node (248015873015873015873015873) .nil .nil)
    (Tr.node (0) branch5988 .nil)) (Tr.node (0) (Tr.node (274122807017543859649122807) branch6993
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7788 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-759548611111111111111111111) (Tr.node (-334821428571428571428571429)
    (Tr.node (198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-363108206245461147421931735) .nil .nil) (Tr.node (0) branch5199 .nil))) (Tr.node (0)
    (Tr.node (-478927203065134099616858239) (Tr.node (254841997961264016309887869) branch6962
    .nil) (Tr.node (0) branch5252 .nil)) (Tr.node (0) (Tr.node (0) branch6786 .nil) (Tr.node (0)
    branch4613 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-133511348464619492656875834`. -/
def branch7789 : Tr ℤ :=
  (Tr.node (-133511348464619492656875834) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `940623162845385067607289832`. -/
def branch7790 : Tr ℤ :=
  (Tr.node (940623162845385067607289832) (Tr.node (0) (Tr.node (403225806451612903225806451)
    (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch6386 .nil)) (Tr.node
    (0) (Tr.node (334224598930481283422459893) branch7370 .nil) (Tr.node (0) branch5095 .nil)))
    (Tr.node (0) (Tr.node (462962962962962962962962963) (Tr.node (0) branch7789 .nil) (Tr.node
    (0) branch5779 .nil)) (Tr.node (0) (Tr.node (300480769230769230769230769) branch6788 .nil)
    (Tr.node (0) branch4808 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-994819223985890652557319226`. -/
def branch7791 : Tr ℤ :=
  (Tr.node (-994819223985890652557319226) (Tr.node (-527033730158730158730158731) (Tr.node
    (365497076023391812865497076) .nil (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7372 .nil) (Tr.node (0) branch5399 .nil))) (Tr.node (0)
    (Tr.node (-413711583924349881796690308) (Tr.node (-289184499710815500289184499) .nil .nil)
    (Tr.node (0) branch5990 .nil)) (Tr.node (0) (Tr.node (307881773399014778325123152) branch6995
    .nil) (Tr.node (0) branch4810 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-759428448381936754029777289`. -/
def branch7792 : Tr ℤ :=
  (Tr.node (-759428448381936754029777289) (Tr.node (-595238095238095238095238096) (Tr.node
    (381097560975609756097560975) (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0)
    branch6196 .nil)) (Tr.node (0) (Tr.node (0) branch7375 .nil) (Tr.node (0) branch4878 .nil)))
    (Tr.node (0) (Tr.node (-420026881720430107526881720) (Tr.node (-300300300300300300300300300)
    .nil .nil) (Tr.node (0) branch5297 .nil)) (Tr.node (0) (Tr.node (270562770562770562770562770)
    branch6791 .nil) (Tr.node (0) branch4813 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7793 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3189645963569102279338208931) (Tr.node (-1123610211018518993661512473)
    (Tr.node (0) branch7564 branch7780) (Tr.node (0) branch7781 branch7566)) (Tr.node (0)
    (Tr.node (1385089044422926001873370298) branch7782 branch7784) (Tr.node (0) branch7786
    branch7569))) (Tr.node (0) (Tr.node (2053829366889830888673209990) (Tr.node
    (-928007303482072879793986687) branch7787 branch7788) (Tr.node (0) branch7790 branch7572))
    (Tr.node (0) (Tr.node (1630743921039973671552618925) branch7791 branch7574) (Tr.node (0)
    branch7792 branch7575))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5050903584646256379368708558`. -/
def branch7794 : Tr ℤ :=
  (Tr.node (5050903584646256379368708558) (Tr.node (-4657944323206723629376658355) (Tr.node
    (-3354321639587118031297348597) (Tr.node (4436586036494236284834766885) branch7589
    branch7598) (Tr.node (0) branch7610 branch7624)) (Tr.node (0) (Tr.node
    (-2590553252015925475542971888) branch7640 branch7655) (Tr.node (0) branch7665 branch7681)))
    (Tr.node (0) (Tr.node (-3981895736655830200432284174) (Tr.node
    (-3179581977464889025431969968) branch7694 branch7709) (Tr.node (0) branch7723 branch7735))
    (Tr.node (0) (Tr.node (0) branch7748 branch7764) (Tr.node (0) branch7778 branch7793))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `113843351548269581056466302`. -/
def branch7795 : Tr ℤ :=
  (Tr.node (113843351548269581056466302) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `794321106821106821106821108`. -/
def branch7796 : Tr ℤ :=
  (Tr.node (794321106821106821106821108) (Tr.node (-461154513888888888888888889) (Tr.node
    (347222222222222222222222222) .nil (Tr.node (0) branch4413 .nil)) (Tr.node (0) (Tr.node
    (313283208020050125313283208) branch7379 .nil) (Tr.node (0) branch4474 .nil))) (Tr.node (0)
    (Tr.node (405844155844155844155844156) (Tr.node (-279017857142857142857142857) branch7795
    .nil) (Tr.node (0) branch5784 .nil)) (Tr.node (0) (Tr.node (292740046838407494145199063) .nil
    .nil) (Tr.node (0) branch4817 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `109361329833770778652668416`. -/
def branch7797 : Tr ℤ :=
  (Tr.node (109361329833770778652668416) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `830026455026455026455026457`. -/
def branch7798 : Tr ℤ :=
  (Tr.node (830026455026455026455026457) (Tr.node (528381642512077294685990339) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) (Tr.node (0)
    branch5362 .nil)) (Tr.node (0) (Tr.node (318877551020408163265306122) branch5325 .nil)
    (Tr.node (0) branch5209 .nil))) (Tr.node (0) (Tr.node (-396286231884057971014492754) (Tr.node
    (0) branch7797 .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0) (Tr.node
    (250000000000000000000000000) .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7799 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (239463601532567049808429118) .nil .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) (Tr.node
    (366568914956011730205278592) branch4878 .nil) .nil)) (Tr.node (0) (Tr.node
    (-421262254901960784313725491) (Tr.node (173611111111111111111111111) branch7385 .nil)
    (Tr.node (0) branch4703 .nil)) (Tr.node (0) (Tr.node (-355113636363636363636363636)
    branch6396 .nil) (Tr.node (0) branch4411 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `98039215686274509803921568`. -/
def branch7800 : Tr ℤ :=
  (Tr.node (98039215686274509803921568) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-719246031746031746031746033`. -/
def branch7801 : Tr ℤ :=
  (Tr.node (-719246031746031746031746033) (Tr.node (-462029569892473118279569893) (Tr.node
    (-279017857142857142857142857) (Tr.node (231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) branch6622 .nil) (Tr.node (0) branch5214
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) branch7800 .nil)
    (Tr.node (0) branch5244 .nil)) (Tr.node (0) (Tr.node (0) branch5449 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `129937629937629937629937629`. -/
def branch7802 : Tr ℤ :=
  (Tr.node (129937629937629937629937629) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7803 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-530478395061728395061728397) (Tr.node (-365497076023391812865497076)
    (Tr.node (211505922165820642978003384) .nil .nil) (Tr.node (0) branch6206 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-190548780487804878048780487) branch7802 .nil) (Tr.node (0) branch4415 .nil)) (Tr.node (0)
    (Tr.node (-312500000000000000000000000) branch6593 .nil) (Tr.node (0) branch4629 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `822782816830435878054925676`. -/
def branch7804 : Tr ℤ :=
  (Tr.node (822782816830435878054925676) (Tr.node (0) (Tr.node (-384221311475409836065573770)
    (Tr.node (-177556818181818181818181818) .nil .nil) (Tr.node (0) branch4528 .nil)) (Tr.node
    (0) (Tr.node (0) branch7196 .nil) (Tr.node (0) branch5216 .nil))) (Tr.node (0) (Tr.node
    (-405092592592592592592592593) (Tr.node (262054507337526205450733752) branch5501 .nil) .nil)
    (Tr.node (0) (Tr.node (304136253041362530413625304) branch6800 .nil) (Tr.node (0) branch4820
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1983436536989643401845010791`. -/
def branch7805 : Tr ℤ :=
  (Tr.node (-1983436536989643401845010791) (Tr.node (0) (Tr.node (-1059476737930685299106351741)
    (Tr.node (-1377865961199294532627865964) branch7796 branch7579) (Tr.node (0) branch7381
    branch7383)) (Tr.node (0) (Tr.node (-1030679998607630186577555002) branch7798 branch7582)
    (Tr.node (0) branch7583 branch7799))) (Tr.node (0) (Tr.node (1779056804606922786622510322)
    (Tr.node (-828195861678004535147392293) branch7801 branch7584) (Tr.node (0) branch7803
    branch7009)) (Tr.node (0) (Tr.node (1244968921321260502547052261) branch7804 branch7585)
    (Tr.node (0) branch7587 branch7588))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `127551020408163265306122448`. -/
def branch7806 : Tr ℤ :=
  (Tr.node (127551020408163265306122448) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7807 : Tr ℤ :=
  (Tr.node (0) (Tr.node (424382716049382716049382717) (Tr.node (368731563421828908554572271)
    (Tr.node (-245098039215686274509803921) .nil .nil) (Tr.node (0) branch6402 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) branch7392 .nil) .nil)) (Tr.node (0) (Tr.node (0)
    (Tr.node (-198412698412698412698412698) branch7806 .nil) (Tr.node (0) branch5796 .nil))
    (Tr.node (0) (Tr.node (-294811320754716981132075471) branch6805 .nil) (Tr.node (0) branch4826
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-651311249137336093857832993`. -/
def branch7808 : Tr ℤ :=
  (Tr.node (-651311249137336093857832993) (Tr.node (602324263038548752834467121) (Tr.node
    (359195402298850574712643678) .nil (Tr.node (0) branch6213 .nil)) (Tr.node (0) (Tr.node
    (-341530054644808743169398907) branch7202 .nil) .nil)) (Tr.node (0) (Tr.node
    (385802469135802469135802470) (Tr.node (274725274725274725274725274) branch7253 .nil)
    (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node (217013888888888888888888888) branch6049
    .nil) (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-670561434450323339212228103`. -/
def branch7809 : Tr ℤ :=
  (Tr.node (-670561434450323339212228103) (Tr.node (454695767195767195767195768) (Tr.node
    (332446808510638297872340425) (Tr.node (-187687687687687687687687687) .nil .nil) (Tr.node (0)
    branch5869 .nil)) (Tr.node (0) (Tr.node (250501002004008016032064128) branch7204 .nil)
    (Tr.node (0) branch4448 .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (274122807017543859649122807) branch7018 .nil) (Tr.node (0) branch5799 .nil)) (Tr.node (0)
    (Tr.node (290247678018575851393188855) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7810 : Tr ℤ :=
  (Tr.node (0) (Tr.node (679347826086956521739130437) (Tr.node (416666666666666666666666667)
    (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch6011 .nil)) (Tr.node
    (0) (Tr.node (304136253041362530413625304) .nil .nil) (Tr.node (0) branch5029 .nil)))
    (Tr.node (0) (Tr.node (441919191919191919191919192) (Tr.node (289351851851851851851851851)
    branch6547 .nil) (Tr.node (0) branch5417 .nil)) (Tr.node (0) (Tr.node (0) branch5157 .nil)
    (Tr.node (0) branch4423 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `121477162293488824101068999`. -/
def branch7811 : Tr ℤ :=
  (Tr.node (121477162293488824101068999) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-744047619047619047619047619`. -/
def branch7812 : Tr ℤ :=
  (Tr.node (-744047619047619047619047619) (Tr.node (0) (Tr.node (-375000000000000000000000000)
    (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node
    (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch5223 .nil)))
    (Tr.node (0) (Tr.node (-392025089605734767025089606) (Tr.node (-204248366013071895424836601)
    branch7811 .nil) (Tr.node (0) branch5801 .nil)) (Tr.node (0) (Tr.node (0) branch6810 .nil)
    (Tr.node (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `970422891378773731714908189`. -/
def branch7813 : Tr ℤ :=
  (Tr.node (970422891378773731714908189) (Tr.node (0) (Tr.node (-400641025641025641025641026)
    (Tr.node (-255102040816326530612244897) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) branch7209 .nil) (Tr.node (0) branch5226 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-293427230046948356807511737) branch6593 .nil) (Tr.node (0) branch5221
    .nil)) (Tr.node (0) (Tr.node (-314597315436241610738255034) branch5265 .nil) (Tr.node (0)
    branch4640 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7814 : Tr ℤ :=
  (Tr.node (0) (Tr.node (698953823953823953823953825) (Tr.node (-347222222222222222222222222)
    .nil (Tr.node (0) branch4715 .nil)) (Tr.node (0) (Tr.node (-297619047619047619047619047)
    branch7018 .nil) (Tr.node (0) branch4829 .nil))) (Tr.node (0) (Tr.node
    (-528381642512077294685990339) (Tr.node (301932367149758454106280193) branch7398 .nil)
    (Tr.node (0) branch5422 .nil)) (Tr.node (0) (Tr.node (352112676056338028169014084) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-973462301587301587301587304`. -/
def branch7815 : Tr ℤ :=
  (Tr.node (-973462301587301587301587304) (Tr.node (-502558479532163742690058480) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) (Tr.node (0) branch6220 .nil)) (Tr.node (0)
    (Tr.node (308641975308641975308641975) branch6817 .nil) (Tr.node (0) branch5228 .nil)))
    (Tr.node (0) (Tr.node (-409644194756554307116104870) (Tr.node (-198412698412698412698412698)
    branch6176 .nil) (Tr.node (0) branch5805 .nil)) (Tr.node (0) (Tr.node
    (-306372549019607843137254902) .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7816 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1783352640788107684760111352) (Tr.node (1677648864977213124621493746)
    (Tr.node (-686177248677248677248677252) branch7807 branch7012) (Tr.node (0) branch7808
    branch7394)) (Tr.node (0) (Tr.node (0) branch7809 branch7810) (Tr.node (0) branch7592
    branch7396))) (Tr.node (0) (Tr.node (-1494510542322326734733463133) (Tr.node (0) branch7812
    branch7017) (Tr.node (0) branch7813 branch7814)) (Tr.node (0) (Tr.node
    (1440251361930559925547394222) branch7815 branch7596) (Tr.node (0) branch7597 branch7402))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `97732603596559812353401094`. -/
def branch7817 : Tr ℤ :=
  (Tr.node (97732603596559812353401094) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-684996220710506424792139079`. -/
def branch7818 : Tr ℤ :=
  (Tr.node (-684996220710506424792139079) (Tr.node (-520833333333333333333333333) (Tr.node
    (-367647058823529411764705883) (Tr.node (237191650853889943074003795) .nil .nil) (Tr.node (0)
    branch6413 .nil)) (Tr.node (0) (Tr.node (244618395303326810176125244) branch7404 .nil)
    (Tr.node (0) branch5278 .nil))) (Tr.node (0) (Tr.node (408496732026143790849673203) (Tr.node
    (0) branch7817 .nil) (Tr.node (0) branch5811 .nil)) (Tr.node (0) (Tr.node
    (-293887147335423197492163009) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `125628140703517587939698492`. -/
def branch7819 : Tr ℤ :=
  (Tr.node (125628140703517587939698492) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7820 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-516141141141141141141141143) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) (Tr.node (0) branch6225 .nil)) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch6897 .nil) (Tr.node (0) branch5020 .nil))) (Tr.node (0)
    (Tr.node (-416666666666666666666666667) (Tr.node (0) branch7819 .nil) (Tr.node (0) branch5501
    .nil)) (Tr.node (0) (Tr.node (-309405940594059405940594059) branch6817 .nil) (Tr.node (0)
    branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-131440588853838065194532071`. -/
def branch7821 : Tr ℤ :=
  (Tr.node (-131440588853838065194532071) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-658369408369408369408369409`. -/
def branch7822 : Tr ℤ :=
  (Tr.node (-658369408369408369408369409) (Tr.node (556865828092243186582809224) (Tr.node (0)
    .nil (Tr.node (0) branch5221 .nil)) (Tr.node (0) (Tr.node (-333333333333333333333333333)
    branch7217 .nil) .nil)) (Tr.node (0) (Tr.node (-303819444444444444444444445) (Tr.node
    (-284738041002277904328018223) branch7821 .nil) (Tr.node (0) branch5813 .nil)) (Tr.node (0)
    (Tr.node (301204819277108433734939759) branch5449 .nil) (Tr.node (0) branch4837 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7823 : Tr ℤ :=
  (Tr.node (0) (Tr.node (644841269841269841269841271) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) .nil .nil) (Tr.node (0) branch6023 .nil)) (Tr.node (0)
    (Tr.node (336927223719676549865229110) branch6871 .nil) (Tr.node (0) branch5041 .nil)))
    (Tr.node (0) (Tr.node (450102880658436213991769548) (Tr.node (162760416666666666666666666)
    branch7602 .nil) (Tr.node (0) branch5624 .nil)) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7824 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (448564593301435406698564593) (Tr.node
    (205930807248764415156507413) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318066157760814249363867684) branch7026 .nil) (Tr.node (0) branch4840 .nil))) (Tr.node (0)
    (Tr.node (389739229024943310657596373) (Tr.node (308641975308641975308641975) branch5903
    .nil) .nil) (Tr.node (0) (Tr.node (356125356125356125356125356) branch6418 .nil) (Tr.node (0)
    branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-130890052356020942408376963`. -/
def branch7825 : Tr ℤ :=
  (Tr.node (-130890052356020942408376963) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `875904159132007233273056059`. -/
def branch7826 : Tr ℤ :=
  (Tr.node (875904159132007233273056059) (Tr.node (-465785907859078590785907860) (Tr.node (0)
    (Tr.node (205254515599343185550082101) .nil .nil) (Tr.node (0) branch5157 .nil)) (Tr.node (0)
    (Tr.node (288018433179723502304147465) branch7410 .nil) (Tr.node (0) branch5236 .nil)))
    (Tr.node (0) (Tr.node (-372023809523809523809523810) (Tr.node (211505922165820642978003384)
    branch7825 .nil) (Tr.node (0) branch5816 .nil)) (Tr.node (0) (Tr.node
    (271739130434782608695652174) .nil .nil) (Tr.node (0) branch4842 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7827 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-398936170212765957446808510) (Tr.node
    (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-344352617079889807162534435) branch7221 .nil) (Tr.node (0) branch5239 .nil))) (Tr.node (0)
    (Tr.node (-426413255360623781676413256) (Tr.node (243664717348927875243664717) branch5921
    .nil) .nil) (Tr.node (0) (Tr.node (313283208020050125313283208) branch6618 .nil) (Tr.node (0)
    branch4654 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2346196834603279200348538446`. -/
def branch7828 : Tr ℤ :=
  (Tr.node (-2346196834603279200348538446) (Tr.node (2430740209134120031320130826) (Tr.node
    (1625467524516642607568847905) (Tr.node (1021825396825396825396825399) branch7818 branch7600)
    (Tr.node (0) branch7820 branch7407)) (Tr.node (0) (Tr.node (1259975375266122294984773768)
    branch7822 branch7823) (Tr.node (0) branch7408 branch7824))) (Tr.node (0) (Tr.node
    (1915741107957892804259194627) (Tr.node (1176196488696488696488696492) branch7826 branch7604)
    (Tr.node (0) branch7827 branch7413)) (Tr.node (0) (Tr.node (-858687038569310037454081776)
    branch7605 branch7606) (Tr.node (0) branch7608 branch7609))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-707455113192818110850897737`. -/
def branch7829 : Tr ℤ :=
  (Tr.node (-707455113192818110850897737) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch6243 .nil)) (Tr.node (0)
    (Tr.node (299760191846522781774580335) branch7416 .nil) (Tr.node (0) branch5244 .nil)))
    (Tr.node (0) (Tr.node (-385802469135802469135802470) (Tr.node (-280898876404494382022471910)
    branch7061 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6618 .nil) (Tr.node (0) branch4851
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-92047128129602356406480117`. -/
def branch7830 : Tr ℤ :=
  (Tr.node (-92047128129602356406480117) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-752590388007054673721340390`. -/
def branch7831 : Tr ℤ :=
  (Tr.node (-752590388007054673721340390) (Tr.node (481442577030812324929971990) (Tr.node
    (328947368421052631578947369) (Tr.node (-253549695740365111561866125) .nil .nil) (Tr.node (0)
    branch6233 .nil)) (Tr.node (0) (Tr.node (-223214285714285714285714285) branch7228 .nil)
    (Tr.node (0) branch5246 .nil))) (Tr.node (0) (Tr.node (450937950937950937950937951) (Tr.node
    (281531531531531531531531531) branch7830 .nil) (Tr.node (0) branch5636 .nil)) (Tr.node (0)
    (Tr.node (297619047619047619047619047) branch6831 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-131717597471022128556375131`. -/
def branch7832 : Tr ℤ :=
  (Tr.node (-131717597471022128556375131) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7833 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-482253086419753086419753087) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node
    (0) (Tr.node (316455696202531645569620253) branch7230 .nil) .nil)) (Tr.node (0) (Tr.node
    (-402854511970534069981583794) (Tr.node (-178062678062678062678062678) branch7832 .nil)
    (Tr.node (0) branch4813 .nil)) (Tr.node (0) (Tr.node (264830508474576271186440678) branch6833
    .nil) (Tr.node (0) branch4854 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063493`. -/
def branch7834 : Tr ℤ :=
  (Tr.node (-992063492063492063492063493) (Tr.node (-473484848484848484848484849) (Tr.node
    (343406593406593406593406593) (Tr.node (216262975778546712802768166) .nil .nil) (Tr.node (0)
    branch6240 .nil)) (Tr.node (0) (Tr.node (0) branch7424 .nil) (Tr.node (0) branch5066 .nil)))
    (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node (-283446712018140589569160997)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-299520766773162939297124601) branch6838 .nil)
    (Tr.node (0) branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `923520923520923520923520926`. -/
def branch7835 : Tr ℤ :=
  (Tr.node (923520923520923520923520926) (Tr.node (-545634920634920634920634922) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) .nil .nil) (Tr.node (0) branch5244 .nil)) (Tr.node
    (0) (Tr.node (-346260387811634349030470914) branch7234 .nil) (Tr.node (0) branch5252 .nil)))
    (Tr.node (0) (Tr.node (375859106529209621993127148) (Tr.node (-200320512820512820512820512)
    branch7618 .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4664
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7836 : Tr ℤ :=
  (Tr.node (0) (Tr.node (597075249853027630805408585) (Tr.node (-466417910447761194029850747)
    (Tr.node (-210437710437710437710437710) .nil .nil) (Tr.node (0) branch6040 .nil)) (Tr.node
    (0) (Tr.node (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859 .nil)))
    (Tr.node (0) (Tr.node (-492680180180180180180180181) (Tr.node (277777777777777777777777777)
    branch7426 .nil) (Tr.node (0) branch5278 .nil)) (Tr.node (0) (Tr.node
    (326655052264808362369337979) branch6046 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `683421516754850088183421519`. -/
def branch7837 : Tr ℤ :=
  (Tr.node (683421516754850088183421519) (Tr.node (-591856060606060606060606060) (Tr.node
    (372023809523809523809523810) .nil (Tr.node (0) branch6243 .nil)) (Tr.node (0) (Tr.node
    (313283208020050125313283208) .nil .nil) (Tr.node (0) branch5254 .nil))) (Tr.node (0)
    (Tr.node (440140845070422535211267606) (Tr.node (-288683602771362586605080831) branch6159
    .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0) (Tr.node (0) branch6840 .nil) (Tr.node (0)
    branch4666 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-742168710918710918710918714`. -/
def branch7838 : Tr ℤ :=
  (Tr.node (-742168710918710918710918714) (Tr.node (0) (Tr.node (363372093023255813953488372)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) branch6046 .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7622 .nil) (Tr.node (0) branch5642
    .nil)) (Tr.node (0) (Tr.node (-324394463667820069204152249) branch6597 .nil) (Tr.node (0)
    branch4668 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-130072840790842872008324661`. -/
def branch7839 : Tr ℤ :=
  (Tr.node (-130072840790842872008324661) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7840 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795361247947454844006568146) (Tr.node (-485751295336787564766839378)
    (Tr.node (0) branch7839 .nil) (Tr.node (0) branch5832 .nil)) (Tr.node (0) (Tr.node
    (365497076023391812865497076) branch6843 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-444121447028423772609819122) (Tr.node (-324675324675324675324675324) .nil .nil)
    (Tr.node (0) branch5449 .nil)) (Tr.node (0) (Tr.node (-301932367149758454106280193)
    branch6438 .nil) (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7841 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2644107581535631306839348632) (Tr.node (-958626288587963410693861113)
    (Tr.node (-1432550016534391534391534395) branch7829 branch7037) (Tr.node (0) branch7831
    branch7420)) (Tr.node (0) (Tr.node (-900915257118264637061629545) branch7833 branch7613)
    (Tr.node (0) branch7614 branch7615))) (Tr.node (0) (Tr.node (-1209206020806532898749525076)
    (Tr.node (-900167084377610693400167086) branch7834 branch7617) (Tr.node (0) branch7835
    branch7836)) (Tr.node (0) (Tr.node (0) branch7837 branch7621) (Tr.node (0) branch7838
    branch7840))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7842 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-449346405228758169934640524) (Tr.node (0) (Tr.node
    (-244379276637341153470185728) .nil .nil) (Tr.node (0) branch6441 .nil)) (Tr.node (0)
    (Tr.node (-325945241199478487614080834) branch5477 .nil) (Tr.node (0) branch5252 .nil)))
    (Tr.node (0) (Tr.node (-380765883376849434290687555) (Tr.node (209380234505862646566164154)
    .nil .nil) (Tr.node (0) branch4623 .nil)) (Tr.node (0) (Tr.node
    (-211148648648648648648648649) .nil .nil) (Tr.node (0) branch4865 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-132485426603073661897191308`. -/
def branch7843 : Tr ℤ :=
  (Tr.node (-132485426603073661897191308) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-630743525480367585630743528`. -/
def branch7844 : Tr ℤ :=
  (Tr.node (-630743525480367585630743528) (Tr.node (0) (Tr.node (325520833333333333333333333)
    (Tr.node (189107413010590015128593040) .nil .nil) (Tr.node (0) branch6247 .nil)) (Tr.node (0)
    (Tr.node (-340136054421768707482993197) branch7240 .nil) (Tr.node (0) branch5259 .nil)))
    (Tr.node (0) (Tr.node (392025089605734767025089606) (Tr.node (-231481481481481481481481481)
    branch7843 .nil) .nil) (Tr.node (0) (Tr.node (308641975308641975308641975) branch6217 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-652438152438152438152438154`. -/
def branch7845 : Tr ℤ :=
  (Tr.node (-652438152438152438152438154) (Tr.node (542534722222222222222222223) (Tr.node
    (-378787878787878787878787879) (Tr.node (-248262164846077457795431976) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) branch6784 .nil) (Tr.node (0) branch5261
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) branch6949 .nil)
    (Tr.node (0) branch5837 .nil)) (Tr.node (0) (Tr.node (289351851851851851851851852) branch6848
    .nil) (Tr.node (0) branch4867 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7846 : Tr ℤ :=
  (Tr.node (0) (Tr.node (667735042735042735042735043) (Tr.node (-435034802784222737819025522)
    .nil .nil) (Tr.node (0) (Tr.node (350140056022408963585434173) branch7053 .nil) (Tr.node (0)
    branch4977 .nil))) (Tr.node (0) (Tr.node (419061302681992337164750958) (Tr.node
    (-306748466257668711656441717) branch6900 .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0)
    (Tr.node (-277777777777777777777777777) branch6273 .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-130821559392987964416535845`. -/
def branch7847 : Tr ℤ :=
  (Tr.node (-130821559392987964416535845) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7848 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-542534722222222222222222222) (Tr.node (-372763419483101391650099403)
    .nil (Tr.node (0) branch5130 .nil)) (Tr.node (0) (Tr.node (274122807017543859649122807)
    branch7434 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node
    (-388888888888888888888888889) (Tr.node (-281848928974069898534385569) branch7847 .nil)
    (Tr.node (0) branch5841 .nil)) (Tr.node (0) (Tr.node (0) branch6851 .nil) (Tr.node (0)
    branch4870 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `902202668507016333103289627`. -/
def branch7849 : Tr ℤ :=
  (Tr.node (902202668507016333103289627) (Tr.node (454695767195767195767195768) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch6256 .nil)) (Tr.node (0) (Tr.node (-336473755047106325706594885) branch5695 .nil)
    (Tr.node (0) branch5265 .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) (Tr.node
    (0) branch6817 .nil) (Tr.node (0) branch5844 .nil)) (Tr.node (0) (Tr.node
    (-304878048780487804878048780) branch6470 .nil) (Tr.node (0) branch4874 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7850 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1604455129198112129824712993) (Tr.node (1519627870598543247908596769)
    (Tr.node (-777510078105316200554295795) branch7842 branch7626) (Tr.node (0) branch7844
    branch7433)) (Tr.node (0) (Tr.node (1352484219808781212289984223) branch7845 branch7846)
    (Tr.node (0) branch7630 branch7631))) (Tr.node (0) (Tr.node (1695318798586782350746340421)
    (Tr.node (1224997318747318747318747322) branch7848 branch7633) (Tr.node (0) branch7436
    branch7437)) (Tr.node (0) (Tr.node (1385089044422926001873370299) branch7849 branch7636)
    (Tr.node (0) branch7638 branch7639))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-701703445605884630274874180`. -/
def branch7851 : Tr ℤ :=
  (Tr.node (-701703445605884630274874180) (Tr.node (424382716049382716049382717) (Tr.node
    (-369822485207100591715976331) .nil (Tr.node (0) branch6453 .nil)) (Tr.node (0) (Tr.node (0)
    branch7440 .nil) (Tr.node (0) branch5269 .nil))) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0)
    branch5392 .nil)) (Tr.node (0) (Tr.node (-295275590551181102362204725) branch6859 .nil)
    (Tr.node (0) branch4878 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7852 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) .nil .nil)
    (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947368) branch7250
    .nil) (Tr.node (0) branch5271 .nil))) (Tr.node (0) (Tr.node (394144144144144144144144145)
    (Tr.node (-181159420289855072463768115) branch6233 .nil) (Tr.node (0) branch5658 .nil))
    (Tr.node (0) (Tr.node (-310945273631840796019900497) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7853 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-548245614035087719298245615) (Tr.node (438596491228070175438596491)
    (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0) branch6063 .nil)) (Tr.node (0)
    (Tr.node (-366032210834553440702781844) branch7065 .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-217013888888888888888888888) branch5880 .nil)
    (Tr.node (0) branch4651 .nil)) (Tr.node (0) (Tr.node (294811320754716981132075471) branch6650
    .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7854 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-471536351165980795610425242) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) .nil .nil) (Tr.node (0) branch6263 .nil)) (Tr.node (0)
    (Tr.node (-331125827814569536423841059) branch7446 .nil) .nil)) (Tr.node (0) (Tr.node
    (-393081761006289308176100630) (Tr.node (-192901234567901234567901234) branch6367 .nil)
    (Tr.node (0) branch5682 .nil)) (Tr.node (0) (Tr.node (284090909090909090909090909) branch6176
    .nil) (Tr.node (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-690559858481545228533180342`. -/
def branch7855 : Tr ℤ :=
  (Tr.node (-690559858481545228533180342) (Tr.node (627955082742316784869976360) (Tr.node
    (-401498929336188436830835118) .nil (Tr.node (0) branch5244 .nil)) (Tr.node (0) (Tr.node (0)
    branch7253 .nil) (Tr.node (0) branch5278 .nil))) (Tr.node (0) (Tr.node
    (459558823529411764705882353) (Tr.node (283446712018140589569160997) branch7648 .nil)
    (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node (-288018433179723502304147465) .nil
    .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7856 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-516277939747327502429543248) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (-289351851851851851851851851) branch6049 .nil) (Tr.node (0) branch4885 .nil)))
    (Tr.node (0) (Tr.node (461497890295358649789029536) (Tr.node (238095238095238095238095238)
    branch7448 .nil) (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node
    (322164948453608247422680413) .nil .nil) (Tr.node (0) branch4485 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `99127676447264076130055511`. -/
def branch7857 : Tr ℤ :=
  (Tr.node (99127676447264076130055511) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `759755291005291005291005294`. -/
def branch7858 : Tr ℤ :=
  (Tr.node (759755291005291005291005294) (Tr.node (-504772393538913362701908958) (Tr.node
    (-388198757763975155279503106) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) branch6610 .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-394570707070707070707070707) (Tr.node
    (-288350634371395617070357554) branch7857 .nil) (Tr.node (0) branch5856 .nil)) (Tr.node (0)
    (Tr.node (267857142857142857142857143) branch6425 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-130005200208008320332813312`. -/
def branch7859 : Tr ℤ :=
  (Tr.node (-130005200208008320332813312) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7860 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-579334787350054525627044712) (Tr.node (-372023809523809523809523810)
    (Tr.node (231481481481481481481481481) branch7859 .nil) .nil) (Tr.node (0) (Tr.node
    (291375291375291375291375291) branch5449 .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-324254215304798962386511024) branch7451 .nil) (Tr.node (0) branch5471
    .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch5930 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7861 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1601380972795682764444659289) (Tr.node (-1048246736357978779867361753)
    (Tr.node (1005842151675485008818342156) branch7851 branch7643) (Tr.node (0) branch7852
    branch7064)) (Tr.node (0) (Tr.node (0) branch7443 branch7853) (Tr.node (0) branch7645
    branch7646))) (Tr.node (0) (Tr.node (0) (Tr.node (1192847570314675577833472573) branch7854
    branch7068) (Tr.node (0) branch7855 branch7856)) (Tr.node (0) (Tr.node
    (-998426350869959892516283497) branch7858 branch7652) (Tr.node (0) branch7654 branch7860))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-690476190476190476190476192`. -/
def branch7862 : Tr ℤ :=
  (Tr.node (-690476190476190476190476192) (Tr.node (523915187376725838264299803) (Tr.node
    (-274122807017543859649122807) (Tr.node (183553597650513950073421439) .nil .nil) (Tr.node (0)
    branch6466 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node
    (0) branch5474 .nil))) (Tr.node (0) (Tr.node (-382764654418197725284339458) (Tr.node
    (-279955207166853303471444568) branch6817 .nil) (Tr.node (0) branch5859 .nil)) (Tr.node (0)
    (Tr.node (0) branch6869 .nil) (Tr.node (0) branch4891 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `844172545561434450323339214`. -/
def branch7863 : Tr ℤ :=
  (Tr.node (844172545561434450323339214) (Tr.node (-518476621417797888386123681) (Tr.node
    (-393081761006289308176100629) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) branch7259 .nil) (Tr.node (0) branch5285
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) branch7561 .nil)
    .nil) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6871 .nil) (Tr.node (0)
    branch4696 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-131509731720147290899526564`. -/
def branch7864 : Tr ℤ :=
  (Tr.node (-131509731720147290899526564) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-923170194003527336860670195`. -/
def branch7865 : Tr ℤ :=
  (Tr.node (-923170194003527336860670195) (Tr.node (-483473980309423347398030944) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) .nil .nil) (Tr.node (0) branch6267 .nil)) (Tr.node
    (0) (Tr.node (277777777777777777777777777) branch6383 .nil) .nil)) (Tr.node (0) (Tr.node
    (-399543378995433789954337899) (Tr.node (-186011904761904761904761904) branch7864 .nil)
    (Tr.node (0) branch5411 .nil)) (Tr.node (0) (Tr.node (279017857142857142857142857) .nil .nil)
    (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7866 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-541907514450867052023121389) (Tr.node (0) (Tr.node
    (257201646090534979423868312) .nil .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch7077 .nil) (Tr.node (0) branch5084 .nil))) (Tr.node (0)
    (Tr.node (518242122719734660033167496) (Tr.node (-307503075030750307503075030) branch7426
    .nil) (Tr.node (0) branch5479 .nil)) (Tr.node (0) (Tr.node (315656565656565656565656565)
    branch6663 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-81699346405228758169934640`. -/
def branch7867 : Tr ℤ :=
  (Tr.node (-81699346405228758169934640) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-737688237688237688237688238`. -/
def branch7868 : Tr ℤ :=
  (Tr.node (-737688237688237688237688238) (Tr.node (424382716049382716049382717) (Tr.node
    (-374251497005988023952095808) (Tr.node (-246791707798617966436327739) .nil .nil) (Tr.node
    (0) branch5760 .nil)) (Tr.node (0) (Tr.node (247524752475247524752475247) branch5880 .nil)
    .nil)) (Tr.node (0) (Tr.node (-361689814814814814814814815) (Tr.node
    (-282485875706214689265536723) branch7867 .nil) (Tr.node (0) branch5867 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch6875 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-133191262653169952051145444`. -/
def branch7869 : Tr ℤ :=
  (Tr.node (-133191262653169952051145444) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `982490949596212754107490951`. -/
def branch7870 : Tr ℤ :=
  (Tr.node (982490949596212754107490951) (Tr.node (502558479532163742690058480) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) (Tr.node (0) branch6273 .nil)) (Tr.node
    (0) (Tr.node (318877551020408163265306122) branch6547 .nil) (Tr.node (0) branch4686 .nil)))
    (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node (0) branch7869 .nil) (Tr.node
    (0) branch5275 .nil)) (Tr.node (0) (Tr.node (-244140625000000000000000000) branch6668 .nil)
    (Tr.node (0) branch4703 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `694444444444444444444444447`. -/
def branch7871 : Tr ℤ :=
  (Tr.node (694444444444444444444444447) (Tr.node (-588037634408602150537634408) (Tr.node
    (337230215827338129496402878) .nil (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node
    (-337381916329284750337381916) branch7265 .nil) (Tr.node (0) branch5292 .nil))) (Tr.node (0)
    (Tr.node (-408496732026143790849673204) (Tr.node (0) branch6614 .nil) (Tr.node (0) branch5869
    .nil)) (Tr.node (0) (Tr.node (-284090909090909090909090909) branch6878 .nil) (Tr.node (0)
    branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-129870129870129870129870129`. -/
def branch7872 : Tr ℤ :=
  (Tr.node (-129870129870129870129870129) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7873 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (400641025641025641025641026) (Tr.node
    (207986688851913477537437603) branch7872 .nil) (Tr.node (0) branch5872 .nil)) (Tr.node (0)
    (Tr.node (-387596899224806201550387596) .nil .nil) (Tr.node (0) branch4900 .nil))) (Tr.node
    (0) (Tr.node (486111111111111111111111112) (Tr.node (295508274231678486997635933) branch7466
    .nil) .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) branch6473 .nil) (Tr.node
    (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2372047178270328634912034443`. -/
def branch7874 : Tr ℤ :=
  (Tr.node (-2372047178270328634912034443) (Tr.node (2507158699066864350029361817) (Tr.node
    (1746030796121580879173786176) (Tr.node (0) branch7862 branch7658) (Tr.node (0) branch7863
    branch7456)) (Tr.node (0) (Tr.node (-840854239977046994590854244) branch7865 branch7866)
    (Tr.node (0) branch7262 branch7661))) (Tr.node (0) (Tr.node (-1345522066546044897996884227)
    (Tr.node (-973345312967954477388439657) branch7868 branch7663) (Tr.node (0) branch7870
    branch7463)) (Tr.node (0) (Tr.node (0) branch7871 branch7664) (Tr.node (0) branch7267
    branch7873))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `114259597806215722120658135`. -/
def branch7875 : Tr ℤ :=
  (Tr.node (114259597806215722120658135) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-883556547619047619047619049`. -/
def branch7876 : Tr ℤ :=
  (Tr.node (-883556547619047619047619049) (Tr.node (520833333333333333333333334) (Tr.node
    (370919881305637982195845697) .nil (Tr.node (0) branch6476 .nil)) (Tr.node (0) (Tr.node
    (308641975308641975308641975) .nil .nil) (Tr.node (0) branch5295 .nil))) (Tr.node (0)
    (Tr.node (352254428341384863123993559) (Tr.node (0) branch7875 .nil) (Tr.node (0) branch4938
    .nil)) (Tr.node (0) (Tr.node (-296208530805687203791469194) .nil .nil) (Tr.node (0)
    branch4829 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-132908027644869750132908027`. -/
def branch7877 : Tr ℤ :=
  (Tr.node (-132908027644869750132908027) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `916510508524397413286302177`. -/
def branch7878 : Tr ℤ :=
  (Tr.node (916510508524397413286302177) (Tr.node (0) (Tr.node (378024193548387096774193548)
    (Tr.node (-175070028011204481792717086) .nil .nil) (Tr.node (0) branch6278 .nil)) (Tr.node
    (0) (Tr.node (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5297 .nil)))
    (Tr.node (0) (Tr.node (368265993265993265993265994) (Tr.node (277777777777777777777777777)
    branch7877 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6675 .nil) (Tr.node (0) branch4710
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `124378109452736318407960199`. -/
def branch7879 : Tr ℤ :=
  (Tr.node (124378109452736318407960199) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `740110859158478206097253718`. -/
def branch7880 : Tr ℤ :=
  (Tr.node (740110859158478206097253718) (Tr.node (0) (Tr.node (-377263581488933601609657948)
    (Tr.node (-154320987654320987654320987) .nil .nil) (Tr.node (0) branch5265 .nil)) (Tr.node
    (0) (Tr.node (-332005312084993359893758300) branch6888 .nil) (Tr.node (0) branch5302 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (262605042016806722689075630) branch7879 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch6367 .nil) (Tr.node (0) branch4909 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7881 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713365243004418262150220915) (Tr.node (407608695652173913043478261)
    (Tr.node (205254515599343185550082101) .nil .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0)
    (Tr.node (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-419719169719169719169719171) (Tr.node (307125307125307125307125307) branch7473 .nil)
    (Tr.node (0) branch5493 .nil)) (Tr.node (0) (Tr.node (0) branch6482 .nil) (Tr.node (0)
    branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7882 : Tr ℤ :=
  (Tr.node (0) (Tr.node (477430555555555555555555556) (Tr.node (389408099688473520249221183) .nil
    (Tr.node (0) branch5908 .nil)) (Tr.node (0) (Tr.node (296208530805687203791469194) branch7274
    .nil) .nil)) (Tr.node (0) (Tr.node (385802469135802469135802470) (Tr.node
    (216637781629116117850953206) branch7178 .nil) (Tr.node (0) branch5883 .nil)) (Tr.node (0)
    (Tr.node (256147540983606557377049181) branch6888 .nil) (Tr.node (0) branch4713 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `952903091060985797827903092`. -/
def branch7883 : Tr ℤ :=
  (Tr.node (952903091060985797827903092) (Tr.node (686369509043927648578811370) (Tr.node
    (347222222222222222222222222) .nil (Tr.node (0) branch6094 .nil)) (Tr.node (0) (Tr.node
    (-354609929078014184397163120) branch7277 .nil) (Tr.node (0) branch4808 .nil))) (Tr.node (0)
    (Tr.node (-454309449636552440290758049) (Tr.node (-300120048019207683073229291) branch7679
    .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0) (Tr.node (324675324675324675324675324)
    branch6683 .nil) (Tr.node (0) branch4715 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7884 : Tr ℤ :=
  (Tr.node (0) (Tr.node (753586691086691086691086693) (Tr.node (0) (Tr.node
    (262054507337526205450733752) branch7277 .nil) .nil) (Tr.node (0) (Tr.node
    (267094017094017094017094017) branch6891 .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (409226190476190476190476192) (Tr.node (0) branch6476 .nil) (Tr.node (0) branch4959
    .nil)) (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4335
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7885 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3206262484399090913681182630) (Tr.node (0) (Tr.node
    (-813666109718741297688666111) branch7876 branch7667) (Tr.node (0) branch7878 branch7091))
    (Tr.node (0) (Tr.node (-795856279649604424957441650) branch7669 branch7671) (Tr.node (0)
    branch7673 branch7674))) (Tr.node (0) (Tr.node (-1126410814927547272137959710) (Tr.node
    (-1647456314397103870788081317) branch7880 branch7675) (Tr.node (0) branch7677 branch7881))
    (Tr.node (0) (Tr.node (-1153634008498442310244543104) branch7882 branch7276) (Tr.node (0)
    branch7883 branch7884))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-676937441643323996265172736`. -/
def branch7886 : Tr ℤ :=
  (Tr.node (-676937441643323996265172736) (Tr.node (-448467058056099151989562949) (Tr.node
    (304878048780487804878048780) (Tr.node (-244259892525647288715192965) .nil .nil) (Tr.node (0)
    branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch7477 .nil) (Tr.node (0) branch4584 .nil)))
    (Tr.node (0) (Tr.node (-351914414414414414414414415) (Tr.node (-279173646007816862088218872)
    .nil .nil) (Tr.node (0) branch5887 .nil)) (Tr.node (0) (Tr.node
    (-293197810789679437060203284) branch6894 .nil) (Tr.node (0) branch4914 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-132450331125827814569536423`. -/
def branch7887 : Tr ℤ :=
  (Tr.node (-132450331125827814569536423) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `875031001984126984126984129`. -/
def branch7888 : Tr ℤ :=
  (Tr.node (875031001984126984126984129) (Tr.node (477430555555555555555555556) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) .nil .nil) (Tr.node (0) branch6293 .nil)) (Tr.node
    (0) (Tr.node (319284802043422733077905491) branch5695 .nil) (Tr.node (0) branch5309 .nil)))
    (Tr.node (0) (Tr.node (443262411347517730496453901) (Tr.node (217013888888888888888888888)
    branch7887 .nil) (Tr.node (0) branch5889 .nil)) (Tr.node (0) (Tr.node
    (269396551724137931034482759) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `767930629041740152851263964`. -/
def branch7889 : Tr ℤ :=
  (Tr.node (767930629041740152851263964) (Tr.node (-491898148148148148148148149) (Tr.node
    (330105633802816901408450704) (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4955 .nil)) (Tr.node (0) (Tr.node (276854928017718715393133997) .nil .nil) (Tr.node (0)
    branch5312 .nil))) (Tr.node (0) (Tr.node (365497076023391812865497076) (Tr.node
    (-284252416145537237066515065) branch6859 .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0)
    (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7890 : Tr ℤ :=
  (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node (-336021505376344086021505376)
    (Tr.node (236742424242424242424242424) .nil .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0)
    (Tr.node (-329163923633969716919025674) branch6524 .nil) .nil)) (Tr.node (0) (Tr.node
    (364583333333333333333333334) (Tr.node (0) branch6504 .nil) (Tr.node (0) branch5896 .nil))
    (Tr.node (0) (Tr.node (0) branch6900 .nil) (Tr.node (0) branch4918 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-133014099494546421920723596`. -/
def branch7891 : Tr ℤ :=
  (Tr.node (-133014099494546421920723596) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-774092970521541950113378687`. -/
def branch7892 : Tr ℤ :=
  (Tr.node (-774092970521541950113378687) (Tr.node (-620039682539682539682539683) (Tr.node
    (-297619047619047619047619047) .nil (Tr.node (0) branch6298 .nil)) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) branch7283 .nil) (Tr.node (0) branch5316 .nil))) (Tr.node (0)
    (Tr.node (-424551188743328481319747696) (Tr.node (267094017094017094017094017) branch7891
    .nil) (Tr.node (0) branch5695 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    branch6693 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2110073995576457049621697968`. -/
def branch7893 : Tr ℤ :=
  (Tr.node (-2110073995576457049621697968) (Tr.node (-1578392825184941861833331494) (Tr.node (0)
    (Tr.node (1114349096119929453262786598) branch7886 branch7683) (Tr.node (0) branch7888
    branch7480)) (Tr.node (0) (Tr.node (0) branch7889 branch7686) (Tr.node (0) branch7688
    branch7689))) (Tr.node (0) (Tr.node (1800399236461847255315746283) (Tr.node
    (1240079365079365079365079366) branch7890 branch7104) (Tr.node (0) branch7892 branch7486))
    (Tr.node (0) (Tr.node (-826078670016045099322914116) branch7691 branch7692) (Tr.node (0)
    branch7693 branch7489))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `639329805996472663139329807`. -/
def branch7894 : Tr ℤ :=
  (Tr.node (639329805996472663139329807) (Tr.node (-536151960784313725490196078) (Tr.node
    (-369458128078817733990147783) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    branch7491 .nil) (Tr.node (0) branch5511 .nil))) (Tr.node (0) (Tr.node
    (365497076023391812865497076) (Tr.node (-217013888888888888888888888) branch7181 .nil)
    (Tr.node (0) branch5903 .nil)) (Tr.node (0) (Tr.node (0) branch6907 .nil) (Tr.node (0)
    branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `891739954239954239954239956`. -/
def branch7895 : Tr ℤ :=
  (Tr.node (891739954239954239954239956) (Tr.node (-522019741837509491268033410) (Tr.node
    (-394321766561514195583596215) (Tr.node (231481481481481481481481481) .nil .nil) (Tr.node (0)
    branch6307 .nil)) (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0) branch5322 .nil)))
    (Tr.node (0) (Tr.node (448994252873563218390804598) (Tr.node (254065040650406504065040650)
    .nil .nil) (Tr.node (0) branch5703 .nil)) (Tr.node (0) (Tr.node (292968750000000000000000000)
    branch6909 .nil) (Tr.node (0) branch4732 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-971395502645502645502645504`. -/
def branch7896 : Tr ℤ :=
  (Tr.node (-971395502645502645502645504) (Tr.node (-486553432413305024769992924) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) (Tr.node
    (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch7292 .nil) (Tr.node (0) branch5325
    .nil))) (Tr.node (0) (Tr.node (-401192113709307657038055938) (Tr.node (0) branch7122 .nil)
    (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (-302663438256658595641646489)
    branch6911 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7897 : Tr ℤ :=
  (Tr.node (0) (Tr.node (654186795491143317230273752) (Tr.node (-438596491228070175438596491)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) branch7112 .nil) (Tr.node (0)
    branch4560 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-231481481481481481481481481)
    branch7699 .nil) (Tr.node (0) branch5508 .nil)) (Tr.node (0) (Tr.node
    (-337533753375337533753375338) branch6703 .nil) (Tr.node (0) branch4524 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `98270440251572327044025157`. -/
def branch7898 : Tr ℤ :=
  (Tr.node (98270440251572327044025157) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-747268604411461554318697177`. -/
def branch7899 : Tr ℤ :=
  (Tr.node (-747268604411461554318697177) (Tr.node (520833333333333333333333334) (Tr.node
    (-375375375375375375375375375) (Tr.node (205761316872427983539094650) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7122 .nil) (Tr.node (0) branch5329
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) branch7898 .nil)
    (Tr.node (0) branch5910 .nil)) (Tr.node (0) (Tr.node (276141384388807069219440354) branch6914
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `123578843302026693030153237`. -/
def branch7900 : Tr ℤ :=
  (Tr.node (123578843302026693030153237) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7901 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) (Tr.node
    (-255232261357835630423685553) .nil .nil) (Tr.node (0) branch6312 .nil)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) branch7296 .nil) .nil)) (Tr.node (0) (Tr.node
    (405092592592592592592592593) (Tr.node (-182748538011695906432748538) branch7900 .nil)
    (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node (-314861460957178841309823678)
    branch6176 .nil) (Tr.node (0) branch4739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7902 : Tr ℤ :=
  (Tr.node (0) (Tr.node (474330357142857142857142859) (Tr.node (-464684014869888475836431227)
    (Tr.node (238549618320610687022900763) .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node (0)
    (Tr.node (0) branch7119 .nil) (Tr.node (0) branch4929 .nil))) (Tr.node (0) (Tr.node
    (566123188405797101449275362) (Tr.node (306372549019607843137254901) .nil .nil) (Tr.node (0)
    branch5518 .nil)) (Tr.node (0) (Tr.node (0) branch6502 .nil) (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-102880658436213991769547325`. -/
def branch7903 : Tr ℤ :=
  (Tr.node (-102880658436213991769547325) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-602217436388290659647443569`. -/
def branch7904 : Tr ℤ :=
  (Tr.node (-602217436388290659647443569) (Tr.node (0) (Tr.node (-387797311271975180972078594)
    (Tr.node (188253012048192771084337349) .nil .nil) (Tr.node (0) branch6314 .nil)) (Tr.node (0)
    (Tr.node (-338066260987153482082488167) branch7298 .nil) (Tr.node (0) branch4764 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-288184438040345821325648414) branch7903 .nil) .nil)
    (Tr.node (0) (Tr.node (-254065040650406504065040650) branch6916 .nil) (Tr.node (0) branch4741
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7905 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1155450331050459973768763254) (Tr.node
    (1068018353174603174603174606) branch7894 branch7697) (Tr.node (0) branch7895 branch7494))
    (Tr.node (0) (Tr.node (-869849213769358959921573355) branch7896 branch7897) (Tr.node (0)
    branch7701 branch7702))) (Tr.node (0) (Tr.node (2179618573628393972066245733) (Tr.node
    (1127778109294400021217063826) branch7899 branch7704) (Tr.node (0) branch7901 branch7902))
    (Tr.node (0) (Tr.node (1412646363646911892525927620) branch7904 branch7706) (Tr.node (0)
    branch7708 branch7501))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-130378096479791395045632333`. -/
def branch7906 : Tr ℤ :=
  (Tr.node (-130378096479791395045632333) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `823767006802721088435374151`. -/
def branch7907 : Tr ℤ :=
  (Tr.node (823767006802721088435374151) (Tr.node (-452005259697567389875082183) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node
    (0) branch6509 .nil)) (Tr.node (0) (Tr.node (-326583932070542129327237099) branch7503 .nil)
    (Tr.node (0) branch4914 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7906 .nil)
    (Tr.node (0) branch5325 .nil)) (Tr.node (0) (Tr.node (-294117647058823529411764706)
    branch6920 .nil) (Tr.node (0) branch4936 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-132590824714929726862901087`. -/
def branch7908 : Tr ℤ :=
  (Tr.node (-132590824714929726862901087) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-640862405568287921229097701`. -/
def branch7909 : Tr ℤ :=
  (Tr.node (-640862405568287921229097701) (Tr.node (-607638888888888888888888889) (Tr.node
    (372023809523809523809523810) (Tr.node (189393939393939393939393939) .nil .nil) (Tr.node (0)
    branch6319 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0)
    branch4749 .nil))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (-220458553791887125220458553) branch7908 .nil) (Tr.node (0) branch5713 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4746 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7910 : Tr ℤ :=
  (Tr.node (0) (Tr.node (687482595377332219437482596) (Tr.node (411184210526315789473684211)
    (Tr.node (-274876305662451896646509070) .nil .nil) (Tr.node (0) branch5921 .nil)) (Tr.node
    (0) (Tr.node (-262605042016806722689075630) branch7128 .nil) (Tr.node (0) branch4609 .nil)))
    (Tr.node (0) (Tr.node (491898148148148148148148149) (Tr.node (0) branch6504 .nil) (Tr.node
    (0) branch5532 .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) branch6514 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `114468864468864468864468864`. -/
def branch7911 : Tr ℤ :=
  (Tr.node (114468864468864468864468864) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `864408263305322128851540618`. -/
def branch7912 : Tr ℤ :=
  (Tr.node (864408263305322128851540618) (Tr.node (0) (Tr.node (310945273631840796019900497)
    (Tr.node (-161082474226804123711340206) .nil .nil) (Tr.node (0) branch6516 .nil)) (Tr.node
    (0) (Tr.node (305250305250305250305250305) .nil .nil) (Tr.node (0) branch5340 .nil)))
    (Tr.node (0) (Tr.node (-390450691655510932619366354) (Tr.node (-282326369282891022021456804)
    branch7911 .nil) .nil) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6925 .nil)
    (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `99840255591054313099041533`. -/
def branch7913 : Tr ℤ :=
  (Tr.node (99840255591054313099041533) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `922567377645502645502645505`. -/
def branch7914 : Tr ℤ :=
  (Tr.node (922567377645502645502645505) (Tr.node (-536690085870413739266198283) (Tr.node
    (-399361022364217252396166134) .nil (Tr.node (0) branch6325 .nil)) (Tr.node (0) (Tr.node
    (258264462809917355371900826) branch7309 .nil) .nil)) (Tr.node (0) (Tr.node
    (372023809523809523809523809) (Tr.node (-292911540714704159343878148) branch7913 .nil)
    (Tr.node (0) branch5719 .nil)) (Tr.node (0) (Tr.node (-313807531380753138075313808)
    branch6720 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-132030631106416688671771851`. -/
def branch7915 : Tr ℤ :=
  (Tr.node (-132030631106416688671771851) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7916 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (385802469135802469135802469)
    (Tr.node (-250626566416040100250626566) .nil .nil) (Tr.node (0) branch6327 .nil)) (Tr.node
    (0) (Tr.node (280583613916947250280583613) branch5930 .nil) .nil)) (Tr.node (0) (Tr.node
    (-407925407925407925407925409) (Tr.node (-201612903225806451612903225) branch7915 .nil) .nil)
    (Tr.node (0) (Tr.node (279017857142857142857142857) branch5921 .nil) (Tr.node (0) branch4942
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3884637800810320102764084683`. -/
def branch7917 : Tr ℤ :=
  (Tr.node (3884637800810320102764084683) (Tr.node (-1835563665088879618479751148) (Tr.node (0)
    (Tr.node (0) branch7907 branch7711) (Tr.node (0) branch7909 branch7505)) (Tr.node (0)
    (Tr.node (-956489208368907617027917783) branch7712 branch7714) (Tr.node (0) branch7716
    branch7910))) (Tr.node (0) (Tr.node (1879360588305164060385975607) (Tr.node
    (1259025022045855379188712526) branch7912 branch7131) (Tr.node (0) branch7914 branch7510))
    (Tr.node (0) (Tr.node (-962728791676160097212728794) branch7916 branch7512) (Tr.node (0)
    branch7721 branch7722))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `97962382445141065830721003`. -/
def branch7918 : Tr ℤ :=
  (Tr.node (97962382445141065830721003) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `799724651765468091998704245`. -/
def branch7919 : Tr ℤ :=
  (Tr.node (799724651765468091998704245) (Tr.node (-459251837007348029392117569) (Tr.node
    (355113636363636363636363636) (Tr.node (227479526842584167424931756) .nil .nil) (Tr.node (0)
    branch6524 .nil)) (Tr.node (0) (Tr.node (173611111111111111111111111) branch7516 .nil)
    (Tr.node (0) branch5344 .nil))) (Tr.node (0) (Tr.node (413359788359788359788359789) (Tr.node
    (-281056773468240584598088813) branch7918 .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0)
    (Tr.node (277777777777777777777777778) branch6932 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-131752305665349143610013175`. -/
def branch7920 : Tr ℤ :=
  (Tr.node (-131752305665349143610013175) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-686451515835402091326261945`. -/
def branch7921 : Tr ℤ :=
  (Tr.node (-686451515835402091326261945) (Tr.node (567574786324786324786324787) (Tr.node
    (360576923076923076923076923) .nil (Tr.node (0) branch6334 .nil)) (Tr.node (0) (Tr.node
    (306372549019607843137254901) branch7318 .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (250000000000000000000000000) branch7920 .nil) (Tr.node (0) branch5930
    .nil)) (Tr.node (0) (Tr.node (303398058252427184466019417) branch6936 .nil) (Tr.node (0)
    branch4949 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-131199160325373917606927315`. -/
def branch7922 : Tr ℤ :=
  (Tr.node (-131199160325373917606927315) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `910479323308270676691729324`. -/
def branch7923 : Tr ℤ :=
  (Tr.node (910479323308270676691729324) (Tr.node (536941580756013745704467355) (Tr.node (0)
    (Tr.node (226449275362318840579710144) .nil .nil) (Tr.node (0) branch6337 .nil)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) branch7523 .nil) (Tr.node (0) branch5351 .nil)))
    (Tr.node (0) (Tr.node (343946540880503144654088051) (Tr.node (0) branch7922 .nil) (Tr.node
    (0) branch5935 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466) .nil .nil) (Tr.node
    (0) branch4953 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7924 : Tr ℤ :=
  (Tr.node (0) (Tr.node (637755102040816326530612246) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) (Tr.node (0) branch6140 .nil)) (Tr.node (0)
    (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4955 .nil))) (Tr.node
    (0) (Tr.node (-418951858622790981109079830) (Tr.node (0) branch7525 .nil) (Tr.node (0)
    branch5546 .nil)) (Tr.node (0) (Tr.node (337837837837837837837837838) branch6533 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-90579710144927536231884057`. -/
def branch7925 : Tr ℤ :=
  (Tr.node (-90579710144927536231884057) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-614570614570614570614570616`. -/
def branch7926 : Tr ℤ :=
  (Tr.node (-614570614570614570614570616) (Tr.node (471536351165980795610425242) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch7323 .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288850375505488157134604274) branch7925 .nil) (Tr.node (0) branch5938
    .nil)) (Tr.node (0) (Tr.node (-307629204265791632485643970) branch6174 .nil) (Tr.node (0)
    branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7927 : Tr ℤ :=
  (Tr.node (0) (Tr.node (671709656084656084656084659) (Tr.node (459558823529411764705882353)
    (Tr.node (268528464017185821697099892) branch7903 .nil) (Tr.node (0) branch5940 .nil))
    (Tr.node (0) (Tr.node (0) branch6942 .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (305250305250305250305250305) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-365141187925998052580331061) branch4914 .nil) (Tr.node (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7928 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1703717256587585665337069710) (Tr.node (-977422882481845046197662309)
    (Tr.node (-806590752242926155969634234) branch7919 branch7725) (Tr.node (0) branch7518
    branch7520)) (Tr.node (0) (Tr.node (-1801782246546500932465844751) branch7921 branch7727)
    (Tr.node (0) branch7321 branch7728))) (Tr.node (0) (Tr.node (2045828164294173363335833084)
    (Tr.node (-999447271377095938499447276) branch7923 branch7731) (Tr.node (0) branch7732
    branch7924)) (Tr.node (0) (Tr.node (1641852223677881572618414726) branch7926 branch7325)
    (Tr.node (0) branch7734 branch7927))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-130310138128746416471201459`. -/
def branch7929 : Tr ℤ :=
  (Tr.node (-130310138128746416471201459) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `768362900715841892312480550`. -/
def branch7930 : Tr ℤ :=
  (Tr.node (768362900715841892312480550) (Tr.node (0) (Tr.node (339059674502712477396021700)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (271444082519001085776330076) branch7528 .nil) (Tr.node (0) branch5550 .nil))) (Tr.node (0)
    (Tr.node (347222222222222222222222223) (Tr.node (0) branch7929 .nil) .nil) (Tr.node (0)
    (Tr.node (-274122807017543859649122807) branch6945 .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-82671957671957671957671957`. -/
def branch7931 : Tr ℤ :=
  (Tr.node (-82671957671957671957671957) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `740740740740740740740740742`. -/
def branch7932 : Tr ℤ :=
  (Tr.node (740740740740740740740740742) (Tr.node (569661458333333333333333334) (Tr.node
    (-391849529780564263322884013) (Tr.node (237416904083570750237416904) .nil .nil) (Tr.node (0)
    branch6341 .nil)) (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7331 .nil)
    (Tr.node (0) branch5359 .nil))) (Tr.node (0) (Tr.node (445156695156695156695156695) (Tr.node
    (-289855072463768115942028985) branch7931 .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0)
    (Tr.node (0) branch6947 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `114889705882352941176470588`. -/
def branch7933 : Tr ℤ :=
  (Tr.node (114889705882352941176470588) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7934 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-480433263452131376659678547) (Tr.node (378787878787878787878787878)
    .nil (Tr.node (0) branch6343 .nil)) (Tr.node (0) (Tr.node (-333111259160559626915389740)
    branch5695 .nil) .nil)) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (213310580204778156996587030) branch7933 .nil) (Tr.node (0) branch4566 .nil)) (Tr.node (0)
    (Tr.node (284090909090909090909090909) branch6949 .nil) (Tr.node (0) branch4963 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7935 : Tr ℤ :=
  (Tr.node (0) (Tr.node (496031746031746031746031748) (Tr.node (-435540069686411149825783972)
    (Tr.node (-265251989389920424403183023) .nil .nil) (Tr.node (0) branch6151 .nil)) (Tr.node
    (0) (Tr.node (0) branch7147 .nil) (Tr.node (0) branch5162 .nil))) (Tr.node (0) (Tr.node
    (-465029761904761904761904762) (Tr.node (-306936771025168815224063842) .nil .nil) (Tr.node
    (0) branch5741 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6744 .nil)
    (Tr.node (0) branch4566 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7936 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-532581453634085213032581455) (Tr.node (0) (Tr.node
    (251004016064257028112449799) .nil .nil) (Tr.node (0) branch5946 .nil)) (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) (Tr.node (0) branch4966 .nil))) (Tr.node (0)
    (Tr.node (397858796296296296296296298) (Tr.node (-208333333333333333333333333) .nil .nil)
    (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil)
    (Tr.node (0) branch4568 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `811688311688311688311688312`. -/
def branch7937 : Tr ℤ :=
  (Tr.node (811688311688311688311688312) (Tr.node (526094276094276094276094276) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) .nil .nil) (Tr.node (0) branch6542 .nil)) (Tr.node
    (0) (Tr.node (0) branch7534 .nil) (Tr.node (0) branch5364 .nil))) (Tr.node (0) (Tr.node
    (416666666666666666666666667) (Tr.node (234741784037558685446009389) .nil .nil) (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (-297383029341792228390166534) branch6953 .nil)
    (Tr.node (0) branch4968 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1067157186948853615520282190`. -/
def branch7938 : Tr ℤ :=
  (Tr.node (-1067157186948853615520282190) (Tr.node (-534188034188034188034188035) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) branch7338 .nil) (Tr.node (0) branch4885 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-204248366013071895424836601) branch7077 .nil) (Tr.node
    (0) branch5746 .nil)) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil .nil)
    (Tr.node (0) branch4776 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-131960939561889680654526260`. -/
def branch7939 : Tr ℤ :=
  (Tr.node (-131960939561889680654526260) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-706542779713511420828494002`. -/
def branch7940 : Tr ℤ :=
  (Tr.node (-706542779713511420828494002) (Tr.node (574945887445887445887445888) (Tr.node
    (320512820512820512820512821) .nil (Tr.node (0) branch6049 .nil)) (Tr.node (0) (Tr.node
    (-336700336700336700336700336) .nil .nil) (Tr.node (0) branch5367 .nil))) (Tr.node (0)
    (Tr.node (-406787540678754067875406788) (Tr.node (0) branch7939 .nil) (Tr.node (0) branch5705
    .nil)) (Tr.node (0) (Tr.node (0) branch6957 .nil) (Tr.node (0) branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7941 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2326602565760131906284764722) (Tr.node (0) (Tr.node
    (1110166288737717309145880577) branch7930 branch7737) (Tr.node (0) branch7932 branch7532))
    (Tr.node (0) (Tr.node (1335804789752158173210804791) branch7934 branch7935) (Tr.node (0)
    branch7740 branch7936))) (Tr.node (0) (Tr.node (-1055203311492357954179807997) (Tr.node
    (1212952628968253968253968256) branch7937 branch7743) (Tr.node (0) branch7938 branch7537))
    (Tr.node (0) (Tr.node (0) branch7940 branch7745) (Tr.node (0) branch7746 branch7747))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `843858885017421602787456447`. -/
def branch7942 : Tr ℤ :=
  (Tr.node (843858885017421602787456447) (Tr.node (-434027777777777777777777779) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) .nil .nil) (Tr.node (0) branch6552 .nil)) (Tr.node
    (0) (Tr.node (-327868852459016393442622950) branch7542 .nil) (Tr.node (0) branch5370 .nil)))
    (Tr.node (0) (Tr.node (360082304526748971193415638) (Tr.node (210437710437710437710437710)
    branch7513 .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node
    (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-132802124833997343957503320`. -/
def branch7943 : Tr ℤ :=
  (Tr.node (-132802124833997343957503320) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7944 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (344669117647058823529411764) (Tr.node
    (-157828282828282828282828282) .nil .nil) (Tr.node (0) branch6352 .nil)) (Tr.node (0)
    (Tr.node (325520833333333333333333333) branch7345 .nil) (Tr.node (0) branch5372 .nil)))
    (Tr.node (0) (Tr.node (449640287769784172661870504) (Tr.node (-291205591147350029120559114)
    branch7943 .nil) .nil) (Tr.node (0) (Tr.node (-281531531531531531531531531) branch6962 .nil)
    (Tr.node (0) branch4782 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `98736176935229067930489731`. -/
def branch7945 : Tr ℤ :=
  (Tr.node (98736176935229067930489731) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7946 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-488628287135749822316986498) (Tr.node (365497076023391812865497076)
    (Tr.node (235849056603773584905660377) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) branch7347 .nil) (Tr.node (0) branch4724 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (264550264550264550264550264) branch7945 .nil) (Tr.node (0) branch5958
    .nil)) (Tr.node (0) (Tr.node (-303152789005658852061438965) branch6964 .nil) (Tr.node (0)
    branch4977 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `841187169312169312169312173`. -/
def branch7947 : Tr ℤ :=
  (Tr.node (841187169312169312169312173) (Tr.node (0) (Tr.node (334224598930481283422459893)
    (Tr.node (-202922077922077922077922077) .nil .nil) (Tr.node (0) branch6358 .nil)) (Tr.node
    (0) (Tr.node (0) branch6176 .nil) (Tr.node (0) branch5378 .nil))) (Tr.node (0) (Tr.node
    (-413359788359788359788359789) (Tr.node (277777777777777777777777777) .nil .nil) (Tr.node (0)
    branch5757 .nil)) (Tr.node (0) (Tr.node (-315391084945332211942809084) branch6759 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7948 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-465838509316770186335403726) (Tr.node
    (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (-379650721336370539104024297) branch7161 .nil) (Tr.node (0) branch4573 .nil)))
    (Tr.node (0) (Tr.node (-417425622343655130540376443) (Tr.node (-243664717348927875243664717)
    branch6962 .nil) .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch6560 .nil)
    (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-132240148108965882041787886`. -/
def branch7949 : Tr ℤ :=
  (Tr.node (-132240148108965882041787886) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `848514911014911014911014913`. -/
def branch7950 : Tr ℤ :=
  (Tr.node (848514911014911014911014913) (Tr.node (572344322344322344322344323) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-338524035206499661475964793) branch5760 .nil) (Tr.node (0) branch5380
    .nil))) (Tr.node (0) (Tr.node (378787878787878787878787879) (Tr.node (0) branch7949 .nil)
    (Tr.node (0) branch5964 .nil)) (Tr.node (0) (Tr.node (-307125307125307125307125307)
    branch6970 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `990532529884381736233588089`. -/
def branch7951 : Tr ℤ :=
  (Tr.node (990532529884381736233588089) (Tr.node (-685307017543859649122807018) (Tr.node
    (-416204217536071032186459489) (Tr.node (194704049844236760124610591) .nil .nil) (Tr.node (0)
    branch6170 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0) (Tr.node
    (-452196382428940568475452197) (Tr.node (289351851851851851851851851) branch7762 .nil)
    (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch6159 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7952 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-581554460864805692391899292) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) branch7283 .nil) (Tr.node (0) branch5967 .nil))
    (Tr.node (0) (Tr.node (339673913043478260869565217) branch5869 .nil) .nil)) (Tr.node (0)
    (Tr.node (-443262411347517730496453901) (Tr.node (-223214285714285714285714285) branch7551
    .nil) (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0)
    branch4593 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7953 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1876804719681412362729901204) (Tr.node (-2324604781979855842168169485)
    (Tr.node (-792802876136209469542802878) branch7942 branch7750) (Tr.node (0) branch7944
    branch7545)) (Tr.node (0) (Tr.node (0) branch7946 branch7752) (Tr.node (0) branch7754
    branch7755))) (Tr.node (0) (Tr.node (-1296577261918300710727698504) (Tr.node
    (1236336091454125509853064038) branch7756 branch7758) (Tr.node (0) branch7947 branch7948))
    (Tr.node (0) (Tr.node (-1012896297984017282262896302) branch7950 branch7761) (Tr.node (0)
    branch7951 branch7952))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `70382882882882882882882882`. -/
def branch7954 : Tr ℤ :=
  (Tr.node (70382882882882882882882882) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `816385582010582010582010584`. -/
def branch7955 : Tr ℤ :=
  (Tr.node (816385582010582010582010584) (Tr.node (-453795379537953795379537955) (Tr.node
    (347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) branch5903 .nil) (Tr.node (0) branch5572
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) branch7954 .nil)
    (Tr.node (0) branch5970 .nil)) (Tr.node (0) (Tr.node (245098039215686274509803922) branch6975
    .nil) (Tr.node (0) branch4987 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-132661183337755372777925179`. -/
def branch7956 : Tr ℤ :=
  (Tr.node (-132661183337755372777925179) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7957 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-519652305366591080876795164) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5741 .nil)) (Tr.node (0)
    (Tr.node (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (364583333333333333333333334) (Tr.node (-205592105263157894736842105) branch7956 .nil)
    (Tr.node (0) branch4796 .nil)) (Tr.node (0) (Tr.node (-310173697270471464019851117)
    branch6563 .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `120423892100192678227360308`. -/
def branch7958 : Tr ℤ :=
  (Tr.node (120423892100192678227360308) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-667471289591105259308024287`. -/
def branch7959 : Tr ℤ :=
  (Tr.node (-667471289591105259308024287) (Tr.node (0) (Tr.node (347222222222222222222222222)
    (Tr.node (-171703296703296703296703296) .nil .nil) (Tr.node (0) branch6364 .nil)) (Tr.node
    (0) (Tr.node (321750321750321750321750321) branch6504 .nil) .nil)) (Tr.node (0) (Tr.node
    (379774305555555555555555556) (Tr.node (237416904083570750237416904) branch7958 .nil) .nil)
    (Tr.node (0) (Tr.node (301932367149758454106280193) branch6978 .nil) (Tr.node (0) branch4675
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7960 : Tr ℤ :=
  (Tr.node (0) (Tr.node (496031746031746031746031748) (Tr.node (437062937062937062937062937)
    (Tr.node (-265816055289739500265816055) .nil .nil) (Tr.node (0) branch6178 .nil)) (Tr.node
    (0) (Tr.node (-289351851851851851851851851) branch7169 .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (-485302273987798114254021077) (Tr.node (0) branch7768 .nil) (Tr.node
    (0) branch5577 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4599 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7961 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737158289241622574955908291) (Tr.node (393081761006289308176100629)
    (Tr.node (-179597701149425287356321839) .nil .nil) (Tr.node (0) branch4878 .nil)) (Tr.node
    (0) (Tr.node (-383141762452107279693486590) .nil .nil) (Tr.node (0) branch4990 .nil)))
    (Tr.node (0) (Tr.node (402046783625730994152046785) (Tr.node (-320307495195387572069186418)
    branch6499 .nil) (Tr.node (0) branch5580 .nil)) (Tr.node (0) (Tr.node (0) branch6569 .nil)
    (Tr.node (0) branch4601 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `123456790123456790123456790`. -/
def branch7962 : Tr ℤ :=
  (Tr.node (123456790123456790123456790) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-937810019841269841269841271`. -/
def branch7963 : Tr ℤ :=
  (Tr.node (-937810019841269841269841271) (Tr.node (-468643490115882753919563737) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) (Tr.node
    (0) branch6369 .nil)) (Tr.node (0) (Tr.node (0) branch7558 .nil) (Tr.node (0) branch5338
    .nil))) (Tr.node (0) (Tr.node (-391498881431767337807606265) (Tr.node (0) branch7962 .nil)
    (Tr.node (0) branch5976 .nil)) (Tr.node (0) (Tr.node (260416666666666666666666667) branch6981
    .nil) (Tr.node (0) branch4992 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-801575561190945806330421717`. -/
def branch7964 : Tr ℤ :=
  (Tr.node (-801575561190945806330421717) (Tr.node (623532863849765258215962442) (Tr.node
    (-400213447171824973319103522) (Tr.node (191131498470948012232415902) .nil .nil) (Tr.node (0)
    branch6371 .nil)) (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil .nil) (Tr.node
    (0) branch4584 .nil))) (Tr.node (0) (Tr.node (-428291727851199216837983358) (Tr.node
    (256147540983606557377049180) branch6833 .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0)
    (Tr.node (0) branch6773 .nil) (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-596225223090894732685777464`. -/
def branch7965 : Tr ℤ :=
  (Tr.node (-596225223090894732685777464) (Tr.node (454695767195767195767195768) (Tr.node
    (357142857142857142857142857) (Tr.node (208855472013366750208855472) .nil .nil) (Tr.node (0)
    branch6373 .nil)) (Tr.node (0) (Tr.node (0) branch7359 .nil) (Tr.node (0) branch5389 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0)
    branch5979 .nil)) (Tr.node (0) (Tr.node (292968750000000000000000000) branch5891 .nil)
    (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7966 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-482625482625482625482625483) (Tr.node
    (256937307297019527235354573) branch6367 .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0)
    (Tr.node (290697674418604651162790697) branch6985 .nil) .nil)) (Tr.node (0) (Tr.node
    (508860153256704980842911878) (Tr.node (-323624595469255663430420711) branch7561 .nil)
    (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667)
    branch6573 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2513599735447913011916363739`. -/
def branch7967 : Tr ℤ :=
  (Tr.node (-2513599735447913011916363739) (Tr.node (0) (Tr.node (-1023533945165648512700853433)
    (Tr.node (-680506362324544142725960912) branch7955 branch7766) (Tr.node (0) branch7957
    branch7168)) (Tr.node (0) (Tr.node (1207277584744690007847902589) branch7959 branch7960)
    (Tr.node (0) branch7770 branch7961))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1328538359788359788359788362) branch7963 branch7773) (Tr.node (0) branch7964 branch7560))
    (Tr.node (0) (Tr.node (1463282223516141644796615561) branch7965 branch7775) (Tr.node (0)
    branch7777 branch7966))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-130718954248366013071895424`. -/
def branch7968 : Tr ℤ :=
  (Tr.node (-130718954248366013071895424) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `783208020050125313283208020`. -/
def branch7969 : Tr ℤ :=
  (Tr.node (783208020050125313283208020) (Tr.node (533383534136546184738955824) (Tr.node
    (-371655104063429137760158573) (Tr.node (-153186274509803921568627450) .nil .nil) (Tr.node
    (0) branch6576 .nil)) (Tr.node (0) (Tr.node (-328731097961867192636423405) .nil .nil)
    (Tr.node (0) branch5392 .nil))) (Tr.node (0) (Tr.node (-355113636363636363636363636) (Tr.node
    (-231481481481481481481481481) branch7968 .nil) (Tr.node (0) branch5983 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-765346157295309837682719041`. -/
def branch7970 : Tr ℤ :=
  (Tr.node (-765346157295309837682719041) (Tr.node (598659003831417624521072798) (Tr.node
    (-396825396825396825396825397) (Tr.node (244140625000000000000000000) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) branch7364 .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (0) branch6949 .nil) (Tr.node (0) branch5775 .nil)) (Tr.node (0)
    (Tr.node (0) branch5958 .nil) (Tr.node (0) branch4803 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `889314058956916099773242633`. -/
def branch7971 : Tr ℤ :=
  (Tr.node (889314058956916099773242633) (Tr.node (-492831541218637992831541219) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) .nil .nil) (Tr.node (0) branch5130 .nil)) (Tr.node
    (0) (Tr.node (310559006211180124223602484) branch6190 .nil) .nil)) (Tr.node (0) (Tr.node
    (368265993265993265993265994) (Tr.node (214776632302405498281786941) branch7768 .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481482) .nil .nil) (Tr.node (0) branch5000
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `98425196850393700787401574`. -/
def branch7972 : Tr ℤ :=
  (Tr.node (98425196850393700787401574) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-643738977072310405643738979`. -/
def branch7973 : Tr ℤ :=
  (Tr.node (-643738977072310405643738979) (Tr.node (0) (Tr.node (314070351758793969849246231)
    (Tr.node (239234449760765550239234449) .nil .nil) (Tr.node (0) branch6383 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5395 .nil))) (Tr.node
    (0) (Tr.node (423441734417344173441734417) (Tr.node (248015873015873015873015873) branch7972
    .nil) (Tr.node (0) branch5988 .nil)) (Tr.node (0) (Tr.node (274122807017543859649122807)
    branch6993 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7974 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-525210084033613445378151262) (Tr.node (-468164794007490636704119850)
    (Tr.node (264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch5436
    .nil) (Tr.node (0) branch5003 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-318674314850223072020395156) branch7571 .nil) (Tr.node (0) branch5598 .nil)) (Tr.node (0)
    (Tr.node (-354777672658467360454115421) branch6580 .nil) (Tr.node (0) branch4616 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-994819223985890652557319226`. -/
def branch7975 : Tr ℤ :=
  (Tr.node (-994819223985890652557319226) (Tr.node (-527033730158730158730158731) (Tr.node
    (365497076023391812865497076) .nil (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7372 .nil) (Tr.node (0) branch5399 .nil))) (Tr.node (0)
    (Tr.node (-413711583924349881796690308) (Tr.node (-289184499710815500289184499) branch6563
    .nil) (Tr.node (0) branch5990 .nil)) (Tr.node (0) (Tr.node (307881773399014778325123152)
    branch6995 .nil) (Tr.node (0) branch4810 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-130174433741213225722468107`. -/
def branch7976 : Tr ℤ :=
  (Tr.node (-130174433741213225722468107) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7977 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (360082304526748971193415638) (Tr.node
    (-173611111111111111111111111) branch7976 .nil) (Tr.node (0) branch4813 .nil)) (Tr.node (0)
    (Tr.node (270562770562770562770562770) branch6998 .nil) (Tr.node (0) branch4501 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (284090909090909090909090909) branch6476 .nil) .nil)
    (Tr.node (0) (Tr.node (365497076023391812865497076) branch6583 .nil) (Tr.node (0) branch4401
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7978 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3010034914392835711767293535) (Tr.node (-996059190610355728355390025)
    (Tr.node (0) branch7969 branch7780) (Tr.node (0) branch7970 branch7566)) (Tr.node (0)
    (Tr.node (1276582099978481557428925854) branch7971 branch7784) (Tr.node (0) branch7786
    branch7569))) (Tr.node (0) (Tr.node (2053829366889830888673209990) (Tr.node
    (-1020054431611675236200466804) branch7973 branch7788) (Tr.node (0) branch7790 branch7974))
    (Tr.node (0) (Tr.node (1536046951343003974582921956) branch7975 branch7574) (Tr.node (0)
    branch7792 branch7977))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2886248201872890300417730134`. -/
def branch7979 : Tr ℤ :=
  (Tr.node (2886248201872890300417730134) (Tr.node (-4790442796026326124732165908) (Tr.node
    (-3237731376812352700144486321) (Tr.node (4342597615299932737590043170) branch7805
    branch7816) (Tr.node (0) branch7828 branch7841)) (Tr.node (0) (Tr.node
    (-2948217075799024576869786250) branch7850 branch7861) (Tr.node (0) branch7874 branch7885)))
    (Tr.node (0) (Tr.node (-4361709489862413903454450171) (Tr.node
    (-3444889626946455193138937231) branch7893 branch7905) (Tr.node (0) branch7917 branch7928))
    (Tr.node (0) (Tr.node (0) branch7941 branch7953) (Tr.node (0) branch7967 branch7978))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `124131082423038728897715988`. -/
def branch7980 : Tr ℤ :=
  (Tr.node (124131082423038728897715988) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7981 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-450721153846153846153846154) (Tr.node
    (201938610662358642972536348) branch7980 .nil) (Tr.node (0) branch4895 .nil)) (Tr.node (0)
    (Tr.node (-372023809523809523809523809) branch6470 .nil) (Tr.node (0) branch5010 .nil)))
    (Tr.node (0) (Tr.node (-506365740740740740740740742) (Tr.node (272925764192139737991266375)
    branch7382 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6394 .nil) (Tr.node (0) branch4406
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7982 : Tr ℤ :=
  (Tr.node (0) (Tr.node (493421052631578947368421054) (Tr.node (395569620253164556962025317)
    (Tr.node (0) branch6512 .nil) .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424)
    branch6425 .nil) (Tr.node (0) branch5013 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch7581 .nil) (Tr.node (0) branch4560 .nil)) (Tr.node (0)
    (Tr.node (-334821428571428571428571429) branch6325 .nil) (Tr.node (0) branch4408 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7983 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (239463601532567049808429118) branch7018 .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0)
    (Tr.node (274926686217008797653958944) branch4878 .nil) .nil)) (Tr.node (0) (Tr.node
    (-421262254901960784313725491) (Tr.node (173611111111111111111111111) branch7385 .nil)
    (Tr.node (0) branch4703 .nil)) (Tr.node (0) (Tr.node (-355113636363636363636363636)
    branch6396 .nil) (Tr.node (0) branch4411 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7984 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-499295112781954887218045114) (Tr.node (400641025641025641025641026)
    (Tr.node (251509054325955734406438631) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (0) branch7008 .nil) (Tr.node (0) branch5018 .nil))) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0)
    branch5338 .nil)) (Tr.node (0) (Tr.node (-349813432835820895522388060) branch5856 .nil)
    (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `723576467624086671705719327`. -/
def branch7985 : Tr ℤ :=
  (Tr.node (723576467624086671705719327) (Tr.node (0) (Tr.node (-384221311475409836065573770)
    (Tr.node (-177556818181818181818181818) .nil .nil) (Tr.node (0) branch4528 .nil)) (Tr.node
    (0) (Tr.node (0) branch7196 .nil) (Tr.node (0) branch5216 .nil))) (Tr.node (0) (Tr.node
    (-405092592592592592592592593) (Tr.node (262054507337526205450733752) branch5501 .nil) .nil)
    (Tr.node (0) (Tr.node (304136253041362530413625304) branch6800 .nil) (Tr.node (0) branch4820
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `118708452041785375118708452`. -/
def branch7986 : Tr ℤ :=
  (Tr.node (118708452041785375118708452) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7987 : Tr ℤ :=
  (Tr.node (0) (Tr.node (760400313971742543171114602) (Tr.node (-372023809523809523809523809)
    (Tr.node (-172176308539944903581267217) branch7986 .nil) (Tr.node (0) branch5157 .nil))
    (Tr.node (0) (Tr.node (-289351851851851851851851852) .nil .nil) (Tr.node (0) branch4823
    .nil))) (Tr.node (0) (Tr.node (491352201257861635220125786) (Tr.node
    (308641975308641975308641975) branch6848 .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4417 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2060941497307103719305328251`. -/
def branch7988 : Tr ℤ :=
  (Tr.node (-2060941497307103719305328251) (Tr.node (0) (Tr.node (-933468673414556266848287225)
    (Tr.node (-1377865961199294532627865964) branch7796 branch7579) (Tr.node (0) branch7381
    branch7981)) (Tr.node (0) (Tr.node (-906672062099693678641047066) branch7798 branch7982)
    (Tr.node (0) branch7583 branch7983))) (Tr.node (0) (Tr.node (1679850455400573580273303973)
    (Tr.node (-921201814058956916099773245) branch7801 branch7584) (Tr.node (0) branch7803
    branch7984)) (Tr.node (0) (Tr.node (1244968921321260502547052261) branch7985 branch7585)
    (Tr.node (0) branch7587 branch7987))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-736229727398205659075224297`. -/
def branch7989 : Tr ℤ :=
  (Tr.node (-736229727398205659075224297) (Tr.node (602324263038548752834467121) (Tr.node
    (359195402298850574712643678) .nil (Tr.node (0) branch6213 .nil)) (Tr.node (0) (Tr.node
    (-341530054644808743169398907) branch7202 .nil) .nil)) (Tr.node (0) (Tr.node
    (385802469135802469135802470) (Tr.node (274725274725274725274725274) branch7253 .nil)
    (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node (217013888888888888888888888) branch6049
    .nil) (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7990 : Tr ℤ :=
  (Tr.node (0) (Tr.node (679347826086956521739130437) (Tr.node (416666666666666666666666667)
    (Tr.node (-173611111111111111111111111) branch7196 .nil) (Tr.node (0) branch6011 .nil))
    (Tr.node (0) (Tr.node (304136253041362530413625304) .nil .nil) (Tr.node (0) branch5029
    .nil))) (Tr.node (0) (Tr.node (441919191919191919191919192) (Tr.node
    (289351851851851851851851851) branch6547 .nil) (Tr.node (0) branch5417 .nil)) (Tr.node (0)
    (Tr.node (0) branch5157 .nil) (Tr.node (0) branch4423 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7991 : Tr ℤ :=
  (Tr.node (0) (Tr.node (608766233766233766233766236) (Tr.node (-473484848484848484848484849)
    (Tr.node (-275330396475770925110132158) branch5607 .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7014 .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-320512820512820512820512820) branch7395 .nil) (Tr.node (0) branch5420 .nil)) (Tr.node (0)
    (Tr.node (297619047619047619047619047) branch5682 .nil) (Tr.node (0) branch4425 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-624315818281335522714833060`. -/
def branch7992 : Tr ℤ :=
  (Tr.node (-624315818281335522714833060) (Tr.node (0) (Tr.node (-375000000000000000000000000)
    (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node
    (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch5223 .nil)))
    (Tr.node (0) (Tr.node (-392025089605734767025089606) (Tr.node (-204248366013071895424836601)
    branch7811 .nil) (Tr.node (0) branch5801 .nil)) (Tr.node (0) (Tr.node (0) branch6810 .nil)
    (Tr.node (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7993 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-636574074074074074074074074) (Tr.node (-372023809523809523809523809)
    (Tr.node (248015873015873015873015873) branch7561 .nil) (Tr.node (0) branch6014 .nil))
    (Tr.node (0) (Tr.node (-361271676300578034682080924) branch7016 .nil) .nil)) (Tr.node (0)
    (Tr.node (-473484848484848484848484849) (Tr.node (228519195612431444241316270) .nil .nil)
    (Tr.node (0) branch4968 .nil)) (Tr.node (0) (Tr.node (-248015873015873015873015873)
    branch6606 .nil) (Tr.node (0) branch4638 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868298708372237784002489889`. -/
def branch7994 : Tr ℤ :=
  (Tr.node (868298708372237784002489889) (Tr.node (0) (Tr.node (-400641025641025641025641026)
    (Tr.node (-255102040816326530612244897) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) branch7209 .nil) (Tr.node (0) branch5226 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-293427230046948356807511737) branch6593 .nil) (Tr.node (0) branch5221
    .nil)) (Tr.node (0) (Tr.node (-314597315436241610738255034) branch5265 .nil) (Tr.node (0)
    branch4640 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-128865979381443298969072164`. -/
def branch7995 : Tr ℤ :=
  (Tr.node (-128865979381443298969072164) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7996 : Tr ℤ :=
  (Tr.node (0) (Tr.node (698953823953823953823953825) (Tr.node (-347222222222222222222222222)
    (Tr.node (0) branch7995 .nil) (Tr.node (0) branch4715 .nil)) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) branch7018 .nil) (Tr.node (0) branch4829 .nil))) (Tr.node (0)
    (Tr.node (-415157004830917874396135267) (Tr.node (301932367149758454106280193) branch7398
    .nil) (Tr.node (0) branch5422 .nil)) (Tr.node (0) (Tr.node (352112676056338028169014084) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-127811860940695296523517382`. -/
def branch7997 : Tr ℤ :=
  (Tr.node (-127811860940695296523517382) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7998 : Tr ℤ :=
  (Tr.node (0) (Tr.node (683922558922558922558922560) (Tr.node (422297297297297297297297298)
    (Tr.node (-268240343347639484978540772) branch7997 .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) branch7021 .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (534188034188034188034188035) (Tr.node (258799171842650103519668737) branch7595
    .nil) (Tr.node (0) branch5425 .nil)) (Tr.node (0) (Tr.node (298566878980891719745222930)
    branch6407 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-720340219421101774042950518`. -/
def branch7999 : Tr ℤ :=
  (Tr.node (-720340219421101774042950518) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (-161498708010335917312661498) .nil .nil) (Tr.node (0) branch6222 .nil)) (Tr.node
    (0) (Tr.node (333333333333333333333333333) branch7212 .nil) (Tr.node (0) branch4528 .nil)))
    (Tr.node (0) (Tr.node (-411184210526315789473684211) (Tr.node (-299043062200956937799043062)
    branch6060 .nil) .nil) (Tr.node (0) (Tr.node (322997416020671834625322997) branch6610 .nil)
    (Tr.node (0) branch4644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8000 : Tr ℤ :=
  (Tr.node (0) (Tr.node (527033730158730158730158734) (Tr.node (-361689814814814814814814815)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5808 .nil)) (Tr.node (0)
    (Tr.node (0) branch6156 .nil) (Tr.node (0) branch4834 .nil))) (Tr.node (0) (Tr.node
    (-440705128205128205128205129) (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4878 .nil))
    (Tr.node (0) (Tr.node (-363372093023255813953488372) branch6410 .nil) (Tr.node (0) branch4429
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8001 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1587006741317208213860640454) (Tr.node (1586274595971365171405119477)
    (Tr.node (-772982804232804232804232807) branch7807 branch7012) (Tr.node (0) branch7989
    branch7394)) (Tr.node (0) (Tr.node (0) branch7809 branch7990) (Tr.node (0) branch7592
    branch7991))) (Tr.node (0) (Tr.node (-1494510542322326734733463133) (Tr.node (0) branch7992
    branch7993) (Tr.node (0) branch7994 branch7996)) (Tr.node (0) (Tr.node
    (1440251361930559925547394222) branch7815 branch7998) (Tr.node (0) branch7999 branch8000))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8002 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-593354430379746835443037976) (Tr.node (376506024096385542168674699)
    (Tr.node (0) branch6660 .nil) .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil
    .nil) (Tr.node (0) branch4705 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-313283208020050125313283208) branch7367 .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) branch6416 .nil) (Tr.node (0) branch4433 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `95347063310450038138825324`. -/
def branch8003 : Tr ℤ :=
  (Tr.node (95347063310450038138825324) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8004 : Tr ℤ :=
  (Tr.node (0) (Tr.node (644841269841269841269841271) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) branch8003 .nil) (Tr.node (0) branch6023 .nil)) (Tr.node (0)
    (Tr.node (336927223719676549865229110) branch6871 .nil) (Tr.node (0) branch5041 .nil)))
    (Tr.node (0) (Tr.node (450102880658436213991769548) (Tr.node (162760416666666666666666666)
    branch7602 .nil) (Tr.node (0) branch5624 .nil)) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8005 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (448564593301435406698564593) (Tr.node
    (205930807248764415156507413) branch7110 .nil) .nil) (Tr.node (0) (Tr.node
    (238549618320610687022900763) branch7026 .nil) (Tr.node (0) branch4840 .nil))) (Tr.node (0)
    (Tr.node (389739229024943310657596373) (Tr.node (308641975308641975308641975) branch5903
    .nil) .nil) (Tr.node (0) (Tr.node (356125356125356125356125356) branch6418 .nil) (Tr.node (0)
    branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `105485232067510548523206751`. -/
def branch8006 : Tr ℤ :=
  (Tr.node (105485232067510548523206751) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8007 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-629578754578754578754578756) (Tr.node (400641025641025641025641026)
    (Tr.node (252525252525252525252525252) branch8006 .nil) (Tr.node (0) branch6026 .nil))
    (Tr.node (0) (Tr.node (0) branch7029 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-434027777777777777777777778) (Tr.node (287356321839080459770114942) branch6788
    .nil) (Tr.node (0) branch4686 .nil)) (Tr.node (0) (Tr.node (316722972972972972972972973)
    branch6616 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8008 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-505952380952380952380952383) (Tr.node (461254612546125461254612546)
    (Tr.node (-272331154684095860566448801) .nil .nil) (Tr.node (0) branch6028 .nil)) (Tr.node
    (0) (Tr.node (-377643504531722054380664652) branch7032 .nil) (Tr.node (0) branch4844 .nil)))
    (Tr.node (0) (Tr.node (374455337690631808278867104) (Tr.node (0) branch7412 .nil) (Tr.node
    (0) branch5285 .nil)) (Tr.node (0) (Tr.node (-252016129032258064516129032) branch5839 .nil)
    (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `708368142578668894458368144`. -/
def branch8009 : Tr ℤ :=
  (Tr.node (708368142578668894458368144) (Tr.node (-498188405797101449275362321) (Tr.node
    (367647058823529411764705883) (Tr.node (231910946196660482374768089) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) branch7223 .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 .nil)) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch6824 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8010 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539684) (Tr.node (387396694214876033057851239)
    (Tr.node (0) branch4764 .nil) (Tr.node (0) branch6031 .nil)) (Tr.node (0) (Tr.node
    (-368731563421828908554572271) branch7034 .nil) (Tr.node (0) branch5045 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (283446712018140589569160997) branch6209 .nil) (Tr.node (0) branch5436
    .nil)) (Tr.node (0) (Tr.node (340599455040871934604904632) branch5880 .nil) (Tr.node (0)
    branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-129802699896157840083073727`. -/
def branch8011 : Tr ℤ :=
  (Tr.node (-129802699896157840083073727) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8012 : Tr ℤ :=
  (Tr.node (0) (Tr.node (725676072898295120517342741) (Tr.node (-373931623931623931623931625)
    (Tr.node (-277161862527716186252771618) branch8011 .nil) (Tr.node (0) branch5822 .nil))
    (Tr.node (0) (Tr.node (0) branch6827 .nil) (Tr.node (0) branch4848 .nil))) (Tr.node (0)
    (Tr.node (505952380952380952380952381) (Tr.node (268817204301075268817204301) .nil .nil)
    (Tr.node (0) branch5212 .nil)) (Tr.node (0) (Tr.node (340909090909090909090909091) branch6425
    .nil) (Tr.node (0) branch4445 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2524928069324407348483116682`. -/
def branch8013 : Tr ℤ :=
  (Tr.node (-2524928069324407348483116682) (Tr.node (2503078172097082994283093788) (Tr.node
    (1708139482188600279526519862) (Tr.node (1021825396825396825396825399) branch7818 branch7600)
    (Tr.node (0) branch7820 branch8002)) (Tr.node (0) (Tr.node (1168333146527119362433454120)
    branch7822 branch8004) (Tr.node (0) branch7408 branch8005))) (Tr.node (0) (Tr.node
    (1823148515365300211666602035) (Tr.node (1176196488696488696488696492) branch7826 branch8007)
    (Tr.node (0) branch7827 branch8008)) (Tr.node (0) (Tr.node (-950061307575157990670456045)
    branch8009 branch8010) (Tr.node (0) branch7608 branch8012))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8014 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-785383597883597883597883599) (Tr.node (416666666666666666666666667)
    (Tr.node (203252032520325203252032520) branch7578 .nil) (Tr.node (0) branch5020 .nil))
    (Tr.node (0) (Tr.node (-375375375375375375375375375) .nil .nil) (Tr.node (0) branch5050
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7419 .nil) (Tr.node (0) branch5441
    .nil)) (Tr.node (0) (Tr.node (0) branch6430 .nil) (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8015 : Tr ℤ :=
  (Tr.node (0) (Tr.node (637755102040816326530612245) (Tr.node (405844155844155844155844156)
    (Tr.node (0) branch6833 .nil) (Tr.node (0) branch6037 .nil)) (Tr.node (0) (Tr.node (0)
    branch7040 .nil) .nil)) (Tr.node (0) (Tr.node (523450586264656616415410385) (Tr.node
    (297619047619047619047619047) .nil .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node
    (281531531531531531531531532) branch6626 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8016 : Tr ℤ :=
  (Tr.node (0) (Tr.node (505952380952380952380952383) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) branch7581 .nil) (Tr.node (0) branch5037 .nil)) (Tr.node (0)
    (Tr.node (274122807017543859649122807) branch6325 .nil) (Tr.node (0) branch4856 .nil)))
    (Tr.node (0) (Tr.node (-430764411027568922305764411) (Tr.node (-224014336917562724014336917)
    branch7422 .nil) (Tr.node (0) branch4834 .nil)) (Tr.node (0) (Tr.node
    (-359195402298850574712643678) .nil .nil) (Tr.node (0) branch4450 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-909391534391534391534391536`. -/
def branch8017 : Tr ℤ :=
  (Tr.node (-909391534391534391534391536) (Tr.node (-473484848484848484848484849) (Tr.node
    (343406593406593406593406593) (Tr.node (216262975778546712802768166) .nil .nil) (Tr.node (0)
    branch6240 .nil)) (Tr.node (0) (Tr.node (0) branch7424 .nil) (Tr.node (0) branch5066 .nil)))
    (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node (-283446712018140589569160997)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-299520766773162939297124601) branch6838 .nil)
    (Tr.node (0) branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-126903553299492385786802030`. -/
def branch8018 : Tr ℤ :=
  (Tr.node (-126903553299492385786802030) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8019 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (359195402298850574712643678) (Tr.node
    (-182215743440233236151603498) branch8018 .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) branch7044 .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0)
    (Tr.node (-476579520697167755991285404) (Tr.node (-305623471882640586797066014) branch5880
    .nil) .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch6629 .nil) (Tr.node
    (0) branch4452 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8020 : Tr ℤ :=
  (Tr.node (0) (Tr.node (597075249853027630805408585) (Tr.node (-466417910447761194029850747)
    (Tr.node (-210437710437710437710437710) branch6383 .nil) (Tr.node (0) branch6040 .nil))
    (Tr.node (0) (Tr.node (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859
    .nil))) (Tr.node (0) (Tr.node (-492680180180180180180180181) (Tr.node
    (277777777777777777777777777) branch7426 .nil) (Tr.node (0) branch5278 .nil)) (Tr.node (0)
    (Tr.node (326655052264808362369337979) branch6046 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-79821200510855683269476372`. -/
def branch8021 : Tr ℤ :=
  (Tr.node (-79821200510855683269476372) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8022 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-578703703703703703703703705) (Tr.node (448028673835125448028673835)
    (Tr.node (-268817204301075268817204301) branch8021 .nil) (Tr.node (0) branch5532 .nil))
    (Tr.node (0) (Tr.node (0) branch7047 .nil) .nil)) (Tr.node (0) (Tr.node
    (470430107526881720430107528) (Tr.node (233644859813084112149532710) branch7204 .nil)
    (Tr.node (0) branch5447 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947369) branch6300
    .nil) (Tr.node (0) branch4456 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8023 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795361247947454844006568146) (Tr.node (-377806563039723661485319517)
    (Tr.node (0) branch7839 .nil) (Tr.node (0) branch5832 .nil)) (Tr.node (0) (Tr.node
    (274122807017543859649122807) branch6843 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-444121447028423772609819122) (Tr.node (-324675324675324675324675324) .nil .nil)
    (Tr.node (0) branch5449 .nil)) (Tr.node (0) (Tr.node (-301932367149758454106280193)
    branch6438 .nil) (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8024 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2554821867249917021125062918) (Tr.node (-958626288587963410693861113)
    (Tr.node (-1432550016534391534391534395) branch7829 branch7037) (Tr.node (0) branch7831
    branch8014)) (Tr.node (0) (Tr.node (-776907320610328129125121609) branch7833 branch8015)
    (Tr.node (0) branch7614 branch8016))) (Tr.node (0) (Tr.node (-1174317663549754589339636719)
    (Tr.node (-989452798663324979114452800) branch8017 branch8019) (Tr.node (0) branch7835
    branch8020)) (Tr.node (0) (Tr.node (0) branch7837 branch8022) (Tr.node (0) branch7838
    branch8023))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-127097102186070157600406710`. -/
def branch8025 : Tr ℤ :=
  (Tr.node (-127097102186070157600406710) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8026 : Tr ℤ :=
  (Tr.node (0) (Tr.node (667735042735042735042735043) (Tr.node (-435034802784222737819025522)
    (Tr.node (0) branch8025 .nil) .nil) (Tr.node (0) (Tr.node (350140056022408963585434173)
    branch7053 .nil) (Tr.node (0) branch4977 .nil))) (Tr.node (0) (Tr.node
    (419061302681992337164750958) (Tr.node (-306748466257668711656441717) branch6900 .nil)
    (Tr.node (0) branch5646 .nil)) (Tr.node (0) (Tr.node (-277777777777777777777777777)
    branch6273 .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8027 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-530719280719280719280719283) (Tr.node (-347222222222222222222222222)
    (Tr.node (-274423710208562019758507135) branch6367 .nil) (Tr.node (0) branch5839 .nil))
    (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (306372549019607843137254901) .nil .nil) (Tr.node (0) branch5454 .nil))
    (Tr.node (0) (Tr.node (0) branch6445 .nil) (Tr.node (0) branch4467 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `94912680334092634776006074`. -/
def branch8028 : Tr ℤ :=
  (Tr.node (94912680334092634776006074) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8029 : Tr ℤ :=
  (Tr.node (0) (Tr.node (578703703703703703703703705) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) branch8028 .nil) (Tr.node (0) branch6053 .nil)) (Tr.node (0)
    (Tr.node (314070351758793969849246231) .nil .nil) (Tr.node (0) branch5063 .nil))) (Tr.node
    (0) (Tr.node (426413255360623781676413256) (Tr.node (227686703096539162112932604) branch5880
    .nil) (Tr.node (0) branch4510 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687831)
    .nil .nil) (Tr.node (0) branch4675 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `121951219512195121951219512`. -/
def branch8030 : Tr ℤ :=
  (Tr.node (121951219512195121951219512) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8031 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-460687960687960687960687961) (Tr.node (0) branch8030 .nil)
    (Tr.node (0) branch5640 .nil)) (Tr.node (0) (Tr.node (344352617079889807162534435) branch7058
    .nil) (Tr.node (0) branch4573 .nil))) (Tr.node (0) (Tr.node (465029761904761904761904763)
    (Tr.node (-316055625790139064475347661) branch7228 .nil) .nil) (Tr.node (0) (Tr.node
    (-325520833333333333333333333) branch5813 .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `811622958362088796871405570`. -/
def branch8032 : Tr ℤ :=
  (Tr.node (811622958362088796871405570) (Tr.node (454695767195767195767195768) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch6256 .nil)) (Tr.node (0) (Tr.node (-336473755047106325706594885) branch5695 .nil)
    (Tr.node (0) branch5265 .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) (Tr.node
    (0) branch6817 .nil) (Tr.node (0) branch5844 .nil)) (Tr.node (0) (Tr.node
    (-304878048780487804878048780) branch6470 .nil) (Tr.node (0) branch4874 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8033 : Tr ℤ :=
  (Tr.node (0) (Tr.node (520833333333333333333333334) (Tr.node (416666666666666666666666667)
    (Tr.node (-267379679144385026737967914) branch7298 .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) (Tr.node (0) branch5066 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (270562770562770562770562770) branch7635 .nil) .nil) (Tr.node (0)
    (Tr.node (-340290381125226860254083485) branch6450 .nil) (Tr.node (0) branch4471 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-84918478260869565217391304`. -/
def branch8034 : Tr ℤ :=
  (Tr.node (-84918478260869565217391304) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8035 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (399106002554278416347381865) (Tr.node
    (263713080168776371308016877) branch8034 .nil) (Tr.node (0) branch5847 .nil)) (Tr.node (0)
    (Tr.node (267857142857142857142857143) branch5464 .nil) .nil)) (Tr.node (0) (Tr.node
    (-435678073510773130544993663) (Tr.node (241779497098646034816247582) branch5120 .nil)
    (Tr.node (0) branch5458 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4474 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8036 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1582359169602152533865117033) (Tr.node (1519627870598543247908596769)
    (Tr.node (-653502141597379692617787859) branch7842 branch7626) (Tr.node (0) branch7844
    branch7433)) (Tr.node (0) (Tr.node (1352484219808781212289984223) branch7845 branch8026)
    (Tr.node (0) branch7630 branch8027))) (Tr.node (0) (Tr.node (1777990756258740022704012378)
    (Tr.node (1224997318747318747318747322) branch7848 branch8029) (Tr.node (0) branch7436
    branch8031)) (Tr.node (0) (Tr.node (1385089044422926001873370299) branch8032 branch8033)
    (Tr.node (0) branch7638 branch8035))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8037 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-604838709677419354838709679) (Tr.node (434027777777777777777777778)
    (Tr.node (-270855904658721560130010834) branch6547 .nil) (Tr.node (0) branch6060 .nil))
    (Tr.node (0) (Tr.node (-244140625000000000000000000) branch7063 .nil) (Tr.node (0) branch4528
    .nil))) (Tr.node (0) (Tr.node (-496031746031746031746031746) .nil (Tr.node (0) branch5461
    .nil)) (Tr.node (0) (Tr.node (289351851851851851851851852) branch5265 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `95492742551566080977845683`. -/
def branch8038 : Tr ℤ :=
  (Tr.node (95492742551566080977845683) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8039 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-548245614035087719298245615) (Tr.node (438596491228070175438596491)
    (Tr.node (221631205673758865248226950) branch8038 .nil) (Tr.node (0) branch6063 .nil))
    (Tr.node (0) (Tr.node (-366032210834553440702781844) branch7065 .nil) .nil)) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (-217013888888888888888888888) branch5880
    .nil) (Tr.node (0) branch4651 .nil)) (Tr.node (0) (Tr.node (294811320754716981132075471)
    branch6650 .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-129466597617814603832211289`. -/
def branch8040 : Tr ℤ :=
  (Tr.node (-129466597617814603832211289) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8041 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-789734753550543024227234754) (Tr.node (-369198312236286919831223629)
    (Tr.node (0) branch8040 .nil) .nil) (Tr.node (0) (Tr.node (271739130434782608695652174)
    branch6470 .nil) (Tr.node (0) branch4882 .nil))) (Tr.node (0) (Tr.node
    (389739229024943310657596373) (Tr.node (-231481481481481481481481481) branch7444 .nil)
    (Tr.node (0) branch5464 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687830)
    branch5157 .nil) (Tr.node (0) branch4480 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-126839167935058346017250126`. -/
def branch8042 : Tr ℤ :=
  (Tr.node (-126839167935058346017250126) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8043 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539683) (Tr.node (411184210526315789473684211)
    (Tr.node (230627306273062730627306273) branch8042 .nil) (Tr.node (0) branch6065 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch5076 .nil))) (Tr.node (0) (Tr.node
    (508130081300813008130081300) .nil (Tr.node (0) branch5663 .nil)) (Tr.node (0) (Tr.node
    (-333037300177619893428063943) branch5422 .nil) (Tr.node (0) branch4482 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8044 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-516277939747327502429543248) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) branch7586 .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (-289351851851851851851851851) branch6049 .nil) (Tr.node (0) branch4885 .nil)))
    (Tr.node (0) (Tr.node (461497890295358649789029536) (Tr.node (238095238095238095238095238)
    branch7448 .nil) (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node
    (322164948453608247422680413) .nil .nil) (Tr.node (0) branch4485 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111806797853309481216457960`. -/
def branch8045 : Tr ℤ :=
  (Tr.node (111806797853309481216457960) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8046 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-732421875000000000000000001) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) branch8045 .nil) (Tr.node (0) branch4796 .nil)) (Tr.node (0)
    (Tr.node (-370370370370370370370370370) .nil .nil) (Tr.node (0) branch4817 .nil))) (Tr.node
    (0) (Tr.node (-501145475372279495990836198) (Tr.node (0) branch7651 .nil) (Tr.node (0)
    branch5469 .nil)) (Tr.node (0) (Tr.node (0) branch6461 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1036155202821869488536155207`. -/
def branch8047 : Tr ℤ :=
  (Tr.node (1036155202821869488536155207) (Tr.node (545634920634920634920634922) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch6070 .nil)) (Tr.node (0) (Tr.node (322997416020671834625322997) branch5869 .nil) .nil))
    (Tr.node (0) (Tr.node (-451496388028895768833849330) (Tr.node (0) branch7653 .nil) (Tr.node
    (0) branch5667 .nil)) (Tr.node (0) (Tr.node (269396551724137931034482759) branch6656 .nil)
    (Tr.node (0) branch4691 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8048 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-658851326790258087968011633) (Tr.node (-289351851851851851851851853)
    (Tr.node (231481481481481481481481481) branch7859 .nil) .nil) (Tr.node (0) (Tr.node
    (291375291375291375291375291) branch5449 .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-324254215304798962386511024) branch7451 .nil) (Tr.node (0) branch5471
    .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch5930 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8049 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1568148076659560821871103813) (Tr.node (-923121611232853654742236628)
    (Tr.node (1078180114638447971781305118) branch7851 branch7643) (Tr.node (0) branch7852
    branch8037)) (Tr.node (0) (Tr.node (0) branch7443 branch8039) (Tr.node (0) branch7645
    branch8041))) (Tr.node (0) (Tr.node (0) (Tr.node (1192847570314675577833472573) branch7854
    branch8043) (Tr.node (0) branch7855 branch8044)) (Tr.node (0) (Tr.node
    (-998426350869959892516283497) branch7858 branch8046) (Tr.node (0) branch8047 branch8048))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8050 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737847222222222222222222222) (Tr.node (418526785714285714285714286)
    (Tr.node (0) branch7345 .nil) (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node (0)
    branch7075 .nil) (Tr.node (0) branch5081 .nil))) (Tr.node (0) (Tr.node
    (476579520697167755991285404) (Tr.node (-313676286072772898368883312) branch7455 .nil)
    (Tr.node (0) branch5477 .nil)) (Tr.node (0) (Tr.node (-300480769230769230769230769)
    branch5449 .nil) (Tr.node (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8051 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-541907514450867052023121389) (Tr.node (0) (Tr.node
    (257201646090534979423868312) branch6524 .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0)
    (Tr.node (-248015873015873015873015873) branch7077 .nil) (Tr.node (0) branch5084 .nil)))
    (Tr.node (0) (Tr.node (518242122719734660033167496) (Tr.node (-307503075030750307503075030)
    branch7426 .nil) (Tr.node (0) branch5479 .nil)) (Tr.node (0) (Tr.node
    (315656565656565656565656565) branch6663 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8052 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-538247213779128672745694025) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5865 .nil)) (Tr.node (0) (Tr.node
    (250668449197860962566844920) branch7079 .nil) (Tr.node (0) branch4895 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (0) branch7458 .nil) (Tr.node (0) branch5482 .nil)) (Tr.node (0)
    (Tr.node (-357142857142857142857142857) branch6470 .nil) (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8053 : Tr ℤ :=
  (Tr.node (0) (Tr.node (731749311294765840220385675) (Tr.node (-429061784897025171624713959)
    (Tr.node (144675925925925925925925925) branch7776 .nil) (Tr.node (0) branch6079 .nil))
    (Tr.node (0) (Tr.node (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4730
    .nil))) (Tr.node (0) (Tr.node (-446428571428571428571428572) (Tr.node (0) branch6932 .nil)
    (Tr.node (0) branch5672 .nil)) (Tr.node (0) (Tr.node (0) branch5436 .nil) (Tr.node (0)
    branch4701 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `891116680590364800891116682`. -/
def branch8054 : Tr ℤ :=
  (Tr.node (891116680590364800891116682) (Tr.node (502558479532163742690058480) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) (Tr.node (0) branch6273 .nil)) (Tr.node
    (0) (Tr.node (318877551020408163265306122) branch6547 .nil) (Tr.node (0) branch4686 .nil)))
    (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node (0) branch7869 .nil) (Tr.node
    (0) branch5275 .nil)) (Tr.node (0) (Tr.node (-244140625000000000000000000) branch6668 .nil)
    (Tr.node (0) branch4703 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `112612612612612612612612612`. -/
def branch8055 : Tr ℤ :=
  (Tr.node (112612612612612612612612612) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8056 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-688932980599647266313932982) (Tr.node (-462962962962962962962962963)
    (Tr.node (257731958762886597938144329) branch8055 .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch6425 .nil) (Tr.node (0) branch4897 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (263713080168776371308016877) branch7462 .nil) .nil) (Tr.node (0)
    (Tr.node (-351782363977485928705440900) branch6174 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `95785440613026819923371647`. -/
def branch8057 : Tr ℤ :=
  (Tr.node (95785440613026819923371647) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8058 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-568181818181818181818181820) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) branch8057 .nil) (Tr.node (0) branch6083 .nil)) (Tr.node (0)
    (Tr.node (-369276218611521418020679468) branch7085 .nil) (Tr.node (0) branch5089 .nil)))
    (Tr.node (0) (Tr.node (-497724687144482366325369739) (Tr.node (-219298245614035087719298245)
    branch6470 .nil) (Tr.node (0) branch4891 .nil)) (Tr.node (0) (Tr.node
    (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4495 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8059 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (400641025641025641025641026) (Tr.node
    (207986688851913477537437603) branch7872 .nil) (Tr.node (0) branch5872 .nil)) (Tr.node (0)
    (Tr.node (-290697674418604651162790697) .nil .nil) (Tr.node (0) branch4900 .nil))) (Tr.node
    (0) (Tr.node (486111111111111111111111112) (Tr.node (295508274231678486997635933) branch7466
    .nil) .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) branch6473 .nil) (Tr.node
    (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2653697807583094466068221125`. -/
def branch8060 : Tr ℤ :=
  (Tr.node (-2653697807583094466068221125) (Tr.node (2415784430061016396812987548) (Tr.node
    (1643906613115044931461367876) (Tr.node (0) branch7862 branch7658) (Tr.node (0) branch7863
    branch8050)) (Tr.node (0) (Tr.node (-840854239977046994590854244) branch7865 branch8051)
    (Tr.node (0) branch7262 branch8052))) (Tr.node (0) (Tr.node (-1537734368133346485298471528)
    (Tr.node (-849214230544915748490723669) branch7868 branch8053) (Tr.node (0) branch8054
    branch8056)) (Tr.node (0) (Tr.node (0) branch7871 branch8058) (Tr.node (0) branch7267
    branch8059))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `96376252891287586738627602`. -/
def branch8061 : Tr ℤ :=
  (Tr.node (96376252891287586738627602) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8062 : Tr ℤ :=
  (Tr.node (0) (Tr.node (558035714285714285714285716) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) branch8061 .nil) (Tr.node (0) branch6070 .nil))
    (Tr.node (0) (Tr.node (-375939849624060150375939849) branch6779 .nil) .nil)) (Tr.node (0)
    (Tr.node (-407769869513641755634638199) (Tr.node (-205592105263157894736842105) .nil .nil)
    (Tr.node (0) branch5223 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947369) branch6478
    .nil) (Tr.node (0) branch4501 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8063 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-441176470588235294117647059) (Tr.node
    (200000000000000000000000000) branch6176 .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0)
    (Tr.node (320512820512820512820512820) branch7092 .nil) (Tr.node (0) branch4942 .nil)))
    (Tr.node (0) (Tr.node (-491021324354657687991021325) (Tr.node (257201646090534979423868312)
    branch7670 .nil) .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch5768 .nil)
    (Tr.node (0) branch4503 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `107944732297063903281519861`. -/
def branch8064 : Tr ℤ :=
  (Tr.node (107944732297063903281519861) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8065 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553962460896767466110531804) (Tr.node (-371077184054283290924512298)
    (Tr.node (-217013888888888888888888888) branch8064 .nil) (Tr.node (0) branch5880 .nil))
    (Tr.node (0) (Tr.node (-239463601532567049808429118) branch6885 .nil) (Tr.node (0) branch4907
    .nil))) (Tr.node (0) (Tr.node (500235404896421845574387948) (Tr.node
    (297619047619047619047619047) .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-359884836852207293666026872) branch5682 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8066 : Tr ℤ :=
  (Tr.node (0) (Tr.node (612745098039215686274509805) (Tr.node (432525951557093425605536332)
    (Tr.node (-264550264550264550264550264) .nil .nil) (Tr.node (0) branch6090 .nil)) (Tr.node
    (0) (Tr.node (-277777777777777777777777777) branch5436 .nil) (Tr.node (0) branch5098 .nil)))
    (Tr.node (0) (Tr.node (450102880658436213991769548) (Tr.node (0) branch7568 .nil) (Tr.node
    (0) branch5682 .nil)) (Tr.node (0) (Tr.node (-334224598930481283422459893) branch6679 .nil)
    (Tr.node (0) branch4505 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8067 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713365243004418262150220915) (Tr.node (407608695652173913043478261)
    (Tr.node (205254515599343185550082101) branch7341 .nil) (Tr.node (0) branch5640 .nil))
    (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-419719169719169719169719171) (Tr.node (307125307125307125307125307) branch7473 .nil)
    (Tr.node (0) branch5493 .nil)) (Tr.node (0) (Tr.node (0) branch6482 .nil) (Tr.node (0)
    branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8068 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-582298136645962732919254660) (Tr.node (-449640287769784172661870504)
    (Tr.node (224014336917562724014336917) branch6233 .nil) (Tr.node (0) branch6046 .nil))
    (Tr.node (0) (Tr.node (0) branch7097 .nil) (Tr.node (0) branch5102 .nil))) (Tr.node (0)
    (Tr.node (434027777777777777777777777) (Tr.node (-312109862671660424469413233) .nil .nil)
    (Tr.node (0) branch5278 .nil)) (Tr.node (0) (Tr.node (-344036697247706422018348624) .nil
    .nil) (Tr.node (0) branch4510 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8069 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3195928489690096204686473635) (Tr.node (0) (Tr.node
    (-813666109718741297688666111) branch7876 branch7667) (Tr.node (0) branch7878 branch8062))
    (Tr.node (0) (Tr.node (-795856279649604424957441650) branch7669 branch8063) (Tr.node (0)
    branch7673 branch8065))) (Tr.node (0) (Tr.node (-1228534997934083219850378010) (Tr.node
    (-1647456314397103870788081317) branch7880 branch8066) (Tr.node (0) branch7677 branch8067))
    (Tr.node (0) (Tr.node (-1027371382235816047618280478) branch7882 branch8068) (Tr.node (0)
    branch7883 branch7884))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8070 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (411184210526315789473684211) (Tr.node
    (-269541778975741239892183288) branch7581 .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) branch7100 .nil) (Tr.node (0) branch5108 .nil)))
    (Tr.node (0) (Tr.node (542534722222222222222222222) (Tr.node (297619047619047619047619047)
    branch7110 .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node
    (330687830687830687830687831) branch6489 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-91642228739002932551319648`. -/
def branch8071 : Tr ℤ :=
  (Tr.node (-91642228739002932551319648) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8072 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-534188034188034188034188034) (Tr.node (0) (Tr.node (0) branch8071 .nil)
    (Tr.node (0) branch6101 .nil)) (Tr.node (0) (Tr.node (-363636363636363636363636363) .nil
    .nil) .nil)) (Tr.node (0) (Tr.node (-480505216913783635365183966) (Tr.node
    (229779411764705882352941176) branch7685 .nil) (Tr.node (0) branch5691 .nil)) (Tr.node (0)
    (Tr.node (-335120643431635388739946380) branch4905 .nil) (Tr.node (0) branch4514 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-129165590286747610436579695`. -/
def branch8073 : Tr ℤ :=
  (Tr.node (-129165590286747610436579695) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8074 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720796130952380952380952383) (Tr.node (-469336670838548185231539424)
    (Tr.node (0) branch8073 .nil) (Tr.node (0) branch5894 .nil)) (Tr.node (0) (Tr.node
    (-286041189931350114416475972) branch5493 .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0)
    (Tr.node (-488281250000000000000000000) (Tr.node (295159386068476977567886658) branch7482
    .nil) (Tr.node (0) branch5501 .nil)) (Tr.node (0) (Tr.node (-328947368421052631578947368)
    branch6491 .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8075 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) branch5891 .nil)
    .nil) (Tr.node (0) (Tr.node (328947368421052631578947368) branch6312 .nil) (Tr.node (0)
    branch5114 .nil))) (Tr.node (0) (Tr.node (-409958258795468097793679190) (Tr.node
    (-196540880503144654088050314) branch7485 .nil) (Tr.node (0) branch4929 .nil)) (Tr.node (0)
    (Tr.node (-350140056022408963585434174) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `759755291005291005291005293`. -/
def branch8076 : Tr ℤ :=
  (Tr.node (759755291005291005291005293) (Tr.node (0) (Tr.node (-384615384615384615384615384)
    (Tr.node (218531468531468531468531468) .nil .nil) (Tr.node (0) branch6300 .nil)) (Tr.node (0)
    (Tr.node (252016129032258064516129032) branch7285 .nil) (Tr.node (0) branch5318 .nil)))
    (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node (-220458553791887125220458553)
    .nil .nil) (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (289351851851851851851851852)
    branch6174 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `120250120250120250120250120`. -/
def branch8077 : Tr ℤ :=
  (Tr.node (120250120250120250120250120) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8078 : Tr ℤ :=
  (Tr.node (0) (Tr.node (697544642857142857142857144) (Tr.node (-442739079102715466351829988)
    (Tr.node (-189393939393939393939393939) branch8077 .nil) (Tr.node (0) branch5856 .nil))
    (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch5116
    .nil))) (Tr.node (0) (Tr.node (-493513818386914833615341230) (Tr.node
    (-309597523219814241486068111) .nil .nil) (Tr.node (0) branch5506 .nil)) (Tr.node (0)
    (Tr.node (0) branch6696 .nil) (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8079 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-560094886663152345809172379) (Tr.node (398089171974522292993630573)
    (Tr.node (-276701715550636413945766463) branch8077 .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) branch6176 .nil) (Tr.node (0) branch4923 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (281531531531531531531531531) branch7488 .nil) (Tr.node (0) branch5508
    .nil)) (Tr.node (0) (Tr.node (344669117647058823529411764) branch6495 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1956660778437749714835931810`. -/
def branch8080 : Tr ℤ :=
  (Tr.node (-1956660778437749714835931810) (Tr.node (-1544026989407815762126586626) (Tr.node (0)
    (Tr.node (1005842151675485008818342154) branch7886 branch7683) (Tr.node (0) branch7888
    branch8070)) (Tr.node (0) (Tr.node (0) branch7889 branch8072) (Tr.node (0) branch7688
    branch8074))) (Tr.node (0) (Tr.node (1707393284080894874363365331) (Tr.node
    (1322751322751322751322751323) branch7890 branch7104) (Tr.node (0) branch7892 branch8075))
    (Tr.node (0) (Tr.node (-826078670016045099322914116) branch8076 branch8078) (Tr.node (0)
    branch7693 branch8079))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-128369704749679075738125802`. -/
def branch8081 : Tr ℤ :=
  (Tr.node (-128369704749679075738125802) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8082 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (202922077922077922077922077) branch8081 .nil) (Tr.node (0) branch6112 .nil)) (Tr.node (0)
    (Tr.node (351617440225035161744022503) branch7110 .nil) (Tr.node (0) branch4918 .nil)))
    (Tr.node (0) (Tr.node (467414529914529914529914531) (Tr.node (-314267756128221244500314267)
    branch4759 .nil) .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-127323656735421441303794244`. -/
def branch8083 : Tr ℤ :=
  (Tr.node (-127323656735421441303794244) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8084 : Tr ℤ :=
  (Tr.node (0) (Tr.node (654186795491143317230273752) (Tr.node (-438596491228070175438596491)
    (Tr.node (0) branch8083 .nil) .nil) (Tr.node (0) (Tr.node (274122807017543859649122807)
    branch7112 .nil) (Tr.node (0) branch4560 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) branch7699 .nil) (Tr.node (0) branch5508 .nil)) (Tr.node (0)
    (Tr.node (-337533753375337533753375338) branch6703 .nil) (Tr.node (0) branch4524 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8085 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-544034818228366615463389659) (Tr.node (-434027777777777777777777777)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0)
    (Tr.node (239463601532567049808429119) branch7114 .nil) .nil)) (Tr.node (0) (Tr.node
    (-428348909657320872274143303) (Tr.node (240384615384615384615384615) branch7496 .nil)
    (Tr.node (0) branch5515 .nil)) (Tr.node (0) (Tr.node (-279017857142857142857142857)
    branch6499 .nil) (Tr.node (0) branch4526 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-627018484161341304198447057`. -/
def branch8086 : Tr ℤ :=
  (Tr.node (-627018484161341304198447057) (Tr.node (520833333333333333333333334) (Tr.node
    (-375375375375375375375375375) (Tr.node (205761316872427983539094650) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7122 .nil) (Tr.node (0) branch5329
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) branch7898 .nil)
    (Tr.node (0) branch5910 .nil)) (Tr.node (0) (Tr.node (276141384388807069219440354) branch6914
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8087 : Tr ℤ :=
  (Tr.node (0) (Tr.node (651041666666666666666666667) (Tr.node (-430539609644087256027554535)
    (Tr.node (0) branch6504 .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7116 .nil) (Tr.node (0) branch5127 .nil))) (Tr.node (0)
    (Tr.node (-474254742547425474254742548) (Tr.node (292397660818713450292397660) branch7703
    .nil) .nil) (Tr.node (0) (Tr.node (332446808510638297872340425) branch6707 .nil) (Tr.node (0)
    branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-128899200824954885279711265`. -/
def branch8088 : Tr ℤ :=
  (Tr.node (-128899200824954885279711265) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8089 : Tr ℤ :=
  (Tr.node (0) (Tr.node (474330357142857142857142859) (Tr.node (-464684014869888475836431227)
    (Tr.node (238549618320610687022900763) branch8088 .nil) (Tr.node (0) branch5536 .nil))
    (Tr.node (0) (Tr.node (0) branch7119 .nil) (Tr.node (0) branch4929 .nil))) (Tr.node (0)
    (Tr.node (481204710144927536231884058) (Tr.node (306372549019607843137254901) .nil .nil)
    (Tr.node (0) branch5518 .nil)) (Tr.node (0) (Tr.node (0) branch6502 .nil) (Tr.node (0)
    branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-725676072898295120517342742`. -/
def branch8090 : Tr ℤ :=
  (Tr.node (-725676072898295120517342742) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) .nil .nil) (Tr.node (0) branch6316 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132 .nil)))
    (Tr.node (0) (Tr.node (482253086419753086419753086) (Tr.node (276854928017718715393133997)
    branch7707 .nil) (Tr.node (0) branch5116 .nil)) (Tr.node (0) (Tr.node
    (282379518072289156626506024) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8091 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-376344086021505376344086022) (Tr.node
    (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch5914 .nil)) (Tr.node (0)
    (Tr.node (279017857142857142857142857) .nil .nil) (Tr.node (0) branch4933 .nil))) (Tr.node
    (0) (Tr.node (410692951015531660692951017) (Tr.node (269687162891046386192017259) branch5930
    .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch5130 .nil) (Tr.node (0)
    branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8092 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1029187704787833711142500628) (Tr.node
    (1068018353174603174603174606) branch7894 branch7697) (Tr.node (0) branch7895 branch8082))
    (Tr.node (0) (Tr.node (-869849213769358959921573355) branch7896 branch8084) (Tr.node (0)
    branch7701 branch8085))) (Tr.node (0) (Tr.node (2077494390621858024353827433) (Tr.node
    (1127778109294400021217063826) branch8086 branch8087) (Tr.node (0) branch7901 branch8089))
    (Tr.node (0) (Tr.node (1484984326609874855488890582) branch7904 branch7706) (Tr.node (0)
    branch8090 branch8091))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-724418555300908242084712674`. -/
def branch8093 : Tr ℤ :=
  (Tr.node (-724418555300908242084712674) (Tr.node (-607638888888888888888888889) (Tr.node
    (372023809523809523809523810) (Tr.node (189393939393939393939393939) .nil .nil) (Tr.node (0)
    branch6319 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0)
    branch4749 .nil))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (-220458553791887125220458553) branch7908 .nil) (Tr.node (0) branch5713 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4746 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8094 : Tr ℤ :=
  (Tr.node (0) (Tr.node (548245614035087719298245615) (Tr.node (-416666666666666666666666666)
    (Tr.node (-270124257158292814694759589) branch7676 .nil) (Tr.node (0) branch6121 .nil))
    (Tr.node (0) (Tr.node (-373412994772218073188946975) branch6337 .nil) .nil)) (Tr.node (0)
    (Tr.node (444613821138211382113821139) (Tr.node (234962406015037593984962406) branch6176
    .nil) (Tr.node (0) branch5528 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466)
    branch6512 .nil) (Tr.node (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111209964412811387900355871`. -/
def branch8095 : Tr ℤ :=
  (Tr.node (111209964412811387900355871) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8096 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (408496732026143790849673203) (Tr.node
    (-165343915343915343915343915) branch8095 .nil) (Tr.node (0) branch6123 .nil)) (Tr.node (0)
    (Tr.node (-364697301239970824215900802) branch6934 .nil) (Tr.node (0) branch5139 .nil)))
    (Tr.node (0) (Tr.node (516528925619834710743801653) (Tr.node (-307314074984634296250768285)
    branch7713 .nil) .nil) (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil)
    (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8097 : Tr ℤ :=
  (Tr.node (0) (Tr.node (687482595377332219437482596) (Tr.node (411184210526315789473684211)
    (Tr.node (-274876305662451896646509070) branch5921 .nil) (Tr.node (0) branch5921 .nil))
    (Tr.node (0) (Tr.node (-262605042016806722689075630) branch7128 .nil) (Tr.node (0) branch4609
    .nil))) (Tr.node (0) (Tr.node (491898148148148148148148149) (Tr.node (0) branch6504 .nil)
    (Tr.node (0) branch5532 .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) branch6514
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `814060433201058201058201061`. -/
def branch8098 : Tr ℤ :=
  (Tr.node (814060433201058201058201061) (Tr.node (-536690085870413739266198283) (Tr.node
    (-399361022364217252396166134) .nil (Tr.node (0) branch6325 .nil)) (Tr.node (0) (Tr.node
    (258264462809917355371900826) branch7309 .nil) .nil)) (Tr.node (0) (Tr.node
    (372023809523809523809523809) (Tr.node (-292911540714704159343878148) branch7913 .nil)
    (Tr.node (0) branch5719 .nil)) (Tr.node (0) (Tr.node (-313807531380753138075313808)
    branch6720 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `107250107250107250107250107`. -/
def branch8099 : Tr ℤ :=
  (Tr.node (107250107250107250107250107) .nil .nil)

end TernaryGoldbach.MinorArcs.SmallG2
