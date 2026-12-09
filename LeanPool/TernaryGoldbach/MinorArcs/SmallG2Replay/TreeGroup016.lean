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
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8640 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-93843843843843843843843843) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8641 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539683) (Tr.node (411184210526315789473684211)
    (Tr.node (230627306273062730627306273) branch8042 .nil) (Tr.node (0) branch6065 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch5076 .nil))) (Tr.node (0) (Tr.node
    (508130081300813008130081300) .nil (Tr.node (0) branch5663 .nil)) (Tr.node (0) (Tr.node
    (-333037300177619893428063943) branch5422 .nil) (Tr.node (0) branch4482 branch8640))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8642 : Tr ℤ :=
  (Tr.node (0) (Tr.node (89992800575953923686105111) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8643 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-662667410714285714285714287) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) branch8045 .nil) (Tr.node (0) branch4796 .nil)) (Tr.node (0)
    (Tr.node (-277777777777777777777777778) .nil .nil) (Tr.node (0) branch4817 .nil))) (Tr.node
    (0) (Tr.node (-393757159221076746849942728) (Tr.node (0) branch7651 .nil) (Tr.node (0)
    branch5469 .nil)) (Tr.node (0) (Tr.node (0) branch6461 .nil) (Tr.node (0) .nil branch8642))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8644 : Tr ℤ :=
  (Tr.node (0) (Tr.node (108225108225108225108225108) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `949349647266313932980599652`. -/
def branch8645 : Tr ℤ :=
  (Tr.node (949349647266313932980599652) (Tr.node (545634920634920634920634922) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch6070 .nil)) (Tr.node (0) (Tr.node (242248062015503875968992248) branch5869 .nil) .nil))
    (Tr.node (0) (Tr.node (-451496388028895768833849330) (Tr.node (0) branch7653 .nil) (Tr.node
    (0) branch5667 .nil)) (Tr.node (0) (Tr.node (269396551724137931034482759) branch6656 .nil)
    (Tr.node (0) branch4691 branch8644))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8646 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1355100951810100353607301066) (Tr.node (-903831487776063531285446505)
    (Tr.node (1078180114638447971781305118) branch8634 branch8635) (Tr.node (0) branch8222
    branch8425)) (Tr.node (0) (Tr.node (0) branch8426 branch8637) (Tr.node (0) branch8639
    branch8041))) (Tr.node (0) (Tr.node (0) (Tr.node (1168045983013088276246170985) branch8429
    branch8641) (Tr.node (0) branch8226 branch8431)) (Tr.node (0) (Tr.node
    (-853457072836165729689862606) branch8432 branch8643) (Tr.node (0) branch8645 branch8436))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-579365079365079365079365081`. -/
def branch8647 : Tr ℤ :=
  (Tr.node (-579365079365079365079365081) (Tr.node (523915187376725838264299803) (Tr.node
    (-274122807017543859649122807) (Tr.node (183553597650513950073421439) branch8438 .nil)
    (Tr.node (0) branch6466 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil
    .nil) (Tr.node (0) branch5474 .nil))) (Tr.node (0) (Tr.node (-382764654418197725284339458)
    (Tr.node (-279955207166853303471444568) branch6817 .nil) (Tr.node (0) branch5859 .nil))
    (Tr.node (0) (Tr.node (0) branch6869 .nil) (Tr.node (0) branch4891 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8648 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-86088154269972451790633608) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8649 : Tr ℤ :=
  (Tr.node (0) (Tr.node (593932748538011695906432749) (Tr.node (420875420875420875420875420)
    (Tr.node (252525252525252525252525252) branch7783 .nil) .nil) (Tr.node (0) (Tr.node
    (-267475035663338088445078459) branch7073 .nil) .nil)) (Tr.node (0) (Tr.node
    (400641025641025641025641026) (Tr.node (165343915343915343915343915) branch7657 .nil)
    (Tr.node (0) branch5344 .nil)) (Tr.node (0) (Tr.node (312500000000000000000000000) branch6660
    .nil) (Tr.node (0) branch4694 branch8648))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8650 : Tr ℤ :=
  (Tr.node (0) (Tr.node (109361329833770778652668416) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8651 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-541907514450867052023121389) (Tr.node (0) (Tr.node
    (257201646090534979423868312) branch6524 .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0)
    (Tr.node (-248015873015873015873015873) branch7077 .nil) (Tr.node (0) branch5084 .nil)))
    (Tr.node (0) (Tr.node (440505804311774461028192372) (Tr.node (-307503075030750307503075030)
    branch7426 .nil) (Tr.node (0) branch5479 .nil)) (Tr.node (0) (Tr.node
    (315656565656565656565656565) branch6663 .nil) (Tr.node (0) .nil branch8650))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8652 : Tr ℤ :=
  (Tr.node (0) (Tr.node (88214537755822159491884262) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-744369717584003298289012576`. -/
def branch8653 : Tr ℤ :=
  (Tr.node (-744369717584003298289012576) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (192604006163328197226502311) .nil .nil) (Tr.node (0) branch6270 .nil)) (Tr.node (0)
    (Tr.node (336021505376344086021505376) branch6998 .nil) (Tr.node (0) branch5288 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (-263713080168776371308016877) branch6665 .nil) (Tr.node (0) branch4415
    branch8652))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8654 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-612124282337048294495103008) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5865 .nil)) (Tr.node (0) (Tr.node
    (250668449197860962566844920) branch7079 .nil) (Tr.node (0) branch4895 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (0) branch7458 .nil) (Tr.node (0) branch5482 .nil)) (Tr.node (0)
    (Tr.node (-357142857142857142857142857) branch6470 .nil) (Tr.node (0) branch4448
    branch8443))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8655 : Tr ℤ :=
  (Tr.node (0) (Tr.node (89221984296930763740185581) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8656 : Tr ℤ :=
  (Tr.node (0) (Tr.node (645661157024793388429752067) (Tr.node (-429061784897025171624713959)
    (Tr.node (144675925925925925925925925) branch7776 .nil) (Tr.node (0) branch6079 .nil))
    (Tr.node (0) (Tr.node (254065040650406504065040650) .nil .nil) (Tr.node (0) branch4730
    .nil))) (Tr.node (0) (Tr.node (-446428571428571428571428572) (Tr.node (0) branch6932 .nil)
    (Tr.node (0) branch5672 .nil)) (Tr.node (0) (Tr.node (0) branch5436 .nil) (Tr.node (0)
    branch4701 branch8655))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `764198908730158730158730161`. -/
def branch8657 : Tr ℤ :=
  (Tr.node (764198908730158730158730161) (Tr.node (-588037634408602150537634408) (Tr.node
    (337230215827338129496402878) (Tr.node (0) branch6396 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-337381916329284750337381916) branch7265 .nil) (Tr.node (0) branch5292
    .nil))) (Tr.node (0) (Tr.node (-408496732026143790849673204) (Tr.node (0) branch6614 .nil)
    (Tr.node (0) branch5869 .nil)) (Tr.node (0) (Tr.node (-284090909090909090909090909)
    branch6878 .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8658 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-568181818181818181818181820) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) branch8057 .nil) (Tr.node (0) branch6083 .nil)) (Tr.node (0)
    (Tr.node (-276957163958641063515509601) branch7085 .nil) (Tr.node (0) branch5089 .nil)))
    (Tr.node (0) (Tr.node (-391069397042093287827076224) (Tr.node (-219298245614035087719298245)
    branch6470 .nil) (Tr.node (0) branch4891 .nil)) (Tr.node (0) (Tr.node
    (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4495 branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8659 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-118091639111950873878129428) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8660 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-581641285956006768189509306) (Tr.node (-413907284768211920529801324)
    (Tr.node (243664717348927875243664717) branch8237 .nil) (Tr.node (0) branch5760 .nil))
    (Tr.node (0) (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4452 .nil))) (Tr.node (0)
    (Tr.node (480030721966205837173579109) (Tr.node (-298685782556750298685782556) .nil .nil)
    (Tr.node (0) branch4686 .nil)) (Tr.node (0) (Tr.node (306372549019607843137254902) .nil .nil)
    (Tr.node (0) branch4413 branch8659))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2181138571426931234534251174`. -/
def branch8661 : Tr ℤ :=
  (Tr.node (-2181138571426931234534251174) (Tr.node (2387867649047214697614560964) (Tr.node
    (1453612151987250470333573416) (Tr.node (0) branch8647 branch8649) (Tr.node (0) branch8231
    branch8440)) (Tr.node (0) (Tr.node (-725113499236306253850113504) branch8442 branch8651)
    (Tr.node (0) branch8653 branch8654))) (Tr.node (0) (Tr.node (-1299543853832388006668924472)
    (Tr.node (-933446036474834885957030946) branch8446 branch8656) (Tr.node (0) branch8054
    branch8235)) (Tr.node (0) (Tr.node (0) branch8657 branch8658) (Tr.node (0) branch8660
    branch8449))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8662 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-118764845605700712589073634) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8663 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-506756756756756756756756759) (Tr.node (405844155844155844155844156)
    (Tr.node (253036437246963562753036437) branch8240 .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) branch7088 .nil) (Tr.node (0) branch4813 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-303030303030303030303030303) branch7666 .nil) (Tr.node (0) branch5678
    .nil)) (Tr.node (0) (Tr.node (0) branch5380 .nil) (Tr.node (0) branch4584 branch8662))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8664 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-74671445639187574671445639) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8665 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-343137254901960784313725491) (Tr.node
    (200000000000000000000000000) branch6176 .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0)
    (Tr.node (240384615384615384615384615) branch7092 .nil) (Tr.node (0) branch4942 .nil)))
    (Tr.node (0) (Tr.node (-385802469135802469135802470) (Tr.node (257201646090534979423868312)
    branch7670 .nil) .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch5768 .nil)
    (Tr.node (0) branch4503 branch8664))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8666 : Tr ℤ :=
  (Tr.node (0) (Tr.node (111111111111111111111111111) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `951571104632329122125040496`. -/
def branch8667 : Tr ℤ :=
  (Tr.node (951571104632329122125040496) (Tr.node (516141141141141141141141143) (Tr.node (0)
    (Tr.node (0) branch8245 .nil) (Tr.node (0) branch6283 .nil)) (Tr.node (0) (Tr.node
    (-350631136044880785413744740) branch7270 .nil) (Tr.node (0) branch5095 .nil))) (Tr.node (0)
    (Tr.node (473484848484848484848484849) (Tr.node (-208333333333333333333333333) branch7672
    .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node (-320512820512820512820512821)
    .nil .nil) (Tr.node (0) branch4478 branch8666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8668 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-119217930376728659990462565) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8669 : Tr ℤ :=
  (Tr.node (0) (Tr.node (612745098039215686274509805) (Tr.node (432525951557093425605536332)
    (Tr.node (-264550264550264550264550264) .nil .nil) (Tr.node (0) branch6090 .nil)) (Tr.node
    (0) (Tr.node (-208333333333333333333333333) branch5436 .nil) (Tr.node (0) branch5098 .nil)))
    (Tr.node (0) (Tr.node (450102880658436213991769548) (Tr.node (0) branch7568 .nil) (Tr.node
    (0) branch5682 .nil)) (Tr.node (0) (Tr.node (-334224598930481283422459893) branch6679 .nil)
    (Tr.node (0) branch4505 branch8668))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8670 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-99206349206349206349206349) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8671 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-471384205856255545696539487) (Tr.node (-349720223820943245403677059)
    (Tr.node (224014336917562724014336917) branch6233 .nil) (Tr.node (0) branch6046 .nil))
    (Tr.node (0) (Tr.node (0) branch7097 .nil) (Tr.node (0) branch5102 .nil))) (Tr.node (0)
    (Tr.node (434027777777777777777777777) (Tr.node (-312109862671660424469413233) .nil .nil)
    (Tr.node (0) branch5278 .nil)) (Tr.node (0) (Tr.node (-344036697247706422018348624) .nil
    .nil) (Tr.node (0) branch4510 branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `850107038429406850459482040`. -/
def branch8672 : Tr ℤ :=
  (Tr.node (850107038429406850459482040) (Tr.node (605620155038759689922480621) (Tr.node
    (347222222222222222222222222) (Tr.node (0) branch7986 .nil) (Tr.node (0) branch6094 .nil))
    (Tr.node (0) (Tr.node (-265957446808510638297872340) branch7277 .nil) (Tr.node (0) branch4808
    .nil))) (Tr.node (0) (Tr.node (-454309449636552440290758049) (Tr.node
    (-300120048019207683073229291) branch7679 .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (324675324675324675324675324) branch6683 .nil) (Tr.node (0) branch4715 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8673 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2817153628349120343219661473) (Tr.node (0) (Tr.node
    (-789620249454044467894883409) branch8451 branch8663) (Tr.node (0) branch8453 branch8455))
    (Tr.node (0) (Tr.node (-880544626533073259645788533) branch8244 branch8665) (Tr.node (0)
    branch8667 branch8458))) (Tr.node (0) (Tr.node (-1418194194946221408459154853) (Tr.node
    (-1508953943751876082703150376) branch8459 branch8669) (Tr.node (0) branch8247 branch8462))
    (Tr.node (0) (Tr.node (-905181743917145470883187614) branch8250 branch8671) (Tr.node (0)
    branch8672 branch8464))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8674 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-73877068557919621749408983) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8675 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-418994413407821229050279330) (Tr.node
    (195312500000000000000000000) branch8253 .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0)
    (Tr.node (255102040816326530612244898) .nil .nil) (Tr.node (0) branch5106 .nil))) (Tr.node
    (0) (Tr.node (-456442357850808555033907147) (Tr.node (0) branch7682 .nil) .nil) (Tr.node (0)
    (Tr.node (-297619047619047619047619047) branch6686 .nil) (Tr.node (0) branch4718
    branch8674))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8676 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-120221207020918490021639817) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8677 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (319809941520467836257309942) (Tr.node
    (-269541778975741239892183288) branch7581 .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) branch7100 .nil) (Tr.node (0) branch5108 .nil)))
    (Tr.node (0) (Tr.node (461154513888888888888888889) (Tr.node (297619047619047619047619047)
    branch7110 .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node
    (330687830687830687830687831) branch6489 .nil) (Tr.node (0) .nil branch8676))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `675338036449147560258671372`. -/
def branch8678 : Tr ℤ :=
  (Tr.node (675338036449147560258671372) (Tr.node (-491898148148148148148148149) (Tr.node
    (330105633802816901408450704) (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4955 .nil)) (Tr.node (0) (Tr.node (276854928017718715393133997) .nil .nil) (Tr.node (0)
    branch5312 .nil))) (Tr.node (0) (Tr.node (365497076023391812865497076) (Tr.node
    (-284252416145537237066515065) branch6859 .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0)
    (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8679 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-534188034188034188034188034) (Tr.node (0) (Tr.node (0) branch8071 .nil)
    (Tr.node (0) branch6101 .nil)) (Tr.node (0) (Tr.node (-272727272727272727272727273) .nil
    .nil) .nil)) (Tr.node (0) (Tr.node (-377539813289401427786930260) (Tr.node
    (229779411764705882352941176) branch7685 .nil) (Tr.node (0) branch5691 .nil)) (Tr.node (0)
    (Tr.node (-335120643431635388739946380) branch4905 .nil) (Tr.node (0) branch4514 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8680 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-510899182561307901907356948) (Tr.node (372023809523809523809523810)
    (Tr.node (218722659667541557305336832) branch8259 .nil) (Tr.node (0) branch6104 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (292397660818713450292397660) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-330396475770925110132158590) branch6098 .nil) (Tr.node (0) branch4724
    branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8681 : Tr ℤ :=
  (Tr.node (0) (Tr.node (697544642857142857142857144) (Tr.node (-344352617079889807162534436)
    (Tr.node (-189393939393939393939393939) branch8077 .nil) (Tr.node (0) branch5856 .nil))
    (Tr.node (0) (Tr.node (-223214285714285714285714286) .nil .nil) (Tr.node (0) branch5116
    .nil))) (Tr.node (0) (Tr.node (-387760857304004512126339538) (Tr.node
    (-309597523219814241486068111) .nil .nil) (Tr.node (0) branch5506 .nil)) (Tr.node (0)
    (Tr.node (0) branch6696 .nil) (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1528194971643018662789981653`. -/
def branch8682 : Tr ℤ :=
  (Tr.node (-1528194971643018662789981653) (Tr.node (-1290559384081865415138371475) (Tr.node (0)
    (Tr.node (1005842151675485008818342154) branch8466 branch8675) (Tr.node (0) branch8255
    branch8677)) (Tr.node (0) (Tr.node (0) branch8678 branch8679) (Tr.node (0) branch8257
    branch8258))) (Tr.node (0) (Tr.node (1762680155774016567485058452) (Tr.node
    (1218323586744639376218323587) branch8469 branch8680) (Tr.node (0) branch8262 branch8471))
    (Tr.node (0) (Tr.node (-796777216663958835844245574) branch8265 branch8681) (Tr.node (0)
    branch8473 branch8475))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8683 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-118623962040332147093712930) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8684 : Tr ℤ :=
  (Tr.node (0) (Tr.node (578703703703703703703703705) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) branch8267 .nil) (Tr.node (0) branch6109 .nil)) (Tr.node (0)
    (Tr.node (-268048606147248034310221587) branch7108 .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node (226449275362318840579710144)
    branch7696 .nil) (Tr.node (0) branch5701 .nil)) (Tr.node (0) (Tr.node
    (272925764192139737991266376) .nil .nil) (Tr.node (0) branch4730 branch8683))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `797896110396110396110396113`. -/
def branch8685 : Tr ℤ :=
  (Tr.node (797896110396110396110396113) (Tr.node (-522019741837509491268033410) (Tr.node
    (-394321766561514195583596215) (Tr.node (231481481481481481481481481) branch8269 .nil)
    (Tr.node (0) branch6307 .nil)) (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0)
    branch5322 .nil))) (Tr.node (0) (Tr.node (448994252873563218390804598) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch5703 .nil)) (Tr.node (0) (Tr.node
    (292968750000000000000000000) branch6909 .nil) (Tr.node (0) branch4732 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8686 : Tr ℤ :=
  (Tr.node (0) (Tr.node (90317919075144508670520231) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8687 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (202922077922077922077922077) branch8081 .nil) (Tr.node (0) branch6112 .nil)) (Tr.node (0)
    (Tr.node (263713080168776371308016878) branch7110 .nil) (Tr.node (0) branch4918 .nil)))
    (Tr.node (0) (Tr.node (367254273504273504273504275) (Tr.node (-314267756128221244500314267)
    branch4759 .nil) .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil)
    (Tr.node (0) .nil branch8686))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8688 : Tr ℤ :=
  (Tr.node (0) (Tr.node (654186795491143317230273752) (Tr.node (-438596491228070175438596491)
    (Tr.node (0) branch8083 .nil) .nil) (Tr.node (0) (Tr.node (274122807017543859649122807)
    branch7112 .nil) (Tr.node (0) branch4560 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) branch7699 .nil) (Tr.node (0) branch5508 .nil)) (Tr.node (0)
    (Tr.node (-337533753375337533753375338) branch6703 .nil) (Tr.node (0) branch4524
    branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8689 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-83333333333333333333333333) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `917658730158730158730158733`. -/
def branch8690 : Tr ℤ :=
  (Tr.node (917658730158730158730158733) (Tr.node (651041666666666666666666667) (Tr.node
    (372023809523809523809523810) (Tr.node (137061403508771929824561403) branch6512 .nil)
    (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil
    .nil) (Tr.node (0) branch5327 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-296384113811499703615886188) branch6563 .nil) (Tr.node (0) branch5705 .nil)) (Tr.node (0)
    (Tr.node (0) branch6705 .nil) (Tr.node (0) branch4735 branch8689))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8691 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-618706263867554190134835298) (Tr.node (-361689814814814814814814815)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0)
    (Tr.node (239463601532567049808429119) branch7114 .nil) .nil)) (Tr.node (0) (Tr.node
    (-428348909657320872274143303) (Tr.node (240384615384615384615384615) branch7496 .nil)
    (Tr.node (0) branch5515 .nil)) (Tr.node (0) (Tr.node (-279017857142857142857142857)
    branch6499 .nil) (Tr.node (0) branch4526 branch8480))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-680735024327989152109755126`. -/
def branch8692 : Tr ℤ :=
  (Tr.node (-680735024327989152109755126) (Tr.node (0) (Tr.node (-387797311271975180972078594)
    (Tr.node (188253012048192771084337349) branch8077 .nil) (Tr.node (0) branch6314 .nil))
    (Tr.node (0) (Tr.node (-338066260987153482082488167) branch7298 .nil) (Tr.node (0) branch4764
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-288184438040345821325648414) branch7903 .nil)
    .nil) (Tr.node (0) (Tr.node (-254065040650406504065040650) branch6916 .nil) (Tr.node (0)
    branch4741 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8693 : Tr ℤ :=
  (Tr.node (0) (Tr.node (111259457053849577214063195) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8694 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-464176496286588029707295764) (Tr.node (-338203463203463203463203463)
    .nil (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (266714082503556187766714082)
    branch7122 .nil) (Tr.node (0) branch5130 .nil))) (Tr.node (0) (Tr.node
    (445156695156695156695156695) (Tr.node (0) branch7705 .nil) (Tr.node (0) branch5521 .nil))
    (Tr.node (0) (Tr.node (312500000000000000000000000) branch6504 .nil) (Tr.node (0) branch4530
    branch8693))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8695 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-118175372252422595131174663) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-609935332157554379776602002`. -/
def branch8696 : Tr ℤ :=
  (Tr.node (-609935332157554379776602002) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) branch8278 .nil) (Tr.node (0) branch6316 .nil))
    (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132
    .nil))) (Tr.node (0) (Tr.node (482253086419753086419753086) (Tr.node
    (276854928017718715393133997) branch7707 .nil) (Tr.node (0) branch5116 .nil)) (Tr.node (0)
    (Tr.node (282379518072289156626506024) .nil .nil) (Tr.node (0) .nil branch8695))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8697 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1001034551634680557989347475) (Tr.node
    (1133122519841269841269841272) branch8477 branch8684) (Tr.node (0) branch8685 branch8687))
    (Tr.node (0) (Tr.node (-750117413003075435017358796) branch8479 branch8688) (Tr.node (0)
    branch8690 branch8691))) (Tr.node (0) (Tr.node (1786186547230681299843769591) (Tr.node
    (1198639787298935168609354075) branch8483 branch8484) (Tr.node (0) branch8275 branch8486))
    (Tr.node (0) (Tr.node (1398178771054319299933335027) branch8692 branch8694) (Tr.node (0)
    branch8696 branch8489))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8698 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-494722955145118733509234831) (Tr.node (388198757763975155279503106)
    (Tr.node (228102189781021897810218978) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (192901234567901234567901234) branch6530 .nil) (Tr.node (0) branch5135 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (289351851851851851851851851) branch7710 .nil) (Tr.node (0) branch5711
    .nil)) (Tr.node (0) (Tr.node (-326939843068875326939843069) branch6713 .nil) (Tr.node (0)
    branch4744 branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8699 : Tr ℤ :=
  (Tr.node (0) (Tr.node (105218855218855218855218855) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8700 : Tr ℤ :=
  (Tr.node (0) (Tr.node (443817878028404344193817879) (Tr.node (-347222222222222222222222222)
    (Tr.node (-270124257158292814694759589) branch7676 .nil) (Tr.node (0) branch6121 .nil))
    (Tr.node (0) (Tr.node (-280059746079163554891710232) branch6337 .nil) .nil)) (Tr.node (0)
    (Tr.node (444613821138211382113821139) (Tr.node (234962406015037593984962406) branch6176
    .nil) (Tr.node (0) branch5528 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466)
    branch6512 .nil) (Tr.node (0) branch4536 branch8699))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8701 : Tr ℤ :=
  (Tr.node (0) (Tr.node (89541547277936962750716332) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8702 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (408496732026143790849673203) (Tr.node
    (-165343915343915343915343915) branch8095 .nil) (Tr.node (0) branch6123 .nil)) (Tr.node (0)
    (Tr.node (-273522975929978118161925602) branch6934 .nil) (Tr.node (0) branch5139 .nil)))
    (Tr.node (0) (Tr.node (430440771349862258953168045) (Tr.node (-307314074984634296250768285)
    branch7713 .nil) .nil) (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil)
    (Tr.node (0) branch4538 branch8701))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8703 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-263296471827277514481305950) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (260416666666666666666666667) branch7130 .nil) (Tr.node (0) branch5142 .nil)))
    (Tr.node (0) (Tr.node (-471190091545503500269251482) .nil (Tr.node (0) branch5717 .nil))
    (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6718 .nil) (Tr.node (0) branch4530
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8704 : Tr ℤ :=
  (Tr.node (0) (Tr.node (113636363636363636363636363) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8705 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-566465256797583081570996980) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) branch8101 .nil) (Tr.node (0) branch5436 .nil))
    (Tr.node (0) (Tr.node (0) branch7132 .nil) (Tr.node (0) branch4817 .nil))) (Tr.node (0)
    (Tr.node (-409915123456790123456790124) (Tr.node (-310366232153941651148355058) .nil .nil)
    (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (0) branch5265 .nil) (Tr.node (0)
    branch4545 branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3597765366722475725896413448`. -/
def branch8706 : Tr ℤ :=
  (Tr.node (3597765366722475725896413448) (Tr.node (-1569519320166564454103738450) (Tr.node (0)
    (Tr.node (0) branch7907 branch8698) (Tr.node (0) branch8282 branch8700)) (Tr.node (0)
    (Tr.node (-831614083493782741903042659) branch8493 branch8702) (Tr.node (0) branch8285
    branch8496))) (Tr.node (0) (Tr.node (1939888271600704498783556861) (Tr.node
    (1167650753040007425972338257) branch8497 branch8703) (Tr.node (0) branch8289 branch8499))
    (Tr.node (0) (Tr.node (-1015197927478629233015197929) branch7916 branch8705) (Tr.node (0)
    branch8291 branch8502))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8707 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-77736318407960199004975124) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8708 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-558035714285714285714285716) (Tr.node (353107344632768361581920904)
    (Tr.node (-186011904761904761904761904) branch5120 .nil) (Tr.node (0) branch6134 .nil))
    (Tr.node (0) (Tr.node (-268817204301075268817204301) .nil .nil) (Tr.node (0) branch5149
    .nil))) (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node
    (-302846759539672925499697153) branch7724 .nil) (Tr.node (0) branch5725 .nil)) (Tr.node (0)
    (Tr.node (0) branch6726 .nil) (Tr.node (0) .nil branch8707))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8709 : Tr ℤ :=
  (Tr.node (0) (Tr.node (116877045348293595137914913) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8710 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553097345132743362831858409) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch8106 .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0)
    (Tr.node (0) branch6897 .nil) (Tr.node (0) branch5153 .nil))) (Tr.node (0) (Tr.node
    (363756613756613756613756614) (Tr.node (-212585034013605442176870748) branch7726 .nil)
    (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node (-338753387533875338753387534) .nil
    .nil) (Tr.node (0) branch4553 branch8709))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8711 : Tr ℤ :=
  (Tr.node (0) (Tr.node (98154691794267765999214762) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-666437209804556743332253539`. -/
def branch8712 : Tr ℤ :=
  (Tr.node (-666437209804556743332253539) (Tr.node (-651041666666666666666666667) (Tr.node
    (390625000000000000000000000) (Tr.node (-257864878803506962351727694) branch7335 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch7320 .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (247279920870425321463897131) .nil .nil) (Tr.node (0)
    branch5730 .nil)) (Tr.node (0) (Tr.node (-320239111870196413321947054) branch6730 .nil)
    (Tr.node (0) branch4759 branch8711))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8713 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-119189511323003575685339690) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8714 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-528169014084507042253521129) (Tr.node (-432525951557093425605536332)
    (Tr.node (250000000000000000000000000) branch8111 .nil) (Tr.node (0) branch6098 .nil))
    (Tr.node (0) (Tr.node (271739130434782608695652173) branch5760 .nil) .nil)) (Tr.node (0)
    (Tr.node (-456871345029239766081871345) (Tr.node (267094017094017094017094017) branch7730
    .nil) (Tr.node (0) branch5733 .nil)) (Tr.node (0) (Tr.node (277777777777777777777777778)
    branch6732 .nil) (Tr.node (0) .nil branch8713))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8715 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-682043650793650793650793651) (Tr.node (-349301397205588822355289422)
    (Tr.node (0) branch8114 .nil) (Tr.node (0) branch6143 .nil)) (Tr.node (0) (Tr.node
    (-278396436525612472160356347) branch7142 .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0)
    (Tr.node (363756613756613756613756614) (Tr.node (259605399792315680166147455) .nil .nil)
    (Tr.node (0) branch4966 .nil)) (Tr.node (0) (Tr.node (343406593406593406593406593) branch6535
    .nil) (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8716 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-592161929371231696813092163) (Tr.node (416666666666666666666666666)
    (Tr.node (216450216450216450216450216) branch8303 .nil) (Tr.node (0) branch4938 .nil))
    (Tr.node (0) (Tr.node (-209263392857142857142857143) branch7326 .nil) .nil)) (Tr.node (0)
    (Tr.node (484496124031007751937984496) (Tr.node (-204248366013071895424836601) branch5760
    .nil) (Tr.node (0) branch5736 .nil)) (Tr.node (0) (Tr.node (-324675324675324675324675324)
    branch6738 .nil) (Tr.node (0) branch4766 branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8717 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1829101261266575505407583052) (Tr.node (-840284693873068202126700592)
    (Tr.node (-782753986415313646434927902) branch8504 branch8708) (Tr.node (0) branch8506
    branch8508)) (Tr.node (0) (Tr.node (-1729444283583537969502881789) branch8510 branch8710)
    (Tr.node (0) branch8712 branch8512))) (Tr.node (0) (Tr.node (2026791858251288373082421777)
    (Tr.node (-764412945433679085991685678) branch8514 branch8714) (Tr.node (0) branch8299
    branch8516)) (Tr.node (0) (Tr.node (1436879105398311680145296448) branch8517 branch8715)
    (Tr.node (0) branch8716 branch8519))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8718 : Tr ℤ :=
  (Tr.node (0) (Tr.node (113224637681159420289855072) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8719 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-492125984251968503937007876) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) (Tr.node (0) branch6147 .nil)) (Tr.node
    (0) (Tr.node (0) branch7329 .nil) (Tr.node (0) branch5157 .nil))) (Tr.node (0) (Tr.node
    (428921568627450980392156863) (Tr.node (0) branch7736 .nil) (Tr.node (0) branch4878 .nil))
    (Tr.node (0) (Tr.node (-326370757180156657963446475) branch6741 .nil) (Tr.node (0) branch4642
    branch8718))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8720 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-84688346883468834688346883) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8721 : Tr ℤ :=
  (Tr.node (0) (Tr.node (652796495956873315363881403) (Tr.node (-351829513470044229995979092)
    (Tr.node (148809523809523809523809523) branch7962 .nil) (Tr.node (0) branch5169 .nil))
    (Tr.node (0) (Tr.node (244140625000000000000000000) .nil .nil) (Tr.node (0) branch5159
    .nil))) (Tr.node (0) (Tr.node (452898550724637681159420291) (Tr.node
    (300480769230769230769230769) branch7531 .nil) (Tr.node (0) branch5552 .nil)) (Tr.node (0)
    (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4564 branch8720))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8722 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-119360229171640009548818333) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8723 : Tr ℤ :=
  (Tr.node (0) (Tr.node (496031746031746031746031748) (Tr.node (-435540069686411149825783972)
    (Tr.node (-265251989389920424403183023) .nil .nil) (Tr.node (0) branch6151 .nil)) (Tr.node
    (0) (Tr.node (0) branch7147 .nil) (Tr.node (0) branch5162 .nil))) (Tr.node (0) (Tr.node
    (-395275297619047619047619048) (Tr.node (-306936771025168815224063842) .nil .nil) (Tr.node
    (0) branch5741 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6744 .nil)
    (Tr.node (0) branch4566 branch8722))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8724 : Tr ℤ :=
  (Tr.node (0) (Tr.node (89158345221112696148359486) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8725 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-427594070695553021664766248) (Tr.node
    (-171703296703296703296703296) branch7962 .nil) (Tr.node (0) branch6153 .nil)) (Tr.node (0)
    (Tr.node (-269978401727861771058315335) branch6833 .nil) .nil)) (Tr.node (0) (Tr.node
    (437937937937937937937937938) (Tr.node (-248015873015873015873015873) branch6998 .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6748 .nil) (Tr.node (0) branch4589
    branch8724))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8726 : Tr ℤ :=
  (Tr.node (0) (Tr.node (99800399201596806387225548) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8727 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-694444444444444444444444445) (Tr.node (369385342789598108747044917)
    (Tr.node (257997936016511867905056759) branch8124 .nil) (Tr.node (0) branch6159 .nil))
    (Tr.node (0) (Tr.node (-276344878408253500368459838) branch6831 .nil) .nil)) (Tr.node (0)
    (Tr.node (353652263374485596707818931) (Tr.node (0) branch7744 .nil) (Tr.node (0) branch5559
    .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) branch6547 .nil) (Tr.node (0)
    branch4573 branch8726))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8728 : Tr ℤ :=
  (Tr.node (0) (Tr.node (114416475972540045766590389) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-694796240009005966452774967`. -/
def branch8729 : Tr ℤ :=
  (Tr.node (-694796240009005966452774967) (Tr.node (528033794162826420890937021) (Tr.node
    (390625000000000000000000000) (Tr.node (215331610680447889750215331) branch6547 .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) branch7341 .nil) (Tr.node (0) branch5164
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) branch7581 .nil)
    (Tr.node (0) branch5288 .nil)) (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil)
    (Tr.node (0) branch4779 branch8728))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8730 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2207253014345363100211610823) (Tr.node (0) (Tr.node
    (1017160336356764928193499625) branch8522 branch8719) (Tr.node (0) branch8306 branch8721))
    (Tr.node (0) (Tr.node (1236123769018505860611123771) branch8525 branch8723) (Tr.node (0)
    branch8309 branch8527))) (Tr.node (0) (Tr.node (-1426400401439447901269755085) (Tr.node
    (1179911040622389306599832918) branch8528 branch8725) (Tr.node (0) branch7938 branch8122))
    (Tr.node (0) (Tr.node (0) branch8312 branch8727) (Tr.node (0) branch8729 branch8126))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `759170538133952768099109564`. -/
def branch8731 : Tr ℤ :=
  (Tr.node (759170538133952768099109564) (Tr.node (-434027777777777777777777779) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) branch8532 .nil) (Tr.node (0) branch6552 .nil))
    (Tr.node (0) (Tr.node (-327868852459016393442622950) branch7542 .nil) (Tr.node (0) branch5370
    .nil))) (Tr.node (0) (Tr.node (360082304526748971193415638) (Tr.node
    (210437710437710437710437710) branch7513 .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0)
    (Tr.node (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8732 : Tr ℤ :=
  (Tr.node (0) (Tr.node (685307017543859649122807018) (Tr.node (-325520833333333333333333333)
    (Tr.node (0) branch4764 .nil) (Tr.node (0) branch6166 .nil)) (Tr.node (0) (Tr.node
    (-274725274725274725274725275) .nil .nil) (Tr.node (0) branch5171 .nil))) (Tr.node (0)
    (Tr.node (-383863763260748185371300949) (Tr.node (269396551724137931034482758) branch5760
    .nil) (Tr.node (0) branch4914 .nil)) (Tr.node (0) (Tr.node (337837837837837837837837837)
    branch5157 .nil) (Tr.node (0) branch4582 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8733 : Tr ℤ :=
  (Tr.node (0) (Tr.node (109217999126256006989951944) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8734 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-565843621399176954732510289) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) branch8319 .nil) .nil) (Tr.node (0) (Tr.node
    (-349895031490552834149755073) branch6583 .nil) .nil)) (Tr.node (0) (Tr.node
    (-441250630358043368633383763) (Tr.node (222419928825622775800711743) branch7753 .nil)
    (Tr.node (0) branch5754 .nil)) (Tr.node (0) (Tr.node (-229779411764705882352941176)
    branch5921 .nil) (Tr.node (0) branch4536 branch8733))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8735 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-94696969696969696969696969) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8736 : Tr ℤ :=
  (Tr.node (0) (Tr.node (488281250000000000000000002) (Tr.node (0) (Tr.node
    (219876868953386103781882145) branch7676 .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch7158 .nil) (Tr.node (0) branch5175 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (228937728937728937728937728) branch7757 .nil) (Tr.node
    (0) branch5195 .nil)) (Tr.node (0) (Tr.node (307881773399014778325123153) .nil .nil) (Tr.node
    (0) branch4586 branch8735))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8737 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-120048019207683073229291716) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8738 : Tr ℤ :=
  (Tr.node (0) (Tr.node (537367724867724867724867725) (Tr.node (303819444444444444444444445)
    (Tr.node (0) branch8134 .nil) .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    branch7163 .nil) (Tr.node (0) branch5178 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-311526479750778816199376947) branch7760 .nil) (Tr.node (0) branch5568 .nil)) (Tr.node (0)
    (Tr.node (-260416666666666666666666667) branch6213 .nil) (Tr.node (0) branch4528
    branch8737))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8739 : Tr ℤ :=
  (Tr.node (0) (Tr.node (88652482269503546099290780) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `894081912600431118949637472`. -/
def branch8740 : Tr ℤ :=
  (Tr.node (894081912600431118949637472) (Tr.node (-685307017543859649122807018) (Tr.node
    (-416204217536071032186459489) (Tr.node (194704049844236760124610591) branch7676 .nil)
    (Tr.node (0) branch6170 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0)
    (Tr.node (-452196382428940568475452197) (Tr.node (289351851851851851851851851) branch7762
    .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch6159 .nil) (Tr.node (0)
    .nil branch8739))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8741 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1506649224910349715032063349) (Tr.node (-2259500615313189175501502819)
    (Tr.node (-881834215167548500881834217) branch8731 branch8534) (Tr.node (0) branch8317
    branch8536)) (Tr.node (0) (Tr.node (0) branch8538 branch8732) (Tr.node (0) branch8734
    branch8541))) (Tr.node (0) (Tr.node (-1112810959730945891793932202) (Tr.node
    (1148801077448523268956705495) branch8542 branch8736) (Tr.node (0) branch8322 branch8545))
    (Tr.node (0) (Tr.node (-865826015920747841714353369) branch7950 branch8738) (Tr.node (0)
    branch8740 branch8548))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719934964726631393298059967`. -/
def branch8742 : Tr ℤ :=
  (Tr.node (719934964726631393298059967) (Tr.node (-453795379537953795379537955) (Tr.node
    (347222222222222222222222222) (Tr.node (-192901234567901234567901234) branch7768 .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) branch5903 .nil) (Tr.node (0) branch5572
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) branch7954 .nil)
    (Tr.node (0) branch5970 .nil)) (Tr.node (0) (Tr.node (245098039215686274509803922) branch6975
    .nil) (Tr.node (0) branch4987 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8743 : Tr ℤ :=
  (Tr.node (0) (Tr.node (620039682539682539682539684) (Tr.node (-421822272215973003374578178)
    .nil (Tr.node (0) branch6174 .nil)) (Tr.node (0) (Tr.node (-267665952890792291220556745) .nil
    .nil) (Tr.node (0) branch5182 .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778)
    (Tr.node (-301750150875075437537718768) branch4759 .nil) (Tr.node (0) branch5764 .nil))
    (Tr.node (0) (Tr.node (-284090909090909090909090909) branch6765 .nil) (Tr.node (0) branch4789
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8744 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-91374269005847953216374269) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8745 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (330687830687830687830687832) (Tr.node
    (-270416441319632233639805300) branch8138 .nil) (Tr.node (0) branch6176 .nil)) (Tr.node (0)
    (Tr.node (0) branch7167 .nil) (Tr.node (0) branch5184 .nil))) (Tr.node (0) (Tr.node
    (466008771929824561403508772) .nil (Tr.node (0) branch5575 .nil)) (Tr.node (0) (Tr.node
    (-346901017576318223866790010) branch6567 .nil) (Tr.node (0) branch4597 branch8744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8746 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-119474313022700119474313022) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8747 : Tr ℤ :=
  (Tr.node (0) (Tr.node (496031746031746031746031748) (Tr.node (437062937062937062937062937)
    (Tr.node (-265816055289739500265816055) .nil .nil) (Tr.node (0) branch6178 .nil)) (Tr.node
    (0) (Tr.node (-217013888888888888888888889) branch7169 .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (-381308929561841375485302276) (Tr.node (0) branch7768 .nil) (Tr.node
    (0) branch5577 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4599 branch8746))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8748 : Tr ℤ :=
  (Tr.node (0) (Tr.node (113378684807256235827664399) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `952327615634067246970472780`. -/
def branch8749 : Tr ℤ :=
  (Tr.node (952327615634067246970472780) (Tr.node (520833333333333333333333334) (Tr.node
    (355113636363636363636363636) (Tr.node (-257069408740359897172236503) branch8329 .nil)
    (Tr.node (0) branch6367 .nil)) (Tr.node (0) (Tr.node (-217013888888888888888888888)
    branch7356 .nil) .nil)) (Tr.node (0) (Tr.node (469219219219219219219219220) (Tr.node
    (270562770562770562770562770) branch6788 .nil) .nil) (Tr.node (0) (Tr.node
    (294348508634222919937205652) branch6769 .nil) (Tr.node (0) .nil branch8748))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8750 : Tr ℤ :=
  (Tr.node (0) (Tr.node (114889705882352941176470588) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8751 : Tr ℤ :=
  (Tr.node (0) (Tr.node (600961538461538461538461539) (Tr.node (357142857142857142857142857)
    (Tr.node (-263574064312071692145492883) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch7172 .nil) (Tr.node (0) branch5190 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (286368843069873997709049255) branch7772 .nil) .nil) (Tr.node (0)
    (Tr.node (318336162988115449915110357) branch6771 .nil) (Tr.node (0) branch4764
    branch8750))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-673961541498854931690752588`. -/
def branch8752 : Tr ℤ :=
  (Tr.node (-673961541498854931690752588) (Tr.node (454695767195767195767195768) (Tr.node
    (357142857142857142857142857) (Tr.node (208855472013366750208855472) branch8336 .nil)
    (Tr.node (0) branch6373 .nil)) (Tr.node (0) (Tr.node (0) branch7359 .nil) (Tr.node (0)
    branch5389 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil
    .nil) (Tr.node (0) branch5979 .nil)) (Tr.node (0) (Tr.node (292968750000000000000000000)
    branch5891 .nil) (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8753 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-78517587939698492462311557) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8754 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-182748538011695906432748538) .nil .nil)
    (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node (230627306273062730627306273) branch7178
    .nil) .nil)) (Tr.node (0) (Tr.node (434027777777777777777777779) (Tr.node
    (-310752019888129272840273461) branch5903 .nil) .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) branch6063 .nil) (Tr.node (0) branch4606 branch8753))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8755 : Tr ℤ :=
  (Tr.node (0) (Tr.node (98386462022825659189295552) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1201326884920634920634920639`. -/
def branch8756 : Tr ℤ :=
  (Tr.node (-1201326884920634920634920639) (Tr.node (659282700421940928270042195) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) branch8338 .nil) (Tr.node (0) branch6375 .nil))
    (Tr.node (0) (Tr.node (-264643613267466478475652788) .nil .nil) (Tr.node (0) branch5192
    .nil))) (Tr.node (0) (Tr.node (-449409347714432460195172059) (Tr.node
    (-186011904761904761904761904) branch7776 .nil) (Tr.node (0) branch5770 .nil)) (Tr.node (0)
    (Tr.node (294811320754716981132075471) .nil .nil) (Tr.node (0) branch4798 branch8755))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2119318744707123657220489625`. -/
def branch8757 : Tr ℤ :=
  (Tr.node (-2119318744707123657220489625) (Tr.node (0) (Tr.node (-874536263273229778176855752)
    (Tr.node (-852682670864489046307228128) branch8742 branch8743) (Tr.node (0) branch8327
    branch8745)) (Tr.node (0) (Tr.node (1120472029189134452292347034) branch8554 branch8747)
    (Tr.node (0) branch8749 branch8557))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1293293998886104149262044001) branch8331 branch8751) (Tr.node (0) branch8334 branch8559))
    (Tr.node (0) (Tr.node (1532726667960586089241060005) branch8752 branch8754) (Tr.node (0)
    branch8756 branch8562))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8758 : Tr ℤ :=
  (Tr.node (0) (Tr.node (112612612612612612612612612) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8759 : Tr ℤ :=
  (Tr.node (0) (Tr.node (561683006535947712418300655) (Tr.node (425170068027210884353741496)
    (Tr.node (242954324586977648202137998) branch7586 .nil) (Tr.node (0) branch6187 .nil))
    (Tr.node (0) (Tr.node (224014336917562724014336917) branch7181 .nil) .nil)) (Tr.node (0)
    (Tr.node (-466666666666666666666666667) (Tr.node (-197784810126582278481012658) branch7779
    .nil) (Tr.node (0) branch5773 .nil)) (Tr.node (0) (Tr.node (-329815303430079155672823219)
    branch6779 .nil) (Tr.node (0) branch4801 branch8758))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8760 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-119703136222169020828345702) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8761 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-556379821958456973293768548) (Tr.node (-343541421279937180997251669)
    (Tr.node (-192901234567901234567901234) branch8146 .nil) (Tr.node (0) branch6190 .nil))
    (Tr.node (0) (Tr.node (275330396475770925110132158) branch7186 .nil) (Tr.node (0) branch4501
    .nil))) (Tr.node (0) (Tr.node (-455729166666666666666666667) (Tr.node
    (298685782556750298685782556) branch7783 .nil) (Tr.node (0) branch5593 .nil)) (Tr.node (0)
    (Tr.node (0) branch6782 .nil) (Tr.node (0) .nil branch8760))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8762 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-80749354005167958656330749) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8763 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) branch8347 .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-274122807017543859649122807)
    branch7367 .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node
    (408496732026143790849673204) (Tr.node (-297441998810232004759071980) branch7785 .nil) .nil)
    (Tr.node (0) (Tr.node (-297619047619047619047619047) branch6784 .nil) (Tr.node (0) branch4806
    branch8762))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8764 : Tr ℤ :=
  (Tr.node (0) (Tr.node (67640692640692640692640692) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8765 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-687210648148148148148148149) (Tr.node (-334821428571428571428571429)
    (Tr.node (198412698412698412698412698) branch8149 .nil) .nil) (Tr.node (0) (Tr.node
    (-272331154684095860566448802) .nil .nil) (Tr.node (0) branch5199 .nil))) (Tr.node (0)
    (Tr.node (-478927203065134099616858239) (Tr.node (254841997961264016309887869) branch6962
    .nil) (Tr.node (0) branch5252 .nil)) (Tr.node (0) (Tr.node (0) branch6786 .nil) (Tr.node (0)
    branch4613 branch8764))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8766 : Tr ℤ :=
  (Tr.node (0) (Tr.node (117205813408345053914674167) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8767 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-472852692478860703159768584) (Tr.node (0) (Tr.node
    (260416666666666666666666666) branch7925 .nil) (Tr.node (0) branch6194 .nil)) (Tr.node (0)
    (Tr.node (-278810408921933085501858736) branch5760 .nil) (Tr.node (0) branch5202 .nil)))
    (Tr.node (0) (Tr.node (-397169266320046216060080878) (Tr.node (-212585034013605442176870748)
    branch7573 .nil) (Tr.node (0) branch5395 .nil)) (Tr.node (0) (Tr.node
    (300480769230769230769230769) .nil .nil) (Tr.node (0) .nil branch8766))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-719053771379352774701611914`. -/
def branch8768 : Tr ℤ :=
  (Tr.node (-719053771379352774701611914) (Tr.node (-487012987012987012987012988) (Tr.node
    (381097560975609756097560975) (Tr.node (248015873015873015873015873) branch8353 .nil)
    (Tr.node (0) branch6196 .nil)) (Tr.node (0) (Tr.node (0) branch7375 .nil) (Tr.node (0)
    branch4878 .nil))) (Tr.node (0) (Tr.node (-420026881720430107526881720) (Tr.node
    (-300300300300300300300300300) .nil .nil) (Tr.node (0) branch5297 .nil)) (Tr.node (0)
    (Tr.node (270562770562770562770562770) branch6791 .nil) (Tr.node (0) branch4813
    branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8769 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2820462617757906941531969389) (Tr.node (-1054098279261689277648122990)
    (Tr.node (0) branch8565 branch8759) (Tr.node (0) branch8566 branch8567)) (Tr.node (0)
    (Tr.node (1348920062941444520391888816) branch8346 branch8761) (Tr.node (0) branch8763
    branch8148))) (Tr.node (0) (Tr.node (2181997742826063967763431936) (Tr.node
    (-780174037092105458898730741) branch8569 branch8765) (Tr.node (0) branch7790 branch8572))
    (Tr.node (0) (Tr.node (1512045415244693682724243000) branch8351 branch8767) (Tr.node (0)
    branch8768 branch8574))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5282207124542989450454893110`. -/
def branch8770 : Tr ℤ :=
  (Tr.node (5282207124542989450454893110) (Tr.node (-3715674836470983663232515504) (Tr.node
    (-3564041924924809088330106107) (Tr.node (4299528436816002911201538147) branch8586
    branch8601) (Tr.node (0) branch8613 branch8623)) (Tr.node (0) (Tr.node
    (-2894987174712466943434118734) branch8633 branch8646) (Tr.node (0) branch8661 branch8673)))
    (Tr.node (0) (Tr.node (-3434709643145653016140788248) (Tr.node
    (-2197322843708577160673871011) branch8682 branch8697) (Tr.node (0) branch8706 branch8717))
    (Tr.node (0) (Tr.node (0) branch8730 branch8741) (Tr.node (0) branch8757 branch8769))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `700477262977262977262977265`. -/
def branch8771 : Tr ℤ :=
  (Tr.node (700477262977262977262977265) (Tr.node (-461154513888888888888888889) (Tr.node
    (347222222222222222222222222) (Tr.node (0) branch8357 .nil) (Tr.node (0) branch4413 .nil))
    (Tr.node (0) (Tr.node (313283208020050125313283208) branch7379 .nil) (Tr.node (0) branch4474
    .nil))) (Tr.node (0) (Tr.node (405844155844155844155844156) (Tr.node
    (-279017857142857142857142857) branch7795 .nil) (Tr.node (0) branch5784 .nil)) (Tr.node (0)
    (Tr.node (292740046838407494145199063) .nil .nil) (Tr.node (0) branch4817 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `746693121693121693121693124`. -/
def branch8772 : Tr ℤ :=
  (Tr.node (746693121693121693121693124) (Tr.node (528381642512077294685990339) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) (Tr.node (0)
    branch5362 .nil)) (Tr.node (0) (Tr.node (318877551020408163265306122) branch5325 .nil)
    (Tr.node (0) branch5209 .nil))) (Tr.node (0) (Tr.node (-396286231884057971014492754) (Tr.node
    (0) branch7797 .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0) (Tr.node
    (250000000000000000000000000) .nil .nil) (Tr.node (0) branch4642 branch8631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8773 : Tr ℤ :=
  (Tr.node (0) (Tr.node (493421052631578947368421054) (Tr.node (307665260196905766526019692)
    (Tr.node (0) branch6512 .nil) .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424)
    branch6425 .nil) (Tr.node (0) branch5013 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch7581 .nil) (Tr.node (0) branch4560 .nil)) (Tr.node (0)
    (Tr.node (-334821428571428571428571429) branch6325 .nil) (Tr.node (0) branch4408
    branch8581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8774 : Tr ℤ :=
  (Tr.node (0) (Tr.node (88090204369274136715997181) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868331128747795414462081131`. -/
def branch8775 : Tr ℤ :=
  (Tr.node (868331128747795414462081131) (Tr.node (636990407673860911270983215) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) branch8159 .nil)
    (Tr.node (0) branch6203 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) .nil
    .nil) (Tr.node (0) branch5212 .nil))) (Tr.node (0) (Tr.node (405092592592592592592592593)
    (Tr.node (-294811320754716981132075471) branch4966 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch6569 .nil) (Tr.node (0) branch4626 branch8774))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-603505291005291005291005293`. -/
def branch8776 : Tr ℤ :=
  (Tr.node (-603505291005291005291005293) (Tr.node (-462029569892473118279569893) (Tr.node
    (-279017857142857142857142857) (Tr.node (231481481481481481481481481) branch6547 .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) branch6622 .nil) (Tr.node (0) branch5214
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) branch7800 .nil)
    (Tr.node (0) branch5244 .nil)) (Tr.node (0) (Tr.node (0) branch5449 .nil) (Tr.node (0) .nil
    branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8777 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-117041198501872659176029962) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8778 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-530478395061728395061728397) (Tr.node (-365497076023391812865497076)
    (Tr.node (211505922165820642978003384) branch8164 .nil) (Tr.node (0) branch6206 .nil))
    (Tr.node (0) (Tr.node (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-190548780487804878048780487) branch7802 .nil) (Tr.node (0) branch4415 .nil))
    (Tr.node (0) (Tr.node (-312500000000000000000000000) branch6593 .nil) (Tr.node (0) branch4629
    branch8777))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8779 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-82236842105263157894736842) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `723576467624086671705719327`. -/
def branch8780 : Tr ℤ :=
  (Tr.node (723576467624086671705719327) (Tr.node (0) (Tr.node (-384221311475409836065573770)
    (Tr.node (-177556818181818181818181818) branch8166 .nil) (Tr.node (0) branch4528 .nil))
    (Tr.node (0) (Tr.node (0) branch7196 .nil) (Tr.node (0) branch5216 .nil))) (Tr.node (0)
    (Tr.node (-405092592592592592592592593) (Tr.node (262054507337526205450733752) branch5501
    .nil) .nil) (Tr.node (0) (Tr.node (304136253041362530413625304) branch6800 .nil) (Tr.node (0)
    branch4820 branch8779))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1622365533835007806556710510`. -/
def branch8781 : Tr ℤ :=
  (Tr.node (-1622365533835007806556710510) (Tr.node (0) (Tr.node (-911584919913155706624197589)
    (Tr.node (-1305527998236331569664903002) branch8771 branch8578) (Tr.node (0) branch8157
    branch8579)) (Tr.node (0) (Tr.node (-788300849978481557428925854) branch8772 branch8773)
    (Tr.node (0) branch8775 branch8360))) (Tr.node (0) (Tr.node (1731107069157187336887060586)
    (Tr.node (-883439998806540159923618572) branch8776 branch8163) (Tr.node (0) branch8778
    branch8363)) (Tr.node (0) (Tr.node (1244968921321260502547052261) branch8780 branch8584)
    (Tr.node (0) branch8585 branch8366))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8782 : Tr ℤ :=
  (Tr.node (0) (Tr.node (424382716049382716049382717) (Tr.node (368731563421828908554572271)
    (Tr.node (-245098039215686274509803921) .nil .nil) (Tr.node (0) branch6402 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) branch7392 .nil) .nil)) (Tr.node (0) (Tr.node (0)
    (Tr.node (-198412698412698412698412698) branch7806 .nil) (Tr.node (0) branch5796 .nil))
    (Tr.node (0) (Tr.node (-294811320754716981132075471) branch6805 .nil) (Tr.node (0) branch4826
    branch8640))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8783 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-115955473098330241187384044) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-554820693709582598471487363`. -/
def branch8784 : Tr ℤ :=
  (Tr.node (-554820693709582598471487363) (Tr.node (454695767195767195767195768) (Tr.node
    (332446808510638297872340425) (Tr.node (-187687687687687687687687687) branch5209 .nil)
    (Tr.node (0) branch5869 .nil)) (Tr.node (0) (Tr.node (250501002004008016032064128) branch7204
    .nil) (Tr.node (0) branch4448 .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496)
    (Tr.node (274122807017543859649122807) branch7018 .nil) (Tr.node (0) branch5799 .nil))
    (Tr.node (0) (Tr.node (290247678018575851393188855) .nil .nil) (Tr.node (0) .nil
    branch8783))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8785 : Tr ℤ :=
  (Tr.node (0) (Tr.node (679347826086956521739130437) (Tr.node (324074074074074074074074075)
    (Tr.node (-173611111111111111111111111) branch7196 .nil) (Tr.node (0) branch6011 .nil))
    (Tr.node (0) (Tr.node (228102189781021897810218978) .nil .nil) (Tr.node (0) branch5029
    .nil))) (Tr.node (0) (Tr.node (347222222222222222222222223) (Tr.node
    (289351851851851851851851851) branch6547 .nil) (Tr.node (0) branch5417 .nil)) (Tr.node (0)
    (Tr.node (0) branch5157 .nil) (Tr.node (0) branch4423 branch8590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `995953937130407718643012765`. -/
def branch8786 : Tr ℤ :=
  (Tr.node (995953937130407718643012765) (Tr.node (635162601626016260162601626) (Tr.node
    (407166123778501628664495114) .nil (Tr.node (0) branch6217 .nil)) (Tr.node (0) (Tr.node
    (228658536585365853658536585) branch7206 .nil) (Tr.node (0) branch5221 .nil))) (Tr.node (0)
    (Tr.node (-439257028112449799196787149) (Tr.node (0) branch7167 .nil) (Tr.node (0) branch4867
    .nil)) (Tr.node (0) (Tr.node (-318877551020408163265306122) branch6604 .nil) (Tr.node (0)
    branch4478 branch8592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8787 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-72087658592848904267589388) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-624315818281335522714833060`. -/
def branch8788 : Tr ℤ :=
  (Tr.node (-624315818281335522714833060) (Tr.node (0) (Tr.node (-375000000000000000000000000)
    (Tr.node (-173611111111111111111111111) branch5120 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch5223
    .nil))) (Tr.node (0) (Tr.node (-392025089605734767025089606) (Tr.node
    (-204248366013071895424836601) branch7811 .nil) (Tr.node (0) branch5801 .nil)) (Tr.node (0)
    (Tr.node (0) branch6810 .nil) (Tr.node (0) branch4532 branch8787))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8789 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-520833333333333333333333334) (Tr.node (-372023809523809523809523809)
    (Tr.node (248015873015873015873015873) branch7561 .nil) (Tr.node (0) branch6014 .nil))
    (Tr.node (0) (Tr.node (-270953757225433526011560693) branch7016 .nil) .nil)) (Tr.node (0)
    (Tr.node (-372023809523809523809523811) (Tr.node (228519195612431444241316270) .nil .nil)
    (Tr.node (0) branch4968 .nil)) (Tr.node (0) (Tr.node (-248015873015873015873015873)
    branch6606 .nil) (Tr.node (0) branch4638 branch8595))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8790 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-117260787992495309568480300) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868298708372237784002489889`. -/
def branch8791 : Tr ℤ :=
  (Tr.node (868298708372237784002489889) (Tr.node (0) (Tr.node (-400641025641025641025641026)
    (Tr.node (-255102040816326530612244897) branch7925 .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) branch7209 .nil) (Tr.node (0) branch5226 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-293427230046948356807511737) branch6593 .nil) (Tr.node (0) branch5221
    .nil)) (Tr.node (0) (Tr.node (-314597315436241610738255034) branch5265 .nil) (Tr.node (0)
    branch4640 branch8790))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8792 : Tr ℤ :=
  (Tr.node (0) (Tr.node (593734968734968734968734970) (Tr.node (328453453453453453453453455)
    (Tr.node (-268240343347639484978540772) branch7997 .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) branch7021 .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (454059829059829059829059830) (Tr.node (258799171842650103519668737) branch7595
    .nil) (Tr.node (0) branch5425 .nil)) (Tr.node (0) (Tr.node (298566878980891719745222930)
    branch6407 .nil) (Tr.node (0) .nil branch8597))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8793 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1499250536246809009628522459) (Tr.node (1565900603557899073728495484)
    (Tr.node (-859788359788359788359788362) branch8782 branch8588) (Tr.node (0) branch8589
    branch8173)) (Tr.node (0) (Tr.node (0) branch8784 branch8785) (Tr.node (0) branch8786
    branch8594))) (Tr.node (0) (Tr.node (-957287943978404861399825097) (Tr.node (0) branch8788
    branch8789) (Tr.node (0) branch8791 branch8177)) (Tr.node (0) (Tr.node
    (1415449774628972623960092634) branch8179 branch8792) (Tr.node (0) branch8600 branch8376))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-574766943814562862181909803`. -/
def branch8794 : Tr ℤ :=
  (Tr.node (-574766943814562862181909803) (Tr.node (-520833333333333333333333333) (Tr.node
    (-367647058823529411764705883) (Tr.node (237191650853889943074003795) .nil .nil) (Tr.node (0)
    branch6413 .nil)) (Tr.node (0) (Tr.node (244618395303326810176125244) branch7404 .nil)
    (Tr.node (0) branch5278 .nil))) (Tr.node (0) (Tr.node (408496732026143790849673203) (Tr.node
    (0) branch7817 .nil) (Tr.node (0) branch5811 .nil)) (Tr.node (0) (Tr.node
    (-293887147335423197492163009) .nil .nil) (Tr.node (0) .nil branch8744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8795 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-516141141141141141141141143) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) (Tr.node (0) branch6225 .nil)) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch6897 .nil) (Tr.node (0) branch5020 .nil))) (Tr.node (0)
    (Tr.node (-416666666666666666666666667) (Tr.node (0) branch7819 .nil) (Tr.node (0) branch5501
    .nil)) (Tr.node (0) (Tr.node (-309405940594059405940594059) branch6817 .nil) (Tr.node (0)
    branch4438 branch8644))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8796 : Tr ℤ :=
  (Tr.node (0) (Tr.node (107665805340223944875107665) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-734826516076516076516076518`. -/
def branch8797 : Tr ℤ :=
  (Tr.node (-734826516076516076516076518) (Tr.node (-556229773462783171521035600) (Tr.node
    (-405844155844155844155844156) (Tr.node (-198412698412698412698412698) branch8186 .nil)
    (Tr.node (0) branch6229 .nil)) (Tr.node (0) (Tr.node (0) branch7219 .nil) (Tr.node (0)
    branch5234 .nil))) (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node
    (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5626 .nil)) (Tr.node (0) (Tr.node
    (277366863905325443786982249) branch6614 .nil) (Tr.node (0) branch4651 branch8796))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8798 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-115420129270544783010156971) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `787999799075748442837050434`. -/
def branch8799 : Tr ℤ :=
  (Tr.node (787999799075748442837050434) (Tr.node (-465785907859078590785907860) (Tr.node (0)
    (Tr.node (205254515599343185550082101) branch8267 .nil) (Tr.node (0) branch5157 .nil))
    (Tr.node (0) (Tr.node (288018433179723502304147465) branch7410 .nil) (Tr.node (0) branch5236
    .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) (Tr.node
    (211505922165820642978003384) branch7825 .nil) (Tr.node (0) branch5816 .nil)) (Tr.node (0)
    (Tr.node (271739130434782608695652174) .nil .nil) (Tr.node (0) branch4842 branch8798))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8800 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-73099415204678362573099415) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8801 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-398936170212765957446808510) (Tr.node
    (144675925925925925925925925) branch7077 .nil) .nil) (Tr.node (0) (Tr.node
    (-344352617079889807162534435) branch7221 .nil) (Tr.node (0) branch5239 .nil))) (Tr.node (0)
    (Tr.node (-426413255360623781676413256) (Tr.node (243664717348927875243664717) branch5921
    .nil) .nil) (Tr.node (0) (Tr.node (313283208020050125313283208) branch6618 .nil) (Tr.node (0)
    branch4654 branch8800))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8802 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-116279069767441860465116279) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `776898844333054859370648845`. -/
def branch8803 : Tr ℤ :=
  (Tr.node (776898844333054859370648845) (Tr.node (-498188405797101449275362321) (Tr.node
    (367647058823529411764705883) (Tr.node (231910946196660482374768089) branch8193 .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) branch7223 .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 .nil)) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch6824 .nil) (Tr.node (0) branch4492 branch8802))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8804 : Tr ℤ :=
  (Tr.node (0) (Tr.node (639619883040935672514619883) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) branch8195 .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch6606 .nil) .nil)) (Tr.node (0) (Tr.node
    (-447341513292433537832310839) (Tr.node (223613595706618962432915921) branch7607 .nil)
    (Tr.node (0) branch5630 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6622
    .nil) (Tr.node (0) .nil branch8611))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2141686087889319388392453558`. -/
def branch8805 : Tr ℤ :=
  (Tr.node (-2141686087889319388392453558) (Tr.node (2231206950442383658038121302) (Tr.node
    (1488058801017232833649270064) (Tr.node (1170634920634920634920634921) branch8794 branch8603)
    (Tr.node (0) branch8795 branch8605)) (Tr.node (0) (Tr.node (1084327770183033340928077776)
    branch8606 branch8607) (Tr.node (0) branch8797 branch8382))) (Tr.node (0) (Tr.node
    (1881963708109064384002202941) (Tr.node (1144156160603529024581656164) branch8799 branch8609)
    (Tr.node (0) branch8801 branch8385)) (Tr.node (0) (Tr.node (-1001840060011805164159734798)
    branch8803 branch8610) (Tr.node (0) branch8804 branch8387))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8806 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-78914141414141414141414141) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-593611761644548529794431435`. -/
def branch8807 : Tr ℤ :=
  (Tr.node (-593611761644548529794431435) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) branch8389 .nil) (Tr.node (0) branch6243 .nil)) (Tr.node (0)
    (Tr.node (299760191846522781774580335) branch7416 .nil) (Tr.node (0) branch5244 .nil)))
    (Tr.node (0) (Tr.node (-385802469135802469135802470) (Tr.node (-280898876404494382022471910)
    branch7061 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6618 .nil) (Tr.node (0) branch4851
    branch8806))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-636849647266313932980599650`. -/
def branch8808 : Tr ℤ :=
  (Tr.node (-636849647266313932980599650) (Tr.node (481442577030812324929971990) (Tr.node
    (328947368421052631578947369) (Tr.node (-253549695740365111561866125) branch8198 .nil)
    (Tr.node (0) branch6233 .nil)) (Tr.node (0) (Tr.node (-223214285714285714285714285)
    branch7228 .nil) (Tr.node (0) branch5246 .nil))) (Tr.node (0) (Tr.node
    (450937950937950937950937951) (Tr.node (281531531531531531531531531) branch7830 .nil)
    (Tr.node (0) branch5636 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6831
    .nil) (Tr.node (0) .nil branch8629))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8809 : Tr ℤ :=
  (Tr.node (0) (Tr.node (96674400618716163959783449) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8810 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-482253086419753086419753087) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) branch8395 .nil) (Tr.node (0) branch5536 .nil))
    (Tr.node (0) (Tr.node (316455696202531645569620253) branch7230 .nil) .nil)) (Tr.node (0)
    (Tr.node (-402854511970534069981583794) (Tr.node (-178062678062678062678062678) branch7832
    .nil) (Tr.node (0) branch4813 .nil)) (Tr.node (0) (Tr.node (264830508474576271186440678)
    branch6833 .nil) (Tr.node (0) branch4854 branch8809))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8811 : Tr ℤ :=
  (Tr.node (0) (Tr.node (637755102040816326530612245) (Tr.node (315656565656565656565656566)
    (Tr.node (0) branch6833 .nil) (Tr.node (0) branch6037 .nil)) (Tr.node (0) (Tr.node (0)
    branch7040 .nil) .nil)) (Tr.node (0) (Tr.node (444932998324958123953098828) (Tr.node
    (297619047619047619047619047) .nil .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node
    (281531531531531531531531532) branch6626 .nil) (Tr.node (0) .nil branch8616))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `891479276895943562610229280`. -/
def branch8812 : Tr ℤ :=
  (Tr.node (891479276895943562610229280) (Tr.node (655864197530864197530864198) (Tr.node
    (-409388646288209606986899564) .nil (Tr.node (0) branch6237 .nil)) (Tr.node (0) (Tr.node
    (218531468531468531468531469) branch7232 .nil) (Tr.node (0) branch5249 .nil))) (Tr.node (0)
    (Tr.node (-441919191919191919191919192) (Tr.node (-234962406015037593984962406) branch6367
    .nil) .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch5856 .nil) (Tr.node
    (0) branch4662 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8813 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-115633672525439407955596669) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-834986772486772486772486775`. -/
def branch8814 : Tr ℤ :=
  (Tr.node (-834986772486772486772486775) (Tr.node (-473484848484848484848484849) (Tr.node
    (343406593406593406593406593) (Tr.node (216262975778546712802768166) branch7635 .nil)
    (Tr.node (0) branch6240 .nil)) (Tr.node (0) (Tr.node (0) branch7424 .nil) (Tr.node (0)
    branch5066 .nil))) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-283446712018140589569160997) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-299520766773162939297124601) branch6838 .nil) (Tr.node (0) branch4651 branch8813))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8815 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (359195402298850574712643678) (Tr.node
    (-182215743440233236151603498) branch8018 .nil) .nil) (Tr.node (0) (Tr.node
    (260416666666666666666666667) branch7044 .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0)
    (Tr.node (-374455337690631808278867104) (Tr.node (-305623471882640586797066014) branch5880
    .nil) .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch6629 .nil) (Tr.node
    (0) branch4452 branch8618))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8816 : Tr ℤ :=
  (Tr.node (0) (Tr.node (102627257799671592775041050) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `923520923520923520923520926`. -/
def branch8817 : Tr ℤ :=
  (Tr.node (923520923520923520923520926) (Tr.node (-545634920634920634920634922) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) branch8201 .nil) (Tr.node (0) branch5244 .nil))
    (Tr.node (0) (Tr.node (-259695290858725761772853186) branch7234 .nil) (Tr.node (0) branch5252
    .nil))) (Tr.node (0) (Tr.node (375859106529209621993127148) (Tr.node
    (-200320512820512820512820512) branch7618 .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4664 branch8816))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8818 : Tr ℤ :=
  (Tr.node (0) (Tr.node (87351502445842068483577917) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `755759479717813051146384481`. -/
def branch8819 : Tr ℤ :=
  (Tr.node (755759479717813051146384481) (Tr.node (-591856060606060606060606060) (Tr.node
    (372023809523809523809523810) (Tr.node (0) branch8204 .nil) (Tr.node (0) branch6243 .nil))
    (Tr.node (0) (Tr.node (313283208020050125313283208) .nil .nil) (Tr.node (0) branch5254
    .nil))) (Tr.node (0) (Tr.node (440140845070422535211267606) (Tr.node
    (-288683602771362586605080831) branch6159 .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4666 branch8818))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-702711640211640211640211643`. -/
def branch8820 : Tr ℤ :=
  (Tr.node (-702711640211640211640211643) (Tr.node (0) (Tr.node (363372093023255813953488372)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) branch6046 .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7622 .nil) (Tr.node (0) branch5642
    .nil)) (Tr.node (0) (Tr.node (-324394463667820069204152249) branch6597 .nil) (Tr.node (0)
    branch4668 branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8821 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2747937032305361726165455288) (Tr.node (-824125372837047659778110198)
    (Tr.node (-1364019314780005569479253694) branch8807 branch8615) (Tr.node (0) branch8808
    branch8394)) (Tr.node (0) (Tr.node (-859579278282285801082793566) branch8810 branch8811)
    (Tr.node (0) branch8812 branch8398))) (Tr.node (0) (Tr.node (-1245386539443191886285705595)
    (Tr.node (-756768815979342295131768818) branch8814 branch8815) (Tr.node (0) branch8817
    branch8402)) (Tr.node (0) (Tr.node (0) branch8819 branch8621) (Tr.node (0) branch8820
    branch8023))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8822 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-114942528735632183908045977) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8823 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-449346405228758169934640524) (Tr.node (0) (Tr.node
    (-244379276637341153470185728) branch8407 .nil) (Tr.node (0) branch6441 .nil)) (Tr.node (0)
    (Tr.node (-325945241199478487614080834) branch5477 .nil) (Tr.node (0) branch5252 .nil)))
    (Tr.node (0) (Tr.node (-380765883376849434290687555) (Tr.node (209380234505862646566164154)
    .nil .nil) (Tr.node (0) branch4623 .nil)) (Tr.node (0) (Tr.node
    (-211148648648648648648648649) .nil .nil) (Tr.node (0) branch4865 branch8822))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8824 : Tr ℤ :=
  (Tr.node (0) (Tr.node (87473757872638208537438768) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-712980367585630743525480370`. -/
def branch8825 : Tr ℤ :=
  (Tr.node (-712980367585630743525480370) (Tr.node (0) (Tr.node (325520833333333333333333333)
    (Tr.node (189107413010590015128593040) branch8208 .nil) (Tr.node (0) branch6247 .nil))
    (Tr.node (0) (Tr.node (-340136054421768707482993197) branch7240 .nil) (Tr.node (0) branch5259
    .nil))) (Tr.node (0) (Tr.node (392025089605734767025089606) (Tr.node
    (-231481481481481481481481481) branch7843 .nil) .nil) (Tr.node (0) (Tr.node
    (308641975308641975308641975) branch6217 .nil) (Tr.node (0) .nil branch8824))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8826 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-87904360056258790436005625) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-539825539825539825539825542`. -/
def branch8827 : Tr ℤ :=
  (Tr.node (-539825539825539825539825542) (Tr.node (542534722222222222222222223) (Tr.node
    (-378787878787878787878787879) (Tr.node (-248262164846077457795431976) branch8410 .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) branch6784 .nil) (Tr.node (0) branch5261
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) branch6949 .nil)
    (Tr.node (0) branch5837 .nil)) (Tr.node (0) (Tr.node (289351851851851851851851852) branch6848
    .nil) (Tr.node (0) branch4867 branch8826))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8828 : Tr ℤ :=
  (Tr.node (0) (Tr.node (667735042735042735042735043) (Tr.node (-338360402165506573859242073)
    (Tr.node (0) branch8025 .nil) .nil) (Tr.node (0) (Tr.node (262605042016806722689075630)
    branch7053 .nil) (Tr.node (0) branch4977 .nil))) (Tr.node (0) (Tr.node
    (419061302681992337164750958) (Tr.node (-306748466257668711656441717) branch6900 .nil)
    (Tr.node (0) branch5646 .nil)) (Tr.node (0) (Tr.node (-277777777777777777777777777)
    branch6273 .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8829 : Tr ℤ :=
  (Tr.node (0) (Tr.node (114468864468864468864468864) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8830 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553542673107890499194847021) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) branch8211 .nil) (Tr.node (0) branch6251 .nil))
    (Tr.node (0) (Tr.node (0) branch7244 .nil) .nil)) (Tr.node (0) (Tr.node
    (400641025641025641025641026) (Tr.node (221238938053097345132743362) branch7629 .nil)
    (Tr.node (0) branch5648 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6637
    .nil) (Tr.node (0) branch4672 branch8829))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8831 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-603563103563103563103563105) (Tr.node (-347222222222222222222222222)
    (Tr.node (-274423710208562019758507135) branch6367 .nil) (Tr.node (0) branch5839 .nil))
    (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (306372549019607843137254901) .nil .nil) (Tr.node (0) branch5454 .nil))
    (Tr.node (0) (Tr.node (0) branch6445 .nil) (Tr.node (0) branch4467 branch8413))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8832 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-117096018735362997658079625) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-658809979930669585841999638`. -/
def branch8833 : Tr ℤ :=
  (Tr.node (-658809979930669585841999638) (Tr.node (-532945736434108527131782947) (Tr.node
    (347222222222222222222222222) (Tr.node (-254323499491353001017293997) branch6547 .nil)
    (Tr.node (0) branch6254 .nil)) (Tr.node (0) (Tr.node (0) branch6897 .nil) (Tr.node (0)
    branch4732 .nil))) (Tr.node (0) (Tr.node (454876273653566229985443960) (Tr.node
    (270562770562770562770562770) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node
    (260416666666666666666666667) branch6639 .nil) (Tr.node (0) branch4677 branch8832))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8834 : Tr ℤ :=
  (Tr.node (0) (Tr.node (101626016260162601626016260) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `811622958362088796871405570`. -/
def branch8835 : Tr ℤ :=
  (Tr.node (811622958362088796871405570) (Tr.node (454695767195767195767195768) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch6256 .nil)) (Tr.node (0) (Tr.node (-336473755047106325706594885) branch5695 .nil)
    (Tr.node (0) branch5265 .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) (Tr.node
    (0) branch6817 .nil) (Tr.node (0) branch5844 .nil)) (Tr.node (0) (Tr.node
    (-304878048780487804878048780) branch6470 .nil) (Tr.node (0) branch4874 branch8834))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8836 : Tr ℤ :=
  (Tr.node (0) (Tr.node (421626984126984126984126985) (Tr.node (324074074074074074074074075)
    (Tr.node (-267379679144385026737967914) branch7298 .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) (Tr.node (0) branch5066 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (270562770562770562770562770) branch7635 .nil) .nil) (Tr.node (0)
    (Tr.node (-340290381125226860254083485) branch6450 .nil) (Tr.node (0) branch4471
    branch8631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-689903308741336910350994861`. -/
def branch8837 : Tr ℤ :=
  (Tr.node (-689903308741336910350994861) (Tr.node (-675154320987654320987654321) (Tr.node
    (385802469135802469135802469) (Tr.node (193798449612403100775193798) branch8216 .nil) .nil)
    (Tr.node (0) (Tr.node (-263713080168776371308016878) .nil .nil) (Tr.node (0) branch5068
    .nil))) (Tr.node (0) (Tr.node (-445973496432212028542303772) (Tr.node
    (-224014336917562724014336917) branch7637 .nil) (Tr.node (0) branch5653 .nil)) (Tr.node (0)
    (Tr.node (0) branch6642 .nil) (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8838 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1621143101049127459100911833) (Tr.node (1502954534597476154404528475)
    (Tr.node (-736174099269337364575459816) branch8823 branch8625) (Tr.node (0) branch8825
    branch8627)) (Tr.node (0) (Tr.node (1247265364589925993434765368) branch8827 branch8828)
    (Tr.node (0) branch8830 branch8831))) (Tr.node (0) (Tr.node (1897348395147628911592901265)
    (Tr.node (1136092624579466684729842628) branch8415 branch8630) (Tr.node (0) branch8833
    branch8417)) (Tr.node (0) (Tr.node (1360976390101938347552382644) branch8835 branch8836)
    (Tr.node (0) branch8837 branch8420))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8839 : Tr ℤ :=
  (Tr.node (0) (Tr.node (109170305676855895196506550) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-588785649761259517357078336`. -/
def branch8840 : Tr ℤ :=
  (Tr.node (-588785649761259517357078336) (Tr.node (424382716049382716049382717) (Tr.node
    (-369822485207100591715976331) (Tr.node (0) branch8422 .nil) (Tr.node (0) branch6453 .nil))
    (Tr.node (0) (Tr.node (0) branch7440 .nil) (Tr.node (0) branch5269 .nil))) (Tr.node (0)
    (Tr.node (-408496732026143790849673202) (Tr.node (245098039215686274509803921) .nil .nil)
    (Tr.node (0) branch5392 .nil)) (Tr.node (0) (Tr.node (-295275590551181102362204725)
    branch6859 .nil) (Tr.node (0) branch4878 branch8839))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8841 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) branch8221 .nil)
    (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947368) branch7250
    .nil) (Tr.node (0) branch5271 .nil))) (Tr.node (0) (Tr.node (394144144144144144144144145)
    (Tr.node (-181159420289855072463768115) branch6233 .nil) (Tr.node (0) branch5658 .nil))
    (Tr.node (0) (Tr.node (-310945273631840796019900497) .nil .nil) (Tr.node (0) .nil
    branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8842 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-548245614035087719298245615) (Tr.node (365497076023391812865497076)
    (Tr.node (221631205673758865248226950) branch8038 .nil) (Tr.node (0) branch6063 .nil))
    (Tr.node (0) (Tr.node (-274524158125915080527086383) branch7065 .nil) .nil)) (Tr.node (0)
    (Tr.node (434027777777777777777777778) (Tr.node (-217013888888888888888888888) branch5880
    .nil) (Tr.node (0) branch4651 .nil)) (Tr.node (0) (Tr.node (294811320754716981132075471)
    branch6650 .nil) (Tr.node (0) branch4478 branch8636))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `919725529100529100529100530`. -/
def branch8843 : Tr ℤ :=
  (Tr.node (919725529100529100529100530) (Tr.node (-564449917898193760262725781) (Tr.node
    (339673913043478260869565217) (Tr.node (235404896421845574387947269) branch6524 .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) branch6817 .nil) (Tr.node (0) branch5275
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) branch6949 .nil)
    (Tr.node (0) branch5660 .nil)) (Tr.node (0) (Tr.node (-319420783645655877342419080)
    branch5449 .nil) (Tr.node (0) branch4686 branch8638))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8844 : Tr ℤ :=
  (Tr.node (0) (Tr.node (112309074573225516621743036) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8845 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-471536351165980795610425242) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) branch8428 .nil) (Tr.node (0) branch6263 .nil))
    (Tr.node (0) (Tr.node (-331125827814569536423841059) branch7446 .nil) .nil)) (Tr.node (0)
    (Tr.node (-393081761006289308176100630) (Tr.node (-192901234567901234567901234) branch6367
    .nil) (Tr.node (0) branch5682 .nil)) (Tr.node (0) (Tr.node (284090909090909090909090909)
    branch6176 .nil) (Tr.node (0) branch4560 branch8844))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8846 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539683) (Tr.node (319809941520467836257309942)
    (Tr.node (230627306273062730627306273) branch8042 .nil) (Tr.node (0) branch6065 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch5076 .nil))) (Tr.node (0) (Tr.node
    (431910569105691056910569105) .nil (Tr.node (0) branch5663 .nil)) (Tr.node (0) (Tr.node
    (-333037300177619893428063943) branch5422 .nil) (Tr.node (0) branch4482 branch8640))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8847 : Tr ℤ :=
  (Tr.node (0) (Tr.node (112410071942446043165467625) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `824859457671957671957671960`. -/
def branch8848 : Tr ℤ :=
  (Tr.node (824859457671957671957671960) (Tr.node (-504772393538913362701908958) (Tr.node
    (-388198757763975155279503106) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) branch6610 .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-394570707070707070707070707) (Tr.node
    (-288350634371395617070357554) branch7857 .nil) (Tr.node (0) branch5856 .nil)) (Tr.node (0)
    (Tr.node (267857142857142857142857143) branch6425 .nil) (Tr.node (0) .nil branch8847))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `949349647266313932980599652`. -/
def branch8849 : Tr ℤ :=
  (Tr.node (949349647266313932980599652) (Tr.node (446428571428571428571428573) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch6070 .nil)) (Tr.node (0) (Tr.node (242248062015503875968992248) branch5869 .nil) .nil))
    (Tr.node (0) (Tr.node (-451496388028895768833849330) (Tr.node (0) branch7653 .nil) (Tr.node
    (0) branch5667 .nil)) (Tr.node (0) (Tr.node (269396551724137931034482759) branch6656 .nil)
    (Tr.node (0) branch4691 branch8644))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8850 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1325020737906357038099279676) (Tr.node (-903831487776063531285446505)
    (Tr.node (986805845632600018564930849) branch8840 branch8635) (Tr.node (0) branch8841
    branch8425)) (Tr.node (0) (Tr.node (0) branch8426 branch8842) (Tr.node (0) branch8843
    branch8041))) (Tr.node (0) (Tr.node (0) (Tr.node (1168045983013088276246170985) branch8845
    branch8846) (Tr.node (0) branch8226 branch8431)) (Tr.node (0) (Tr.node
    (-853457072836165729689862606) branch8848 branch8643) (Tr.node (0) branch8849 branch8436))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8851 : Tr ℤ :=
  (Tr.node (0) (Tr.node (86266390614216701173222912) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-579365079365079365079365081`. -/
def branch8852 : Tr ℤ :=
  (Tr.node (-579365079365079365079365081) (Tr.node (523915187376725838264299803) (Tr.node
    (-274122807017543859649122807) (Tr.node (183553597650513950073421439) branch8438 .nil)
    (Tr.node (0) branch6466 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil
    .nil) (Tr.node (0) branch5474 .nil))) (Tr.node (0) (Tr.node (-382764654418197725284339458)
    (Tr.node (-279955207166853303471444568) branch6817 .nil) (Tr.node (0) branch5859 .nil))
    (Tr.node (0) (Tr.node (0) branch6869 .nil) (Tr.node (0) branch4891 branch8851))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8853 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-116767865483418963101354507) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `747721928277483833039388597`. -/
def branch8854 : Tr ℤ :=
  (Tr.node (747721928277483833039388597) (Tr.node (-518476621417797888386123681) (Tr.node
    (-393081761006289308176100629) (Tr.node (-182748538011695906432748538) branch7811 .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) branch7259 .nil) (Tr.node (0) branch5285
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) branch7561 .nil)
    .nil) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6871 .nil) (Tr.node (0)
    branch4696 branch8853))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8855 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-115901715345387111729253592) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-853725749559082892416225751`. -/
def branch8856 : Tr ℤ :=
  (Tr.node (-853725749559082892416225751) (Tr.node (-483473980309423347398030944) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) branch8441 .nil) (Tr.node (0) branch6267 .nil))
    (Tr.node (0) (Tr.node (277777777777777777777777777) branch6383 .nil) .nil)) (Tr.node (0)
    (Tr.node (-399543378995433789954337899) (Tr.node (-186011904761904761904761904) branch7864
    .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) (Tr.node (279017857142857142857142857) .nil
    .nil) (Tr.node (0) branch4438 branch8855))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-744369717584003298289012576`. -/
def branch8857 : Tr ℤ :=
  (Tr.node (-744369717584003298289012576) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (192604006163328197226502311) .nil .nil) (Tr.node (0) branch6270 .nil)) (Tr.node (0)
    (Tr.node (252016129032258064516129032) branch6998 .nil) (Tr.node (0) branch5288 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (-263713080168776371308016877) branch6665 .nil) (Tr.node (0) branch4415
    branch8652))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8858 : Tr ℤ :=
  (Tr.node (0) (Tr.node (100969305331179321486268174) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-618979785646452313118979786`. -/
def branch8859 : Tr ℤ :=
  (Tr.node (-618979785646452313118979786) (Tr.node (424382716049382716049382717) (Tr.node
    (-374251497005988023952095808) (Tr.node (-246791707798617966436327739) branch8445 .nil)
    (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (247524752475247524752475247) branch5880
    .nil) .nil)) (Tr.node (0) (Tr.node (-361689814814814814814814815) (Tr.node
    (-282485875706214689265536723) branch7867 .nil) (Tr.node (0) branch5867 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch6875 .nil) (Tr.node (0) .nil branch8858))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8860 : Tr ℤ :=
  (Tr.node (0) (Tr.node (645661157024793388429752067) (Tr.node (-429061784897025171624713959)
    (Tr.node (144675925925925925925925925) branch7776 .nil) (Tr.node (0) branch6079 .nil))
    (Tr.node (0) (Tr.node (254065040650406504065040650) .nil .nil) (Tr.node (0) branch4730
    .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523811) (Tr.node (0) branch6932 .nil)
    (Tr.node (0) branch5672 .nil)) (Tr.node (0) (Tr.node (0) branch5436 .nil) (Tr.node (0)
    branch4701 branch8655))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `891116680590364800891116682`. -/
def branch8861 : Tr ℤ :=
  (Tr.node (891116680590364800891116682) (Tr.node (502558479532163742690058480) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) (Tr.node (0) branch6273 .nil)) (Tr.node
    (0) (Tr.node (239158163265306122448979592) branch6547 .nil) (Tr.node (0) branch4686 .nil)))
    (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node (0) branch7869 .nil) (Tr.node
    (0) branch5275 .nil)) (Tr.node (0) (Tr.node (-244140625000000000000000000) branch6668 .nil)
    (Tr.node (0) branch4703 branch8666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8862 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-459956709956709956709956712) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) branch8057 .nil) (Tr.node (0) branch6083 .nil)) (Tr.node (0)
    (Tr.node (-276957163958641063515509601) branch7085 .nil) (Tr.node (0) branch5089 .nil)))
    (Tr.node (0) (Tr.node (-391069397042093287827076224) (Tr.node (-219298245614035087719298245)
    branch6470 .nil) (Tr.node (0) branch4891 .nil)) (Tr.node (0) (Tr.node
    (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4495 branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8863 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-475888324873096446700507614) (Tr.node (-413907284768211920529801324)
    (Tr.node (243664717348927875243664717) branch8237 .nil) (Tr.node (0) branch5760 .nil))
    (Tr.node (0) (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4452 .nil))) (Tr.node (0)
    (Tr.node (480030721966205837173579109) (Tr.node (-298685782556750298685782556) .nil .nil)
    (Tr.node (0) branch4686 .nil)) (Tr.node (0) (Tr.node (306372549019607843137254902) .nil .nil)
    (Tr.node (0) branch4413 branch8659))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2067895584045814687708671943`. -/
def branch8864 : Tr ℤ :=
  (Tr.node (-2067895584045814687708671943) (Tr.node (2305195691375257025656889007) (Tr.node
    (1453612151987250470333573416) (Tr.node (0) branch8852 branch8649) (Tr.node (0) branch8854
    branch8440)) (Tr.node (0) (Tr.node (-725113499236306253850113504) branch8856 branch8651)
    (Tr.node (0) branch8857 branch8654))) (Tr.node (0) (Tr.node (-1185074989363523537804455608)
    (Tr.node (-821136961901609369335287910) branch8859 branch8860) (Tr.node (0) branch8861
    branch8235)) (Tr.node (0) (Tr.node (0) branch8657 branch8862) (Tr.node (0) branch8863
    branch8449))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8865 : Tr ℤ :=
  (Tr.node (0) (Tr.node (68530701754385964912280701) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `820059891240446796002351560`. -/
def branch8866 : Tr ℤ :=
  (Tr.node (820059891240446796002351560) (Tr.node (0) (Tr.node (378024193548387096774193548)
    (Tr.node (-175070028011204481792717086) branch7571 .nil) (Tr.node (0) branch6278 .nil))
    (Tr.node (0) (Tr.node (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5297
    .nil))) (Tr.node (0) (Tr.node (368265993265993265993265994) (Tr.node
    (277777777777777777777777777) branch7877 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6675
    .nil) (Tr.node (0) branch4710 branch8865))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-570672713529856386999244144`. -/
def branch8867 : Tr ℤ :=
  (Tr.node (-570672713529856386999244144) (Tr.node (0) (Tr.node (-289351851851851851851851852)
    (Tr.node (-249750249750249750249750249) branch6504 .nil) (Tr.node (0) branch6280 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4445 .nil))) (Tr.node (0) (Tr.node
    (-391604010025062656641604010) (Tr.node (-286368843069873997709049255) .nil .nil) (Tr.node
    (0) branch4724 .nil)) (Tr.node (0) (Tr.node (-303889789303079416531604538) branch6882 .nil)
    (Tr.node (0) branch4905 branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `951571104632329122125040496`. -/
def branch8868 : Tr ℤ :=
  (Tr.node (951571104632329122125040496) (Tr.node (516141141141141141141141143) (Tr.node (0)
    (Tr.node (0) branch8245 .nil) (Tr.node (0) branch6283 .nil)) (Tr.node (0) (Tr.node
    (-262973352033660589060308555) branch7270 .nil) (Tr.node (0) branch5095 .nil))) (Tr.node (0)
    (Tr.node (473484848484848484848484849) (Tr.node (-208333333333333333333333333) branch7672
    .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node (-320512820512820512820512821)
    .nil .nil) (Tr.node (0) branch4478 branch8666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8869 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-83556149732620320855614973) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `640904509952128999748047369`. -/
def branch8870 : Tr ℤ :=
  (Tr.node (640904509952128999748047369) (Tr.node (0) (Tr.node (-377263581488933601609657948)
    (Tr.node (-154320987654320987654320987) branch6512 .nil) (Tr.node (0) branch5265 .nil))
    (Tr.node (0) (Tr.node (-332005312084993359893758300) branch6888 .nil) (Tr.node (0) branch5302
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (262605042016806722689075630) branch7879 .nil)
    .nil) (Tr.node (0) (Tr.node (0) branch6367 .nil) (Tr.node (0) branch4909 branch8869))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8871 : Tr ℤ :=
  (Tr.node (0) (Tr.node (612745098039215686274509805) (Tr.node (360438292964244521337946944)
    (Tr.node (-264550264550264550264550264) .nil .nil) (Tr.node (0) branch6090 .nil)) (Tr.node
    (0) (Tr.node (-208333333333333333333333333) branch5436 .nil) (Tr.node (0) branch5098 .nil)))
    (Tr.node (0) (Tr.node (353652263374485596707818931) (Tr.node (0) branch7568 .nil) (Tr.node
    (0) branch5682 .nil)) (Tr.node (0) (Tr.node (-334224598930481283422459893) branch6679 .nil)
    (Tr.node (0) branch4505 branch8668))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8872 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-90187590187590187590187590) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `930059523809523809523809525`. -/
def branch8873 : Tr ℤ :=
  (Tr.node (930059523809523809523809525) (Tr.node (620039682539682539682539683) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) branch7077 .nil) (Tr.node (0) branch6288 .nil))
    (Tr.node (0) (Tr.node (0) branch7272 .nil) (Tr.node (0) branch5304 .nil))) (Tr.node (0)
    (Tr.node (462962962962962962962962963) (Tr.node (-212585034013605442176870748) branch7676
    .nil) (Tr.node (0) branch5684 .nil)) (Tr.node (0) (Tr.node (-316188870151770657672849915)
    branch6174 .nil) (Tr.node (0) .nil branch8872))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8874 : Tr ℤ :=
  (Tr.node (0) (Tr.node (111408199643493761140819964) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8875 : Tr ℤ :=
  (Tr.node (0) (Tr.node (477430555555555555555555556) (Tr.node (389408099688473520249221183)
    (Tr.node (0) branch8249 .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0) (Tr.node
    (296208530805687203791469194) branch7274 .nil) .nil)) (Tr.node (0) (Tr.node
    (385802469135802469135802470) (Tr.node (216637781629116117850953206) branch7178 .nil)
    (Tr.node (0) branch5883 .nil)) (Tr.node (0) (Tr.node (256147540983606557377049181) branch6888
    .nil) (Tr.node (0) branch4713 branch8874))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `918637740183792815371762741`. -/
def branch8876 : Tr ℤ :=
  (Tr.node (918637740183792815371762741) (Tr.node (605620155038759689922480621) (Tr.node
    (347222222222222222222222222) (Tr.node (0) branch7986 .nil) (Tr.node (0) branch6094 .nil))
    (Tr.node (0) (Tr.node (-265957446808510638297872340) branch7277 .nil) (Tr.node (0) branch4808
    .nil))) (Tr.node (0) (Tr.node (-454309449636552440290758049) (Tr.node
    (-300120048019207683073229291) branch7679 .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (324675324675324675324675324) branch6683 .nil) (Tr.node (0) branch4715 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8877 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2891558390253882247981566234) (Tr.node (0) (Tr.node
    (-789620249454044467894883409) branch8451 branch8663) (Tr.node (0) branch8866 branch8455))
    (Tr.node (0) (Tr.node (-767626830688448146727992689) branch8867 branch8665) (Tr.node (0)
    branch8868 branch8458))) (Tr.node (0) (Tr.node (-1386860638796488788138299238) (Tr.node
    (-1508953943751876082703150376) branch8870 branch8871) (Tr.node (0) branch8873 branch8462))
    (Tr.node (0) (Tr.node (-995369334104735658473375204) branch8875 branch8671) (Tr.node (0)
    branch8876 branch8464))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-568004979769685652038593216`. -/
def branch8878 : Tr ℤ :=
  (Tr.node (-568004979769685652038593216) (Tr.node (-448467058056099151989562949) (Tr.node
    (304878048780487804878048780) (Tr.node (-244259892525647288715192965) branch5120 .nil)
    (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch7477 .nil) (Tr.node (0)
    branch4584 .nil))) (Tr.node (0) (Tr.node (-351914414414414414414414415) (Tr.node
    (-279173646007816862088218872) .nil .nil) (Tr.node (0) branch5887 .nil)) (Tr.node (0)
    (Tr.node (-293197810789679437060203284) branch6894 .nil) (Tr.node (0) branch4914 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8879 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-116631677163517611383251691) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `875031001984126984126984129`. -/
def branch8880 : Tr ℤ :=
  (Tr.node (875031001984126984126984129) (Tr.node (477430555555555555555555556) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) branch6300 .nil) (Tr.node (0) branch6293 .nil))
    (Tr.node (0) (Tr.node (319284802043422733077905491) branch5695 .nil) (Tr.node (0) branch5309
    .nil))) (Tr.node (0) (Tr.node (443262411347517730496453901) (Tr.node
    (217013888888888888888888888) branch7887 .nil) (Tr.node (0) branch5889 .nil)) (Tr.node (0)
    (Tr.node (269396551724137931034482759) .nil .nil) (Tr.node (0) .nil branch8879))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8881 : Tr ℤ :=
  (Tr.node (0) (Tr.node (86805555555555555555555555) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `675338036449147560258671372`. -/
def branch8882 : Tr ℤ :=
  (Tr.node (675338036449147560258671372) (Tr.node (-491898148148148148148148149) (Tr.node
    (330105633802816901408450704) (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4955 .nil)) (Tr.node (0) (Tr.node (276854928017718715393133997) .nil .nil) (Tr.node (0)
    branch5312 .nil))) (Tr.node (0) (Tr.node (365497076023391812865497076) (Tr.node
    (-284252416145537237066515065) branch6859 .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0)
    (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4609 branch8881))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-720961864829789358091244887`. -/
def branch8883 : Tr ℤ :=
  (Tr.node (-720961864829789358091244887) (Tr.node (-552208835341365461847389559) (Tr.node
    (378787878787878787878787879) (Tr.node (248015873015873015873015873) branch7911 .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) branch6784 .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-294985250737463126843657817) branch7687 .nil) (Tr.node (0) branch5693
    .nil)) (Tr.node (0) (Tr.node (-236742424242424242424242424) branch5436 .nil) (Tr.node (0)
    branch4722 branch8750))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8884 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-115340253748558246828143021) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8885 : Tr ℤ :=
  (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node (-336021505376344086021505376)
    (Tr.node (236742424242424242424242424) branch8468 .nil) (Tr.node (0) branch5499 .nil))
    (Tr.node (0) (Tr.node (-329163923633969716919025674) branch6524 .nil) .nil)) (Tr.node (0)
    (Tr.node (364583333333333333333333334) (Tr.node (0) branch6504 .nil) (Tr.node (0) branch5896
    .nil)) (Tr.node (0) (Tr.node (0) branch6900 .nil) (Tr.node (0) branch4918 branch8884))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8886 : Tr ℤ :=
  (Tr.node (0) (Tr.node (96786682152535811072396438) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `759755291005291005291005293`. -/
def branch8887 : Tr ℤ :=
  (Tr.node (759755291005291005291005293) (Tr.node (0) (Tr.node (-384615384615384615384615384)
    (Tr.node (218531468531468531468531468) branch8264 .nil) (Tr.node (0) branch6300 .nil))
    (Tr.node (0) (Tr.node (252016129032258064516129032) branch7285 .nil) (Tr.node (0) branch5318
    .nil))) (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node
    (-220458553791887125220458553) .nil .nil) (Tr.node (0) branch4938 .nil)) (Tr.node (0)
    (Tr.node (289351851851851851851851852) branch6174 .nil) (Tr.node (0) .nil branch8886))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8888 : Tr ℤ :=
  (Tr.node (0) (Tr.node (617825255102040816326530614) (Tr.node (-344352617079889807162534436)
    (Tr.node (-189393939393939393939393939) branch8077 .nil) (Tr.node (0) branch5856 .nil))
    (Tr.node (0) (Tr.node (-223214285714285714285714286) .nil .nil) (Tr.node (0) branch5116
    .nil))) (Tr.node (0) (Tr.node (-387760857304004512126339538) (Tr.node
    (-309597523219814241486068111) .nil .nil) (Tr.node (0) branch5506 .nil)) (Tr.node (0)
    (Tr.node (0) branch6696 .nil) (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1228505291005291005291005294`. -/
def branch8889 : Tr ℤ :=
  (Tr.node (-1228505291005291005291005294) (Tr.node (-574352548036758563074352548) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) (Tr.node (0)
    branch5887 .nil)) (Tr.node (0) (Tr.node (219298245614035087719298245) branch6932 .nil)
    (Tr.node (0) branch4966 .nil))) (Tr.node (0) (Tr.node (-337577160493827160493827161) (Tr.node
    (0) branch6705 .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node
    (-321336760925449871465295630) branch6698 .nil) (Tr.node (0) branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1719993913441960461731780594`. -/
def branch8890 : Tr ℤ :=
  (Tr.node (-1719993913441960461731780594) (Tr.node (-1374564760425951436643747819) (Tr.node (0)
    (Tr.node (1005842151675485008818342154) branch8878 branch8675) (Tr.node (0) branch8880
    branch8677)) (Tr.node (0) (Tr.node (0) branch8882 branch8679) (Tr.node (0) branch8883
    branch8258))) (Tr.node (0) (Tr.node (1762680155774016567485058452) (Tr.node
    (1218323586744639376218323587) branch8885 branch8680) (Tr.node (0) branch8262 branch8471))
    (Tr.node (0) (Tr.node (-884681576720217626280251199) branch8887 branch8888) (Tr.node (0)
    branch8889 branch8475))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `797896110396110396110396113`. -/
def branch8891 : Tr ℤ :=
  (Tr.node (797896110396110396110396113) (Tr.node (-522019741837509491268033410) (Tr.node
    (-394321766561514195583596215) (Tr.node (231481481481481481481481481) branch8269 .nil)
    (Tr.node (0) branch6307 .nil)) (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0)
    branch5322 .nil))) (Tr.node (0) (Tr.node (448994252873563218390804598) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch5703 .nil)) (Tr.node (0) (Tr.node
    (292968750000000000000000000) branch6909 .nil) (Tr.node (0) branch4732 branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8892 : Tr ℤ :=
  (Tr.node (0) (Tr.node (112460638776428250112460638) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-896990740740740740740740743`. -/
def branch8893 : Tr ℤ :=
  (Tr.node (-896990740740740740740740743) (Tr.node (-486553432413305024769992924) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) (Tr.node
    (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch7292 .nil) (Tr.node (0) branch5325
    .nil))) (Tr.node (0) (Tr.node (-401192113709307657038055938) (Tr.node (0) branch7122 .nil)
    (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (-302663438256658595641646489)
    branch6911 .nil) (Tr.node (0) .nil branch8892))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8894 : Tr ℤ :=
  (Tr.node (0) (Tr.node (654186795491143317230273752) (Tr.node (-341130604288499025341130605)
    (Tr.node (0) branch8083 .nil) .nil) (Tr.node (0) (Tr.node (274122807017543859649122807)
    branch7112 .nil) (Tr.node (0) branch4560 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) branch7699 .nil) (Tr.node (0) branch5508 .nil)) (Tr.node (0)
    (Tr.node (-337533753375337533753375338) branch6703 .nil) (Tr.node (0) branch4524
    branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `917658730158730158730158733`. -/
def branch8895 : Tr ℤ :=
  (Tr.node (917658730158730158730158733) (Tr.node (651041666666666666666666667) (Tr.node
    (372023809523809523809523810) (Tr.node (137061403508771929824561403) branch6512 .nil)
    (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-262054507337526205450733753) .nil
    .nil) (Tr.node (0) branch5327 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-296384113811499703615886188) branch6563 .nil) (Tr.node (0) branch5705 .nil)) (Tr.node (0)
    (Tr.node (0) branch6705 .nil) (Tr.node (0) branch4735 branch8689))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8896 : Tr ℤ :=
  (Tr.node (0) (Tr.node (108932461873638344226579520) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-627018484161341304198447057`. -/
def branch8897 : Tr ℤ :=
  (Tr.node (-627018484161341304198447057) (Tr.node (520833333333333333333333334) (Tr.node
    (-375375375375375375375375375) (Tr.node (205761316872427983539094650) branch8482 .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7122 .nil) (Tr.node (0) branch5329
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) branch7898 .nil)
    (Tr.node (0) branch5910 .nil)) (Tr.node (0) (Tr.node (276141384388807069219440354) branch6914
    .nil) (Tr.node (0) .nil branch8896))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8898 : Tr ℤ :=
  (Tr.node (0) (Tr.node (651041666666666666666666667) (Tr.node (-430539609644087256027554535)
    (Tr.node (0) branch6504 .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node
    (-195312500000000000000000000) branch7116 .nil) (Tr.node (0) branch5127 .nil))) (Tr.node (0)
    (Tr.node (-372628726287262872628726288) (Tr.node (292397660818713450292397660) branch7703
    .nil) .nil) (Tr.node (0) (Tr.node (332446808510638297872340425) branch6707 .nil) (Tr.node (0)
    branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8899 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) (Tr.node
    (-255232261357835630423685553) branch8274 .nil) (Tr.node (0) branch6312 .nil)) (Tr.node (0)
    (Tr.node (236742424242424242424242424) branch7296 .nil) .nil)) (Tr.node (0) (Tr.node
    (405092592592592592592592593) (Tr.node (-182748538011695906432748538) branch7900 .nil)
    (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node (-314861460957178841309823678)
    branch6176 .nil) (Tr.node (0) branch4739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8900 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-76219512195121951219512195) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-680735024327989152109755126`. -/
def branch8901 : Tr ℤ :=
  (Tr.node (-680735024327989152109755126) (Tr.node (0) (Tr.node (-387797311271975180972078594)
    (Tr.node (188253012048192771084337349) branch8077 .nil) (Tr.node (0) branch6314 .nil))
    (Tr.node (0) (Tr.node (-338066260987153482082488167) branch7298 .nil) (Tr.node (0) branch4764
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-288184438040345821325648414) branch7903 .nil)
    .nil) (Tr.node (0) (Tr.node (-254065040650406504065040650) branch6916 .nil) (Tr.node (0)
    branch4741 branch8900))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8902 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-887398187998316921625711112) (Tr.node
    (1133122519841269841269841272) branch8477 branch8684) (Tr.node (0) branch8891 branch8687))
    (Tr.node (0) (Tr.node (-750117413003075435017358796) branch8893 branch8894) (Tr.node (0)
    branch8895 branch8691))) (Tr.node (0) (Tr.node (1854717248985067264756050292) (Tr.node
    (1198639787298935168609354075) branch8897 branch8898) (Tr.node (0) branch8899 branch8486))
    (Tr.node (0) (Tr.node (1314173394710233278427958683) branch8901 branch8694) (Tr.node (0)
    branch8696 branch8489))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8903 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-115021854152288934897630549) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `741095049130763416477702194`. -/
def branch8904 : Tr ℤ :=
  (Tr.node (741095049130763416477702194) (Tr.node (-452005259697567389875082183) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node
    (0) branch6509 .nil)) (Tr.node (0) (Tr.node (-326583932070542129327237099) branch7503 .nil)
    (Tr.node (0) branch4914 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7906 .nil)
    (Tr.node (0) branch5325 .nil)) (Tr.node (0) (Tr.node (-294117647058823529411764706)
    branch6920 .nil) (Tr.node (0) branch4936 branch8903))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8905 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-72843822843822843822843822) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-613010355657414480943892710`. -/
def branch8906 : Tr ℤ :=
  (Tr.node (-613010355657414480943892710) (Tr.node (-607638888888888888888888889) (Tr.node
    (372023809523809523809523810) (Tr.node (189393939393939393939393939) branch8281 .nil)
    (Tr.node (0) branch6319 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch4749 .nil))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (-220458553791887125220458553) branch7908 .nil) (Tr.node (0) branch5713 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4746 branch8905))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8907 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-115874855156431054461181923) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `603505291005291005291005293`. -/
def branch8908 : Tr ℤ :=
  (Tr.node (603505291005291005291005293) (Tr.node (442406692406692406692406694) (Tr.node
    (-379939209726443768996960487) (Tr.node (-248632521133764296369965191) branch8492 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch6337 .nil) (Tr.node (0) branch5336 .nil))) (Tr.node (0)
    (Tr.node (426912568306010928961748634) .nil (Tr.node (0) branch5919 .nil)) (Tr.node (0)
    (Tr.node (-217013888888888888888888889) branch6922 .nil) (Tr.node (0) branch4938
    branch8907))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8909 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (317719680464778503994190270) (Tr.node
    (-165343915343915343915343915) branch8095 .nil) (Tr.node (0) branch6123 .nil)) (Tr.node (0)
    (Tr.node (-273522975929978118161925602) branch6934 .nil) (Tr.node (0) branch5139 .nil)))
    (Tr.node (0) (Tr.node (430440771349862258953168045) (Tr.node (-307314074984634296250768285)
    branch7713 .nil) .nil) (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil)
    (Tr.node (0) branch4538 branch8701))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8910 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-117619383674429545989179016) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `976800976800976800976800980`. -/
def branch8911 : Tr ℤ :=
  (Tr.node (976800976800976800976800980) (Tr.node (-557583130575831305758313058) (Tr.node (0)
    (Tr.node (241545893719806763285024154) branch8284 .nil) (Tr.node (0) branch6322 .nil))
    (Tr.node (0) (Tr.node (246710526315789473684210526) branch6833 .nil) (Tr.node (0) branch5338
    .nil))) (Tr.node (0) (Tr.node (414299242424242424242424242) (Tr.node (0) branch7715 .nil)
    (Tr.node (0) branch4951 .nil)) (Tr.node (0) (Tr.node (-318066157760814249363867684) .nil
    .nil) (Tr.node (0) branch4749 branch8910))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8912 : Tr ℤ :=
  (Tr.node (0) (Tr.node (86565096952908587257617728) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762284080298786181139122318`. -/
def branch8913 : Tr ℤ :=
  (Tr.node (762284080298786181139122318) (Tr.node (0) (Tr.node (310945273631840796019900497)
    (Tr.node (-161082474226804123711340206) branch7323 .nil) (Tr.node (0) branch6516 .nil))
    (Tr.node (0) (Tr.node (305250305250305250305250305) .nil .nil) (Tr.node (0) branch5340
    .nil))) (Tr.node (0) (Tr.node (-390450691655510932619366354) (Tr.node
    (-282326369282891022021456804) branch7911 .nil) .nil) (Tr.node (0) (Tr.node
    (297619047619047619047619047) branch6925 .nil) (Tr.node (0) branch4528 branch8912))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8914 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-263296471827277514481305950) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (260416666666666666666666667) branch7130 .nil) (Tr.node (0) branch5142 .nil)))
    (Tr.node (0) (Tr.node (-370220786214324178782983308) .nil (Tr.node (0) branch5717 .nil))
    (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6718 .nil) (Tr.node (0) branch4530
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `814060433201058201058201061`. -/
def branch8915 : Tr ℤ :=
  (Tr.node (814060433201058201058201061) (Tr.node (-536690085870413739266198283) (Tr.node
    (-399361022364217252396166134) (Tr.node (0) branch8288 .nil) (Tr.node (0) branch6325 .nil))
    (Tr.node (0) (Tr.node (258264462809917355371900826) branch7309 .nil) .nil)) (Tr.node (0)
    (Tr.node (372023809523809523809523809) (Tr.node (-292911540714704159343878148) branch7913
    .nil) (Tr.node (0) branch5719 .nil)) (Tr.node (0) (Tr.node (-313807531380753138075313808)
    branch6720 .nil) (Tr.node (0) .nil branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8916 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-116306117701791114212607583) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8917 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (385802469135802469135802469)
    (Tr.node (-250626566416040100250626566) .nil .nil) (Tr.node (0) branch6327 .nil)) (Tr.node
    (0) (Tr.node (280583613916947250280583613) branch5930 .nil) .nil)) (Tr.node (0) (Tr.node
    (-407925407925407925407925409) (Tr.node (-201612903225806451612903225) branch7915 .nil) .nil)
    (Tr.node (0) (Tr.node (279017857142857142857142857) branch5921 .nil) (Tr.node (0) branch4942
    branch8916))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8918 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-458567112645662494605092794) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) branch8101 .nil) (Tr.node (0) branch5436 .nil))
    (Tr.node (0) (Tr.node (0) branch7132 .nil) (Tr.node (0) branch4817 .nil))) (Tr.node (0)
    (Tr.node (-409915123456790123456790124) (Tr.node (-310366232153941651148355058) .nil .nil)
    (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (0) branch5265 .nil) (Tr.node (0)
    branch4545 branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-592383236268128354459289714`. -/
def branch8919 : Tr ℤ :=
  (Tr.node (-592383236268128354459289714) (Tr.node (591856060606060606060606061) (Tr.node (0)
    (Tr.node (0) branch8290 .nil) (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node
    (-264270613107822410147991543) branch7312 .nil) (Tr.node (0) branch5146 .nil))) (Tr.node (0)
    (Tr.node (-448028673835125448028673836) (Tr.node (280583613916947250280583613) branch7720
    .nil) (Tr.node (0) branch5721 .nil)) (Tr.node (0) (Tr.node (0) branch6722 .nil) (Tr.node (0)
    branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3590076556281739739589181954`. -/
def branch8920 : Tr ℤ :=
  (Tr.node (3590076556281739739589181954) (Tr.node (-1553052141605889958469893223) (Tr.node (0)
    (Tr.node (0) branch8904 branch8698) (Tr.node (0) branch8906 branch8700)) (Tr.node (0)
    (Tr.node (-717145219024918273038573795) branch8908 branch8909) (Tr.node (0) branch8911
    branch8496))) (Tr.node (0) (Tr.node (1849111220039339211928073928) (Tr.node
    (1167650753040007425972338257) branch8913 branch8914) (Tr.node (0) branch8915 branch8499))
    (Tr.node (0) (Tr.node (-1015197927478629233015197929) branch8917 branch8918) (Tr.node (0)
    branch8919 branch8502))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8921 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-115233924867480986402396865) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `705242414426087895475650580`. -/
def branch8922 : Tr ℤ :=
  (Tr.node (705242414426087895475650580) (Tr.node (-459251837007348029392117569) (Tr.node
    (355113636363636363636363636) (Tr.node (227479526842584167424931756) branch6788 .nil)
    (Tr.node (0) branch6524 .nil)) (Tr.node (0) (Tr.node (173611111111111111111111111) branch7516
    .nil) (Tr.node (0) branch5344 .nil))) (Tr.node (0) (Tr.node (413359788359788359788359789)
    (Tr.node (-281056773468240584598088813) branch7918 .nil) (Tr.node (0) branch5338 .nil))
    (Tr.node (0) (Tr.node (277777777777777777777777778) branch6932 .nil) (Tr.node (0) .nil
    branch8921))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1018931878306878306878306882`. -/
def branch8923 : Tr ℤ :=
  (Tr.node (-1018931878306878306878306882) (Tr.node (477430555555555555555555556) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0)
    branch6332 .nil)) (Tr.node (0) (Tr.node (-342700479780671692940370116) branch7316 .nil)
    (Tr.node (0) branch5346 .nil))) (Tr.node (0) (Tr.node (-422093584177520501688374337) .nil
    (Tr.node (0) branch5727 .nil)) (Tr.node (0) (Tr.node (-234962406015037593984962406)
    branch6934 .nil) (Tr.node (0) branch4757 branch8829))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8924 : Tr ℤ :=
  (Tr.node (0) (Tr.node (74404761904761904761904761) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `736868212197159565580618213`. -/
def branch8925 : Tr ℤ :=
  (Tr.node (736868212197159565580618213) (Tr.node (536941580756013745704467355) (Tr.node (0)
    (Tr.node (226449275362318840579710144) branch8513 .nil) (Tr.node (0) branch6337 .nil))
    (Tr.node (0) (Tr.node (315656565656565656565656565) branch7523 .nil) (Tr.node (0) branch5351
    .nil))) (Tr.node (0) (Tr.node (343946540880503144654088051) (Tr.node (0) branch7922 .nil)
    (Tr.node (0) branch5935 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466) .nil .nil)
    (Tr.node (0) branch4953 branch8924))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8926 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-528169014084507042253521129) (Tr.node (-336409073433294886582083814)
    (Tr.node (250000000000000000000000000) branch8111 .nil) (Tr.node (0) branch6098 .nil))
    (Tr.node (0) (Tr.node (271739130434782608695652173) branch5760 .nil) .nil)) (Tr.node (0)
    (Tr.node (-388340643274853801169590644) (Tr.node (267094017094017094017094017) branch7730
    .nil) (Tr.node (0) branch5733 .nil)) (Tr.node (0) (Tr.node (277777777777777777777777778)
    branch6732 .nil) (Tr.node (0) .nil branch8713))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8927 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-402792696025778732545649839) (Tr.node
    (191717791411042944785276073) branch8298 .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (216262975778546712802768166) branch6504 .nil) (Tr.node (0) branch5354 .nil)))
    (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node (284090909090909090909090909)
    branch4759 .nil) .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6734 .nil)
    (Tr.node (0) branch4762 branch8416))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8928 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-116522955022139361454206478) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-694698819698819698819698821`. -/
def branch8929 : Tr ℤ :=
  (Tr.node (-694698819698819698819698821) (Tr.node (471536351165980795610425242) (Tr.node (0)
    (Tr.node (241545893719806763285024154) branch8300 .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch7323 .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288850375505488157134604274) branch7925 .nil) (Tr.node (0) branch5938
    .nil)) (Tr.node (0) (Tr.node (-307629204265791632485643970) branch6174 .nil) (Tr.node (0)
    branch4764 branch8928))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8930 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-484496124031007751937984498) (Tr.node (416666666666666666666666666)
    (Tr.node (216450216450216450216450216) branch8303 .nil) (Tr.node (0) branch4938 .nil))
    (Tr.node (0) (Tr.node (-209263392857142857142857143) branch7326 .nil) .nil)) (Tr.node (0)
    (Tr.node (484496124031007751937984496) (Tr.node (-204248366013071895424836601) branch5760
    .nil) (Tr.node (0) branch5736 .nil)) (Tr.node (0) (Tr.node (-324675324675324675324675324)
    branch6738 .nil) (Tr.node (0) branch4766 branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8931 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1739484189741609243599215982) (Tr.node (-931061745434433488982183525)
    (Tr.node (-782753986415313646434927902) branch8922 branch8708) (Tr.node (0) branch8923
    branch8508)) (Tr.node (0) (Tr.node (-1729444283583537969502881789) branch8510 branch8710)
    (Tr.node (0) branch8712 branch8512))) (Tr.node (0) (Tr.node (2026791858251288373082421777)
    (Tr.node (-764412945433679085991685678) branch8925 branch8926) (Tr.node (0) branch8927
    branch8516)) (Tr.node (0) (Tr.node (1511283867303073584907201209) branch8929 branch8715)
    (Tr.node (0) branch8930 branch8519))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8932 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-79719387755102040816326530) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `677585849154476605456997617`. -/
def branch8933 : Tr ℤ :=
  (Tr.node (677585849154476605456997617) (Tr.node (0) (Tr.node (339059674502712477396021700)
    (Tr.node (-173611111111111111111111111) branch8521 .nil) .nil) (Tr.node (0) (Tr.node
    (271444082519001085776330076) branch7528 .nil) (Tr.node (0) branch5550 .nil))) (Tr.node (0)
    (Tr.node (347222222222222222222222223) (Tr.node (0) branch7929 .nil) .nil) (Tr.node (0)
    (Tr.node (-274122807017543859649122807) branch6945 .nil) (Tr.node (0) branch4438
    branch8932))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `715939153439153439153439154`. -/
def branch8934 : Tr ℤ :=
  (Tr.node (715939153439153439153439154) (Tr.node (569661458333333333333333334) (Tr.node
    (-391849529780564263322884013) (Tr.node (237416904083570750237416904) branch5252 .nil)
    (Tr.node (0) branch6341 .nil)) (Tr.node (0) (Tr.node (-231481481481481481481481481)
    branch7331 .nil) (Tr.node (0) branch5359 .nil))) (Tr.node (0) (Tr.node
    (445156695156695156695156695) (Tr.node (-289855072463768115942028985) branch7931 .nil)
    (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (0) branch6947 .nil) (Tr.node (0) .nil
    branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8935 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-480433263452131376659678547) (Tr.node (378787878787878787878787878)
    (Tr.node (0) branch8524 .nil) (Tr.node (0) branch6343 .nil)) (Tr.node (0) (Tr.node
    (-333111259160559626915389740) branch5695 .nil) .nil)) (Tr.node (0) (Tr.node
    (425170068027210884353741497) (Tr.node (213310580204778156996587030) branch7933 .nil)
    (Tr.node (0) branch4566 .nil)) (Tr.node (0) (Tr.node (284090909090909090909090909) branch6949
    .nil) (Tr.node (0) branch4963 branch8748))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8936 : Tr ℤ :=
  (Tr.node (0) (Tr.node (496031746031746031746031748) (Tr.node (-338753387533875338753387534)
    (Tr.node (-265251989389920424403183023) .nil .nil) (Tr.node (0) branch6151 .nil)) (Tr.node
    (0) (Tr.node (0) branch7147 .nil) (Tr.node (0) branch5162 .nil))) (Tr.node (0) (Tr.node
    (-395275297619047619047619048) (Tr.node (-306936771025168815224063842) .nil .nil) (Tr.node
    (0) branch5741 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6744 .nil)
    (Tr.node (0) branch4566 branch8722))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8937 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-605680868838763575605680870) (Tr.node (0) (Tr.node
    (251004016064257028112449799) branch8119 .nil) (Tr.node (0) branch5946 .nil)) (Tr.node (0)
    (Tr.node (-286478227654698242933537051) .nil .nil) (Tr.node (0) branch4966 .nil))) (Tr.node
    (0) (Tr.node (397858796296296296296296298) (Tr.node (-208333333333333333333333333) .nil .nil)
    (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil)
    (Tr.node (0) branch4568 branch8526))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8938 : Tr ℤ :=
  (Tr.node (0) (Tr.node (96116878123798539023452518) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706469456469456469456469457`. -/
def branch8939 : Tr ℤ :=
  (Tr.node (706469456469456469456469457) (Tr.node (526094276094276094276094276) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) branch4905 .nil) (Tr.node (0) branch6542 .nil))
    (Tr.node (0) (Tr.node (0) branch7534 .nil) (Tr.node (0) branch5364 .nil))) (Tr.node (0)
    (Tr.node (416666666666666666666666667) (Tr.node (234741784037558685446009389) .nil .nil)
    (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node (-297383029341792228390166534)
    branch6953 .nil) (Tr.node (0) branch4968 branch8938))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8940 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-427594070695553021664766248) (Tr.node
    (-171703296703296703296703296) branch7962 .nil) (Tr.node (0) branch6153 .nil)) (Tr.node (0)
    (Tr.node (-269978401727861771058315335) branch6833 .nil) .nil)) (Tr.node (0) (Tr.node
    (344094094094094094094094095) (Tr.node (-248015873015873015873015873) branch6998 .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6748 .nil) (Tr.node (0) branch4589
    branch8724))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8941 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-117123448114312485359568985) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1067157186948853615520282190`. -/
def branch8942 : Tr ℤ :=
  (Tr.node (-1067157186948853615520282190) (Tr.node (-534188034188034188034188035) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) branch7338 .nil) (Tr.node (0) branch4885 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-204248366013071895424836601) branch7077 .nil) (Tr.node
    (0) branch5746 .nil)) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil .nil)
    (Tr.node (0) branch4776 branch8941))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8943 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-84005376344086021505376344) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-660811072396438250096786685`. -/
def branch8944 : Tr ℤ :=
  (Tr.node (-660811072396438250096786685) (Tr.node (574945887445887445887445888) (Tr.node
    (320512820512820512820512821) (Tr.node (0) branch8311 .nil) (Tr.node (0) branch6049 .nil))
    (Tr.node (0) (Tr.node (-336700336700336700336700336) .nil .nil) (Tr.node (0) branch5367
    .nil))) (Tr.node (0) (Tr.node (-406787540678754067875406788) (Tr.node (0) branch7939 .nil)
    (Tr.node (0) branch5705 .nil)) (Tr.node (0) (Tr.node (0) branch6957 .nil) (Tr.node (0)
    branch4971 branch8943))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8945 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539684) (Tr.node (369385342789598108747044917)
    (Tr.node (257997936016511867905056759) branch8124 .nil) (Tr.node (0) branch6159 .nil))
    (Tr.node (0) (Tr.node (-276344878408253500368459838) branch6831 .nil) .nil)) (Tr.node (0)
    (Tr.node (353652263374485596707818931) (Tr.node (0) branch7744 .nil) (Tr.node (0) branch5559
    .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) branch6547 .nil) (Tr.node (0)
    branch4573 branch8726))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8946 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2125016172240099942316873981) (Tr.node (0) (Tr.node
    (1017160336356764928193499625) branch8933 branch8719) (Tr.node (0) branch8934 branch8721))
    (Tr.node (0) (Tr.node (1144749500012657907394749502) branch8935 branch8936) (Tr.node (0)
    branch8309 branch8937))) (Tr.node (0) (Tr.node (-1313021716632191665442090686) (Tr.node
    (1179911040622389306599832918) branch8939 branch8940) (Tr.node (0) branch8942 branch8122))
    (Tr.node (0) (Tr.node (0) branch8944 branch8945) (Tr.node (0) branch8729 branch8126))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8947 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-115180833909237502879520847) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `759170538133952768099109564`. -/
def branch8948 : Tr ℤ :=
  (Tr.node (759170538133952768099109564) (Tr.node (-434027777777777777777777779) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) branch8532 .nil) (Tr.node (0) branch6552 .nil))
    (Tr.node (0) (Tr.node (-327868852459016393442622950) branch7542 .nil) (Tr.node (0) branch5370
    .nil))) (Tr.node (0) (Tr.node (360082304526748971193415638) (Tr.node
    (210437710437710437710437710) branch7513 .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0)
    (Tr.node (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4584 branch8947))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8949 : Tr ℤ :=
  (Tr.node (0) (Tr.node (87657784011220196353436185) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8950 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (344669117647058823529411764) (Tr.node
    (-157828282828282828282828282) branch6934 .nil) (Tr.node (0) branch6352 .nil)) (Tr.node (0)
    (Tr.node (325520833333333333333333333) branch7345 .nil) (Tr.node (0) branch5372 .nil)))
    (Tr.node (0) (Tr.node (449640287769784172661870504) (Tr.node (-291205591147350029120559114)
    branch7943 .nil) .nil) (Tr.node (0) (Tr.node (-281531531531531531531531531) branch6962 .nil)
    (Tr.node (0) branch4782 branch8949))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8951 : Tr ℤ :=
  (Tr.node (0) (Tr.node (101461038961038961038961038) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8952 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-488628287135749822316986498) (Tr.node (365497076023391812865497076)
    (Tr.node (235849056603773584905660377) branch8537 .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) branch7347 .nil) (Tr.node (0) branch4724 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (264550264550264550264550264) branch7945 .nil) (Tr.node (0) branch5958
    .nil)) (Tr.node (0) (Tr.node (-303152789005658852061438965) branch6964 .nil) (Tr.node (0)
    branch4977 branch8951))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8953 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-565843621399176954732510289) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) branch8319 .nil) .nil) (Tr.node (0) (Tr.node
    (-262421273617914625612316305) branch6583 .nil) .nil)) (Tr.node (0) (Tr.node
    (-441250630358043368633383763) (Tr.node (222419928825622775800711743) branch7753 .nil)
    (Tr.node (0) branch5754 .nil)) (Tr.node (0) (Tr.node (-229779411764705882352941176)
    branch5921 .nil) (Tr.node (0) branch4536 branch8733))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-523324322450960005545158386`. -/
def branch8954 : Tr ℤ :=
  (Tr.node (-523324322450960005545158386) (Tr.node (-491898148148148148148148149) (Tr.node
    (-376128385155466399197592779) (Tr.node (0) branch7544 .nil) (Tr.node (0) branch6356 .nil))
    (Tr.node (0) (Tr.node (289351851851851851851851851) branch7547 .nil) (Tr.node (0) branch5375
    .nil))) (Tr.node (0) (Tr.node (-393612235717498875393612236) (Tr.node
    (-283286118980169971671388101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch5436 .nil) (Tr.node (0) branch4981 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8955 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-117343346632245951654541187) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `841187169312169312169312173`. -/
def branch8956 : Tr ℤ :=
  (Tr.node (841187169312169312169312173) (Tr.node (0) (Tr.node (334224598930481283422459893)
    (Tr.node (-202922077922077922077922077) branch8321 .nil) (Tr.node (0) branch6358 .nil))
    (Tr.node (0) (Tr.node (0) branch6176 .nil) (Tr.node (0) branch5378 .nil))) (Tr.node (0)
    (Tr.node (-413359788359788359788359789) (Tr.node (277777777777777777777777777) .nil .nil)
    (Tr.node (0) branch5757 .nil)) (Tr.node (0) (Tr.node (-315391084945332211942809084)
    branch6759 .nil) (Tr.node (0) .nil branch8955))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8957 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-90777051561365286855482933) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `848514911014911014911014913`. -/
def branch8958 : Tr ℤ :=
  (Tr.node (848514911014911014911014913) (Tr.node (572344322344322344322344323) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-338524035206499661475964793) branch5760 .nil) (Tr.node (0) branch5380
    .nil))) (Tr.node (0) (Tr.node (378787878787878787878787879) (Tr.node (0) branch7949 .nil)
    (Tr.node (0) branch5964 .nil)) (Tr.node (0) (Tr.node (-307125307125307125307125307)
    branch6970 .nil) (Tr.node (0) .nil branch8957))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `894081912600431118949637472`. -/
def branch8959 : Tr ℤ :=
  (Tr.node (894081912600431118949637472) (Tr.node (-616776315789473684210526317) (Tr.node
    (-416204217536071032186459489) (Tr.node (194704049844236760124610591) branch7676 .nil)
    (Tr.node (0) branch6170 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0)
    (Tr.node (-452196382428940568475452197) (Tr.node (289351851851851851851851851) branch7762
    .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch6159 .nil) (Tr.node (0)
    .nil branch8739))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8960 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1493546499543473404759526662) (Tr.node (-2259500615313189175501502819)
    (Tr.node (-769373576391120250769373579) branch8948 branch8534) (Tr.node (0) branch8950
    branch8536)) (Tr.node (0) (Tr.node (0) branch8952 branch8732) (Tr.node (0) branch8953
    branch8541))) (Tr.node (0) (Tr.node (-1206654803574789735637776045) (Tr.node
    (1065244927715902948101090522) branch8954 branch8736) (Tr.node (0) branch8956 branch8545))
    (Tr.node (0) (Tr.node (-865826015920747841714353369) branch8958 branch8738) (Tr.node (0)
    branch8959 branch8548))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8961 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-115074798619102416570771001) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719934964726631393298059967`. -/
def branch8962 : Tr ℤ :=
  (Tr.node (719934964726631393298059967) (Tr.node (-453795379537953795379537955) (Tr.node
    (347222222222222222222222222) (Tr.node (-192901234567901234567901234) branch7768 .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) branch5903 .nil) (Tr.node (0) branch5572
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) branch7954 .nil)
    (Tr.node (0) branch5970 .nil)) (Tr.node (0) (Tr.node (245098039215686274509803922) branch6975
    .nil) (Tr.node (0) branch4987 branch8961))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8963 : Tr ℤ :=
  (Tr.node (0) (Tr.node (102124183006535947712418300) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8964 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-519652305366591080876795164) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) branch8326 .nil) (Tr.node (0) branch5741 .nil))
    (Tr.node (0) (Tr.node (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (364583333333333333333333334) (Tr.node (-205592105263157894736842105) branch7956 .nil)
    (Tr.node (0) branch4796 .nil)) (Tr.node (0) (Tr.node (-310173697270471464019851117)
    branch6563 .nil) (Tr.node (0) branch4642 branch8963))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8965 : Tr ℤ :=
  (Tr.node (0) (Tr.node (496031746031746031746031748) (Tr.node (364219114219114219114219115)
    (Tr.node (-265816055289739500265816055) .nil .nil) (Tr.node (0) branch6178 .nil)) (Tr.node
    (0) (Tr.node (-217013888888888888888888889) branch7169 .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (-381308929561841375485302276) (Tr.node (0) branch7768 .nil) (Tr.node
    (0) branch5577 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4599 branch8746))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-865472056878306878306878309`. -/
def branch8966 : Tr ℤ :=
  (Tr.node (-865472056878306878306878309) (Tr.node (-468643490115882753919563737) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) (Tr.node
    (0) branch6369 .nil)) (Tr.node (0) (Tr.node (0) branch7558 .nil) (Tr.node (0) branch5338
    .nil))) (Tr.node (0) (Tr.node (-391498881431767337807606265) (Tr.node (0) branch7962 .nil)
    (Tr.node (0) branch5976 .nil)) (Tr.node (0) (Tr.node (260416666666666666666666667) branch6981
    .nil) (Tr.node (0) branch4992 branch8430))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8967 : Tr ℤ :=
  (Tr.node (0) (Tr.node (87904360056258790436005625) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-678301399455245609091762940`. -/
def branch8968 : Tr ℤ :=
  (Tr.node (-678301399455245609091762940) (Tr.node (623532863849765258215962442) (Tr.node
    (-400213447171824973319103522) (Tr.node (191131498470948012232415902) branch8333 .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-258799171842650103519668737) .nil
    .nil) (Tr.node (0) branch4584 .nil))) (Tr.node (0) (Tr.node (-428291727851199216837983358)
    (Tr.node (256147540983606557377049180) branch6833 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (0) branch6773 .nil) (Tr.node (0) branch4538 branch8967))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8969 : Tr ℤ :=
  (Tr.node (0) (Tr.node (107898144151920586965904186) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-673961541498854931690752588`. -/
def branch8970 : Tr ℤ :=
  (Tr.node (-673961541498854931690752588) (Tr.node (454695767195767195767195768) (Tr.node
    (357142857142857142857142857) (Tr.node (208855472013366750208855472) branch8336 .nil)
    (Tr.node (0) branch6373 .nil)) (Tr.node (0) (Tr.node (0) branch7359 .nil) (Tr.node (0)
    branch5389 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil
    .nil) (Tr.node (0) branch5979 .nil)) (Tr.node (0) (Tr.node (292968750000000000000000000)
    branch5891 .nil) (Tr.node (0) branch4796 branch8969))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1201326884920634920634920639`. -/
def branch8971 : Tr ℤ :=
  (Tr.node (-1201326884920634920634920639) (Tr.node (571378340365682137834036570) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) branch8338 .nil) (Tr.node (0) branch6375 .nil))
    (Tr.node (0) (Tr.node (-264643613267466478475652788) .nil .nil) (Tr.node (0) branch5192
    .nil))) (Tr.node (0) (Tr.node (-449409347714432460195172059) (Tr.node
    (-186011904761904761904761904) branch7776 .nil) (Tr.node (0) branch5770 .nil)) (Tr.node (0)
    (Tr.node (294811320754716981132075471) .nil .nil) (Tr.node (0) branch4798 branch8755))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2167449859014708553040679562`. -/
def branch8972 : Tr ℤ :=
  (Tr.node (-2167449859014708553040679562) (Tr.node (0) (Tr.node (-874536263273229778176855752)
    (Tr.node (-852682670864489046307228128) branch8962 branch8743) (Tr.node (0) branch8964
    branch8745)) (Tr.node (0) (Tr.node (1120472029189134452292347034) branch8554 branch8965)
    (Tr.node (0) branch8749 branch8557))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1194087649679754942912837652) branch8966 branch8751) (Tr.node (0) branch8968 branch8559))
    (Tr.node (0) (Tr.node (1440134075367993496648467413) branch8970 branch8754) (Tr.node (0)
    branch8971 branch8562))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8973 : Tr ℤ :=
  (Tr.node (0) (Tr.node (97465886939571150097465886) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-647643709084387050488745407`. -/
def branch8974 : Tr ℤ :=
  (Tr.node (-647643709084387050488745407) (Tr.node (598659003831417624521072798) (Tr.node
    (-396825396825396825396825397) (Tr.node (244140625000000000000000000) branch8342 .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) branch7364 .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (0) branch6949 .nil) (Tr.node (0) branch5775 .nil)) (Tr.node (0)
    (Tr.node (0) branch5958 .nil) (Tr.node (0) branch4803 branch8973))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8975 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-116144018583042973286875725) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `800028344671201814058956919`. -/
def branch8976 : Tr ℤ :=
  (Tr.node (800028344671201814058956919) (Tr.node (-492831541218637992831541219) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) branch8345 .nil) (Tr.node (0) branch5130 .nil))
    (Tr.node (0) (Tr.node (310559006211180124223602484) branch6190 .nil) .nil)) (Tr.node (0)
    (Tr.node (368265993265993265993265994) (Tr.node (214776632302405498281786941) branch7768
    .nil) .nil) (Tr.node (0) (Tr.node (-231481481481481481481481482) .nil .nil) (Tr.node (0)
    branch5000 branch8975))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8977 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) branch8347 .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-205592105263157894736842106)
    branch7367 .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node
    (408496732026143790849673204) (Tr.node (-297441998810232004759071980) branch7785 .nil) .nil)
    (Tr.node (0) (Tr.node (-297619047619047619047619047) branch6784 .nil) (Tr.node (0) branch4806
    branch8762))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8978 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-115713955102985420041657023) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-532627865961199294532627868`. -/
def branch8979 : Tr ℤ :=
  (Tr.node (-532627865961199294532627868) (Tr.node (0) (Tr.node (314070351758793969849246231)
    (Tr.node (239234449760765550239234449) branch8055 .nil) (Tr.node (0) branch6383 .nil))
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5395
    .nil))) (Tr.node (0) (Tr.node (423441734417344173441734417) (Tr.node
    (248015873015873015873015873) branch7972 .nil) (Tr.node (0) branch5988 .nil)) (Tr.node (0)
    (Tr.node (274122807017543859649122807) branch6993 .nil) (Tr.node (0) .nil branch8978))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8980 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-687210648148148148148148149) (Tr.node (-260416666666666666666666668)
    (Tr.node (198412698412698412698412698) branch8149 .nil) .nil) (Tr.node (0) (Tr.node
    (-272331154684095860566448802) .nil .nil) (Tr.node (0) branch5199 .nil))) (Tr.node (0)
    (Tr.node (-376299945265462506841817189) (Tr.node (254841997961264016309887869) branch6962
    .nil) (Tr.node (0) branch5252 .nil)) (Tr.node (0) (Tr.node (0) branch6786 .nil) (Tr.node (0)
    branch4613 branch8764))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8981 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-117453605825698848954662908) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `940623162845385067607289832`. -/
def branch8982 : Tr ℤ :=
  (Tr.node (940623162845385067607289832) (Tr.node (0) (Tr.node (403225806451612903225806451)
    (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch6386 .nil)) (Tr.node
    (0) (Tr.node (250668449197860962566844920) branch7370 .nil) (Tr.node (0) branch5095 .nil)))
    (Tr.node (0) (Tr.node (462962962962962962962962963) (Tr.node (0) branch7789 .nil) (Tr.node
    (0) branch5779 .nil)) (Tr.node (0) (Tr.node (300480769230769230769230769) branch6788 .nil)
    (Tr.node (0) branch4808 branch8981))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8983 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-597297742626462349645740650) (Tr.node (-364128173116937161880982106)
    (Tr.node (264550264550264550264550264) branch8151 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch5436 .nil) (Tr.node (0) branch5003 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-318674314850223072020395156) branch7571 .nil) (Tr.node (0) branch5598 .nil)) (Tr.node (0)
    (Tr.node (-354777672658467360454115421) branch6580 .nil) (Tr.node (0) branch4616
    branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8984 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2810079178098151492302835949) (Tr.node (-940719594454433041820458591)
    (Tr.node (0) branch8565 branch8759) (Tr.node (0) branch8974 branch8567)) (Tr.node (0)
    (Tr.node (1252469445657493903107938199) branch8976 branch8761) (Tr.node (0) branch8977
    branch8148))) (Tr.node (0) (Tr.node (2166214914543235684935149107) (Tr.node
    (-780174037092105458898730741) branch8979 branch8980) (Tr.node (0) branch8982 branch8983))
    (Tr.node (0) (Tr.node (1428489265512073361868628027) branch8351 branch8767) (Tr.node (0)
    branch8768 branch8574))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4602297916778279370728302710`. -/
def branch8985 : Tr ℤ :=
  (Tr.node (4602297916778279370728302710) (Tr.node (-3734383746698326142861568539) (Tr.node
    (-3178812633229989206364522478) (Tr.node (4081497540174652800538005522) branch8781
    branch8793) (Tr.node (0) branch8805 branch8821)) (Tr.node (0) (Tr.node
    (-2879062557211696123084354791) branch8838 branch8850) (Tr.node (0) branch8864 branch8877)))
    (Tr.node (0) (Tr.node (-3644127793451274368579960830) (Tr.node
    (-2175908156575827878593557425) branch8890 branch8902) (Tr.node (0) branch8920 branch8931))
    (Tr.node (0) (Tr.node (0) branch8946 branch8960) (Tr.node (0) branch8972 branch8984))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-597046544312169312169312173`. -/
def branch8986 : Tr ℤ :=
  (Tr.node (-597046544312169312169312173) (Tr.node (578703703703703703703703704) (Tr.node
    (367647058823529411764705883) (Tr.node (-252016129032258064516129032) branch8156 .nil)
    (Tr.node (0) branch6200 .nil)) (Tr.node (0) (Tr.node (0) branch6028 .nil) (Tr.node (0)
    branch4413 .nil))) (Tr.node (0) (Tr.node (-382965686274509803921568627) (Tr.node
    (240847784200385356454720616) .nil .nil) (Tr.node (0) branch5786 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch6402 .nil) (Tr.node (0) branch4623 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8987 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-113224637681159420289855072) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8988 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-350560897435897435897435898) (Tr.node
    (201938610662358642972536348) branch7980 .nil) (Tr.node (0) branch4895 .nil)) (Tr.node (0)
    (Tr.node (-279017857142857142857142857) branch6470 .nil) (Tr.node (0) branch5010
    branch8987))) (Tr.node (0) (Tr.node (-397858796296296296296296298) (Tr.node
    (272925764192139737991266375) branch7382 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6394
    .nil) (Tr.node (0) branch4406 branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8989 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-70145903479236812570145903) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8990 : Tr ℤ :=
  (Tr.node (0) (Tr.node (493421052631578947368421054) (Tr.node (307665260196905766526019692)
    (Tr.node (0) branch6512 .nil) .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424)
    branch6425 .nil) (Tr.node (0) branch5013 branch8989))) (Tr.node (0) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch7581 .nil) (Tr.node (0) branch4560 .nil)) (Tr.node (0)
    (Tr.node (-334821428571428571428571429) branch6325 .nil) (Tr.node (0) branch4408
    branch8581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8991 : Tr ℤ :=
  (Tr.node (0) (Tr.node (104427736006683375104427736) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8992 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-354308390022675736961451247) (Tr.node
    (239463601532567049808429118) branch7018 .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0)
    (Tr.node (274926686217008797653958944) branch4878 .nil) (Tr.node (0) .nil branch8991)))
    (Tr.node (0) (Tr.node (-421262254901960784313725491) (Tr.node (173611111111111111111111111)
    branch7385 .nil) (Tr.node (0) branch4703 .nil)) (Tr.node (0) (Tr.node
    (-355113636363636363636363636) branch6396 .nil) (Tr.node (0) branch4411 branch8359))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8993 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-331439393939393939393939395) (Tr.node (0) branch8162 .nil)
    (Tr.node (0) branch5999 .nil)) (Tr.node (0) (Tr.node (0) branch7006 .nil) (Tr.node (0)
    branch5016 .nil))) (Tr.node (0) (Tr.node (347222222222222222222222223) (Tr.node
    (252525252525252525252525252) branch6026 .nil) (Tr.node (0) branch5607 .nil)) (Tr.node (0)
    (Tr.node (329815303430079155672823218) branch6591 .nil) (Tr.node (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8994 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-530478395061728395061728397) (Tr.node (-365497076023391812865497076)
    (Tr.node (211505922165820642978003384) branch8164 .nil) (Tr.node (0) branch6206 .nil))
    (Tr.node (0) (Tr.node (248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-190548780487804878048780487) branch7802 .nil) (Tr.node (0) branch4415 .nil))
    (Tr.node (0) (Tr.node (-312500000000000000000000000) branch6593 .nil) (Tr.node (0) branch4629
    branch8777))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8995 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-74404761904761904761904761) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8996 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-499295112781954887218045114) (Tr.node (311609686609686609686609687)
    (Tr.node (251509054325955734406438631) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (0) branch7008 .nil) (Tr.node (0) branch5018 branch8995))) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0)
    branch5338 .nil)) (Tr.node (0) (Tr.node (-349813432835820895522388060) branch5856 .nil)
    (Tr.node (0) branch4413 branch8362))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `785580435878054925673973295`. -/
def branch8997 : Tr ℤ :=
  (Tr.node (785580435878054925673973295) (Tr.node (0) (Tr.node (-384221311475409836065573770)
    (Tr.node (-177556818181818181818181818) branch8166 .nil) (Tr.node (0) branch4528 .nil))
    (Tr.node (0) (Tr.node (0) branch7196 .nil) (Tr.node (0) branch5216 .nil))) (Tr.node (0)
    (Tr.node (-405092592592592592592592593) (Tr.node (262054507337526205450733752) branch5501
    .nil) .nil) (Tr.node (0) (Tr.node (304136253041362530413625304) branch6800 .nil) (Tr.node (0)
    branch4820 branch8779))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8998 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-112815884476534296028880866) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8999 : Tr ℤ :=
  (Tr.node (0) (Tr.node (520033282130056323604710703) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6003 .nil)) (Tr.node (0)
    (Tr.node (-275735294117647058823529412) branch5760 .nil) (Tr.node (0) branch5020
    branch8998))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7122 .nil) (Tr.node (0) branch5409
    .nil)) (Tr.node (0) (Tr.node (-339673913043478260869565217) branch6176 .nil) (Tr.node (0)
    branch4415 branch8583))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `769144463340891912320483751`. -/
def branch9000 : Tr ℤ :=
  (Tr.node (769144463340891912320483751) (Tr.node (434027777777777777777777780) (Tr.node
    (-411184210526315789473684211) (Tr.node (0) branch6499 .nil) (Tr.node (0) branch6209 .nil))
    (Tr.node (0) (Tr.node (-241312741312741312741312741) branch6217 .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778) (Tr.node
    (-297619047619047619047619047) branch7586 .nil) (Tr.node (0) branch5611 .nil)) (Tr.node (0)
    (Tr.node (267094017094017094017094017) branch6597 .nil) (Tr.node (0) .nil branch8457))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9001 : Tr ℤ :=
  (Tr.node (0) (Tr.node (95347063310450038138825324) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9002 : Tr ℤ :=
  (Tr.node (0) (Tr.node (760400313971742543171114602) (Tr.node (-372023809523809523809523809)
    (Tr.node (-172176308539944903581267217) branch7986 .nil) (Tr.node (0) branch5157 .nil))
    (Tr.node (0) (Tr.node (-289351851851851851851851852) .nil .nil) (Tr.node (0) branch4823
    branch9001))) (Tr.node (0) (Tr.node (491352201257861635220125786) (Tr.node
    (308641975308641975308641975) branch6848 .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4417 branch8365))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1429416505444808454415494420`. -/
def branch9003 : Tr ℤ :=
  (Tr.node (-1429416505444808454415494420) (Tr.node (0) (Tr.node (-992965128246489039957530922)
    (Tr.node (-1305527998236331569664903002) branch8771 branch8578) (Tr.node (0) branch8986
    branch8988)) (Tr.node (0) (Tr.node (-788300849978481557428925854) branch8772 branch8990)
    (Tr.node (0) branch8775 branch8992))) (Tr.node (0) (Tr.node (1796211235823854003553727252)
    (Tr.node (-883439998806540159923618572) branch8776 branch8993) (Tr.node (0) branch8994
    branch8996)) (Tr.node (0) (Tr.node (1309269332843894247403019339) branch8997 branch8999)
    (Tr.node (0) branch9000 branch9002))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9004 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-498670212765957446808510640) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) branch5813 .nil) (Tr.node (0) branch6006 .nil)) (Tr.node (0)
    (Tr.node (0) branch6934 .nil) (Tr.node (0) branch5025 .nil))) (Tr.node (0) (Tr.node
    (419628751974723538704581359) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0)
    branch5275 .nil)) (Tr.node (0) (Tr.node (-327797202797202797202797203) branch5464 .nil)
    (Tr.node (0) .nil branch8587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-623005089717046238785369225`. -/
def branch9005 : Tr ℤ :=
  (Tr.node (-623005089717046238785369225) (Tr.node (602324263038548752834467121) (Tr.node
    (359195402298850574712643678) (Tr.node (0) branch8171 .nil) (Tr.node (0) branch6213 .nil))
    (Tr.node (0) (Tr.node (-256147540983606557377049181) branch7202 .nil) .nil)) (Tr.node (0)
    (Tr.node (385802469135802469135802470) (Tr.node (274725274725274725274725274) branch7253
    .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node (217013888888888888888888888)
    branch6049 .nil) (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9006 : Tr ℤ :=
  (Tr.node (0) (Tr.node (595238095238095238095238096) (Tr.node (0) (Tr.node
    (225225225225225225225225225) .nil .nil) (Tr.node (0) branch6009 .nil)) (Tr.node (0) (Tr.node
    (-280688622754491017964071856) branch5422 .nil) (Tr.node (0) .nil branch8872))) (Tr.node (0)
    (Tr.node (456871345029239766081871345) (Tr.node (235404896421845574387947269) branch5880
    .nil) (Tr.node (0) branch5415 .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) .nil
    .nil) (Tr.node (0) branch4421 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9007 : Tr ℤ :=
  (Tr.node (0) (Tr.node (679347826086956521739130437) (Tr.node (324074074074074074074074075)
    (Tr.node (-173611111111111111111111111) branch7196 .nil) (Tr.node (0) branch6011 .nil))
    (Tr.node (0) (Tr.node (228102189781021897810218978) .nil .nil) (Tr.node (0) branch5029
    branch8991))) (Tr.node (0) (Tr.node (347222222222222222222222223) (Tr.node
    (289351851851851851851851851) branch6547 .nil) (Tr.node (0) branch5417 .nil)) (Tr.node (0)
    (Tr.node (0) branch5157 .nil) (Tr.node (0) branch4423 branch8590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `914254590725178960473078125`. -/
def branch9008 : Tr ℤ :=
  (Tr.node (914254590725178960473078125) (Tr.node (635162601626016260162601626) (Tr.node
    (407166123778501628664495114) .nil (Tr.node (0) branch6217 .nil)) (Tr.node (0) (Tr.node
    (228658536585365853658536585) branch7206 .nil) (Tr.node (0) branch5221 .nil))) (Tr.node (0)
    (Tr.node (-439257028112449799196787149) (Tr.node (0) branch7167 .nil) (Tr.node (0) branch4867
    .nil)) (Tr.node (0) (Tr.node (-318877551020408163265306122) branch6604 .nil) (Tr.node (0)
    branch4478 branch8592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9009 : Tr ℤ :=
  (Tr.node (0) (Tr.node (85675119945167923235092529) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9010 : Tr ℤ :=
  (Tr.node (0) (Tr.node (676406926406926406926406928) (Tr.node (-368265993265993265993265994)
    (Tr.node (-275330396475770925110132158) branch5607 .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7014 .nil) (Tr.node (0) .nil branch9009))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-320512820512820512820512820) branch7395 .nil) (Tr.node (0) branch5420
    .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch5682 .nil) (Tr.node (0)
    branch4425 branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-516557197591680350301039957`. -/
def branch9011 : Tr ℤ :=
  (Tr.node (-516557197591680350301039957) (Tr.node (0) (Tr.node (-375000000000000000000000000)
    (Tr.node (-173611111111111111111111111) branch5120 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch5223
    .nil))) (Tr.node (0) (Tr.node (-392025089605734767025089606) (Tr.node
    (-204248366013071895424836601) branch7811 .nil) (Tr.node (0) branch5801 .nil)) (Tr.node (0)
    (Tr.node (0) branch6810 .nil) (Tr.node (0) branch4532 branch8787))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9012 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-520833333333333333333333334) (Tr.node (-310019841269841269841269841)
    (Tr.node (248015873015873015873015873) branch7561 .nil) (Tr.node (0) branch6014 .nil))
    (Tr.node (0) (Tr.node (-270953757225433526011560693) branch7016 .nil) .nil)) (Tr.node (0)
    (Tr.node (-372023809523809523809523811) (Tr.node (228519195612431444241316270) .nil .nil)
    (Tr.node (0) branch4968 .nil)) (Tr.node (0) (Tr.node (-248015873015873015873015873)
    branch6606 .nil) (Tr.node (0) branch4638 branch8595))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9013 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-113843351548269581056466302) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9014 : Tr ℤ :=
  (Tr.node (0) (Tr.node (698953823953823953823953825) (Tr.node (-347222222222222222222222222)
    (Tr.node (0) branch7995 .nil) (Tr.node (0) branch4715 .nil)) (Tr.node (0) (Tr.node
    (-223214285714285714285714286) branch7018 .nil) (Tr.node (0) branch4829 branch9013)))
    (Tr.node (0) (Tr.node (-415157004830917874396135267) (Tr.node (301932367149758454106280193)
    branch7398 .nil) (Tr.node (0) branch5422 .nil)) (Tr.node (0) (Tr.node
    (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-973462301587301587301587304`. -/
def branch9015 : Tr ℤ :=
  (Tr.node (-973462301587301587301587304) (Tr.node (-502558479532163742690058480) (Tr.node (0)
    (Tr.node (219298245614035087719298245) branch8178 .nil) (Tr.node (0) branch6220 .nil))
    (Tr.node (0) (Tr.node (231481481481481481481481482) branch6817 .nil) (Tr.node (0) branch5228
    .nil))) (Tr.node (0) (Tr.node (-409644194756554307116104870) (Tr.node
    (-198412698412698412698412698) branch6176 .nil) (Tr.node (0) branch5805 .nil)) (Tr.node (0)
    (Tr.node (-306372549019607843137254902) .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9016 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-114678899082568807339449541) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9017 : Tr ℤ :=
  (Tr.node (0) (Tr.node (599371693121693121693121696) (Tr.node (-361689814814814814814814815)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5808 .nil)) (Tr.node (0)
    (Tr.node (0) branch6156 .nil) (Tr.node (0) branch4834 branch9016))) (Tr.node (0) (Tr.node
    (-440705128205128205128205129) (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4878 .nil))
    (Tr.node (0) (Tr.node (-363372093023255813953488372) branch6410 .nil) (Tr.node (0) branch4429
    branch8375))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9018 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1595701153530759626912473076) (Tr.node (1483663761452635915833758642)
    (Tr.node (-750139236981342244500139240) branch8782 branch9004) (Tr.node (0) branch9005
    branch9006)) (Tr.node (0) (Tr.node (0) branch8784 branch9007) (Tr.node (0) branch9008
    branch9010))) (Tr.node (0) (Tr.node (-1039524786083668019294561939) (Tr.node (0) branch9011
    branch9012) (Tr.node (0) branch8791 branch9014)) (Tr.node (0) (Tr.node
    (1319443630235731456525376813) branch9015 branch8792) (Tr.node (0) branch8600 branch9017))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9019 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-614872685185185185185185186) (Tr.node (-420403587443946188340807175)
    (Tr.node (195618153364632237871674491) branch8184 .nil) (Tr.node (0) branch6020 .nil))
    (Tr.node (0) (Tr.node (233208955223880597014925373) .nil .nil) (Tr.node (0) branch5037
    .nil))) (Tr.node (0) (Tr.node (341021825396825396825396827) (Tr.node
    (-301204819277108433734939759) branch7599 .nil) (Tr.node (0) branch5621 .nil)) (Tr.node (0)
    (Tr.node (0) branch5436 .nil) (Tr.node (0) branch4458 branch8602))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9020 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-516141141141141141141141143) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) (Tr.node (0) branch6225 .nil)) (Tr.node (0) (Tr.node
    (212585034013605442176870748) branch6897 .nil) (Tr.node (0) branch5020 .nil))) (Tr.node (0)
    (Tr.node (-416666666666666666666666667) (Tr.node (0) branch7819 .nil) (Tr.node (0) branch5501
    .nil)) (Tr.node (0) (Tr.node (-309405940594059405940594059) branch6817 .nil) (Tr.node (0)
    branch4438 branch8644))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9021 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-79821200510855683269476372) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9022 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-480334538878842676311030743) (Tr.node (376506024096385542168674699)
    (Tr.node (0) branch6660 .nil) .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil
    .nil) (Tr.node (0) branch4705 branch9021))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-313283208020050125313283208) branch7367 .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) branch6416 .nil) (Tr.node (0) branch4433 branch8604))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9023 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-112511251125112511251125112) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9024 : Tr ℤ :=
  (Tr.node (0) (Tr.node (644841269841269841269841271) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) branch8003 .nil) (Tr.node (0) branch6023 .nil)) (Tr.node (0)
    (Tr.node (252695417789757412398921833) branch6871 .nil) (Tr.node (0) branch5041 branch9023)))
    (Tr.node (0) (Tr.node (353652263374485596707818931) (Tr.node (162760416666666666666666666)
    branch7602 .nil) (Tr.node (0) branch5624 .nil)) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9025 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (348883572567783094098883573) (Tr.node
    (205930807248764415156507413) branch7110 .nil) .nil) (Tr.node (0) (Tr.node
    (238549618320610687022900763) branch7026 .nil) (Tr.node (0) branch4840 branch8644))) (Tr.node
    (0) (Tr.node (389739229024943310657596373) (Tr.node (308641975308641975308641975) branch5903
    .nil) .nil) (Tr.node (0) (Tr.node (356125356125356125356125356) branch6418 .nil) (Tr.node (0)
    branch4438 branch8381))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9026 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-515109890109890109890109892) (Tr.node (311609686609686609686609687)
    (Tr.node (252525252525252525252525252) branch8006 .nil) (Tr.node (0) branch6026 .nil))
    (Tr.node (0) (Tr.node (0) branch7029 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-434027777777777777777777778) (Tr.node (287356321839080459770114942) branch6788
    .nil) (Tr.node (0) branch4686 .nil)) (Tr.node (0) (Tr.node (316722972972972972972972973)
    branch6616 .nil) (Tr.node (0) .nil branch8608))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9027 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-398936170212765957446808510) (Tr.node
    (144675925925925925925925925) branch7077 .nil) .nil) (Tr.node (0) (Tr.node
    (-258264462809917355371900827) branch7221 .nil) (Tr.node (0) branch5239 .nil))) (Tr.node (0)
    (Tr.node (-426413255360623781676413256) (Tr.node (243664717348927875243664717) branch5921
    .nil) .nil) (Tr.node (0) (Tr.node (313283208020050125313283208) branch6618 .nil) (Tr.node (0)
    branch4654 branch8800))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9028 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-505952380952380952380952383) (Tr.node (384378843788437884378843789)
    (Tr.node (-272331154684095860566448801) .nil .nil) (Tr.node (0) branch6028 .nil)) (Tr.node
    (0) (Tr.node (-283232628398791540785498489) branch7032 .nil) (Tr.node (0) branch4844
    branch8666))) (Tr.node (0) (Tr.node (374455337690631808278867104) (Tr.node (0) branch7412
    .nil) (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (-252016129032258064516129032)
    branch5839 .nil) (Tr.node (0) branch4441 branch8384))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9029 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539684) (Tr.node (301308539944903581267217631)
    (Tr.node (0) branch4764 .nil) (Tr.node (0) branch6031 .nil)) (Tr.node (0) (Tr.node
    (-276548672566371681415929204) branch7034 .nil) (Tr.node (0) branch5045 branch8448)))
    (Tr.node (0) (Tr.node (0) (Tr.node (283446712018140589569160997) branch6209 .nil) (Tr.node
    (0) branch5436 .nil)) (Tr.node (0) (Tr.node (340599455040871934604904632) branch5880 .nil)
    (Tr.node (0) branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9030 : Tr ℤ :=
  (Tr.node (0) (Tr.node (548245614035087719298245614) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) branch8195 .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch6606 .nil) .nil)) (Tr.node (0) (Tr.node
    (-447341513292433537832310839) (Tr.node (223613595706618962432915921) branch7607 .nil)
    (Tr.node (0) branch5630 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6622
    .nil) (Tr.node (0) .nil branch8611))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9031 : Tr ℤ :=
  (Tr.node (0) (Tr.node (85910652920962199312714776) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9032 : Tr ℤ :=
  (Tr.node (0) (Tr.node (725676072898295120517342741) (Tr.node (-373931623931623931623931625)
    (Tr.node (-277161862527716186252771618) branch8011 .nil) (Tr.node (0) branch5822 .nil))
    (Tr.node (0) (Tr.node (0) branch6827 .nil) (Tr.node (0) branch4848 branch9031))) (Tr.node (0)
    (Tr.node (505952380952380952380952381) (Tr.node (268817204301075268817204301) .nil .nil)
    (Tr.node (0) branch5212 .nil)) (Tr.node (0) (Tr.node (340909090909090909090909091) branch6425
    .nil) (Tr.node (0) branch4445 branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1932572266008227770458730363`. -/
def branch9033 : Tr ℤ :=
  (Tr.node (-1932572266008227770458730363) (Tr.node (2367845324927980365857051342) (Tr.node
    (1488058801017232833649270064) (Tr.node (1170634920634920634920634921) branch8794 branch9019)
    (Tr.node (0) branch9020 branch9022)) (Tr.node (0) (Tr.node (1084327770183033340928077776)
    branch8606 branch9024) (Tr.node (0) branch8797 branch9025))) (Tr.node (0) (Tr.node
    (1800264361703835625832268301) (Tr.node (1053968570415938836991468574) branch8799 branch9026)
    (Tr.node (0) branch9027 branch9028)) (Tr.node (0) (Tr.node (-1001840060011805164159734798)
    branch8803 branch9029) (Tr.node (0) branch9030 branch9032))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9034 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-504032258064516129032258066) (Tr.node (-325520833333333333333333334)
    (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node
    (0) (Tr.node (-268624641833810888252148997) branch6425 .nil) (Tr.node (0) branch5048 .nil)))
    (Tr.node (0) (Tr.node (413359788359788359788359789) .nil (Tr.node (0) branch5634 .nil))
    (Tr.node (0) (Tr.node (315656565656565656565656565) .nil .nil) (Tr.node (0) branch4657
    branch8614))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9035 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-113533151680290644868301544) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9036 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-714521919879062736205593350) (Tr.node (324074074074074074074074075)
    (Tr.node (203252032520325203252032520) branch7578 .nil) (Tr.node (0) branch5020 .nil))
    (Tr.node (0) (Tr.node (-281531531531531531531531532) .nil .nil) (Tr.node (0) branch5050
    branch9035))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7419 .nil) (Tr.node (0) branch5441
    .nil)) (Tr.node (0) (Tr.node (0) branch6430 .nil) (Tr.node (0) branch4448 branch8393))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9037 : Tr ℤ :=
  (Tr.node (0) (Tr.node (84516565246788370520622041) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9038 : Tr ℤ :=
  (Tr.node (0) (Tr.node (546647230320699708454810496) (Tr.node (315656565656565656565656566)
    (Tr.node (0) branch6833 .nil) (Tr.node (0) branch6037 .nil)) (Tr.node (0) (Tr.node (0)
    branch7040 .nil) (Tr.node (0) .nil branch9037))) (Tr.node (0) (Tr.node
    (444932998324958123953098828) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0)
    branch5275 .nil)) (Tr.node (0) (Tr.node (281531531531531531531531532) branch6626 .nil)
    (Tr.node (0) .nil branch8616))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `891479276895943562610229280`. -/
def branch9039 : Tr ℤ :=
  (Tr.node (891479276895943562610229280) (Tr.node (578703703703703703703703705) (Tr.node
    (-409388646288209606986899564) .nil (Tr.node (0) branch6237 .nil)) (Tr.node (0) (Tr.node
    (218531468531468531468531469) branch7232 .nil) (Tr.node (0) branch5249 .nil))) (Tr.node (0)
    (Tr.node (-441919191919191919191919192) (Tr.node (-234962406015037593984962406) branch6367
    .nil) .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch5856 .nil) (Tr.node
    (0) branch4662 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9040 : Tr ℤ :=
  (Tr.node (0) (Tr.node (100000000000000000000000000) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9041 : Tr ℤ :=
  (Tr.node (0) (Tr.node (575396825396825396825396827) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) branch7581 .nil) (Tr.node (0) branch5037 .nil)) (Tr.node (0)
    (Tr.node (274122807017543859649122807) branch6325 .nil) (Tr.node (0) branch4856 branch9040)))
    (Tr.node (0) (Tr.node (-430764411027568922305764411) (Tr.node (-224014336917562724014336917)
    branch7422 .nil) (Tr.node (0) branch4834 .nil)) (Tr.node (0) (Tr.node
    (-359195402298850574712643678) .nil .nil) (Tr.node (0) branch4450 branch8397))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9042 : Tr ℤ :=
  (Tr.node (0) (Tr.node (661375661375661375661375663) (Tr.node (-362769485903814262023217248)
    (Tr.node (-210437710437710437710437710) branch6383 .nil) (Tr.node (0) branch6040 .nil))
    (Tr.node (0) (Tr.node (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859
    .nil))) (Tr.node (0) (Tr.node (-492680180180180180180180181) (Tr.node
    (277777777777777777777777777) branch7426 .nil) (Tr.node (0) branch5278 .nil)) (Tr.node (0)
    (Tr.node (326655052264808362369337979) branch6046 .nil) (Tr.node (0) .nil branch8401))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `755759479717813051146384481`. -/
def branch9043 : Tr ℤ :=
  (Tr.node (755759479717813051146384481) (Tr.node (-591856060606060606060606060) (Tr.node
    (372023809523809523809523810) (Tr.node (0) branch8204 .nil) (Tr.node (0) branch6243 .nil))
    (Tr.node (0) (Tr.node (234962406015037593984962406) .nil .nil) (Tr.node (0) branch5254
    .nil))) (Tr.node (0) (Tr.node (440140845070422535211267606) (Tr.node
    (-288683602771362586605080831) branch6159 .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4666 branch8818))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9044 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-113122171945701357466063348) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9045 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-468474426807760141093474429) (Tr.node (373357228195937873357228196)
    (Tr.node (-268817204301075268817204301) branch8021 .nil) (Tr.node (0) branch5532 .nil))
    (Tr.node (0) (Tr.node (0) branch7047 .nil) (Tr.node (0) .nil branch9044))) (Tr.node (0)
    (Tr.node (369623655913978494623655916) (Tr.node (233644859813084112149532710) branch7204
    .nil) (Tr.node (0) branch5447 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947369)
    branch6300 .nil) (Tr.node (0) branch4456 branch8620))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9046 : Tr ℤ :=
  (Tr.node (0) (Tr.node (715540047436599160737091774) (Tr.node (-377806563039723661485319517)
    (Tr.node (0) branch7839 .nil) (Tr.node (0) branch5832 .nil)) (Tr.node (0) (Tr.node
    (274122807017543859649122807) branch6843 .nil) (Tr.node (0) branch4528 branch8515))) (Tr.node
    (0) (Tr.node (-444121447028423772609819122) (Tr.node (-324675324675324675324675324) .nil
    .nil) (Tr.node (0) branch5449 .nil)) (Tr.node (0) (Tr.node (-301932367149758454106280193)
    branch6438 .nil) (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9047 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2669616230300349194837134486) (Tr.node (-913156711868386691117141537)
    (Tr.node (-1364019314780005569479253694) branch8807 branch9034) (Tr.node (0) branch8808
    branch9036)) (Tr.node (0) (Tr.node (-749350001386342238472564290) branch8810 branch9038)
    (Tr.node (0) branch9039 branch9041))) (Tr.node (0) (Tr.node (-1328058497115149558243377552)
    (Tr.node (-756768815979342295131768818) branch8814 branch8815) (Tr.node (0) branch8817
    branch9042)) (Tr.node (0) (Tr.node (0) branch9043 branch9045) (Tr.node (0) branch8820
    branch9046))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-603331244778613199665831248`. -/
def branch9048 : Tr ℤ :=
  (Tr.node (-603331244778613199665831248) (Tr.node (0) (Tr.node (325520833333333333333333333)
    (Tr.node (189107413010590015128593040) branch8208 .nil) (Tr.node (0) branch6247 .nil))
    (Tr.node (0) (Tr.node (-255102040816326530612244898) branch7240 .nil) (Tr.node (0) branch5259
    .nil))) (Tr.node (0) (Tr.node (392025089605734767025089606) (Tr.node
    (-231481481481481481481481481) branch7843 .nil) .nil) (Tr.node (0) (Tr.node
    (308641975308641975308641975) branch6217 .nil) (Tr.node (0) .nil branch8824))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9049 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-91107871720116618075801749) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9050 : Tr ℤ :=
  (Tr.node (0) (Tr.node (612289186507936507936507938) (Tr.node (-325520833333333333333333334)
    (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch6049 .nil)) (Tr.node (0)
    (Tr.node (-279433681073025335320417287) branch7051 .nil) (Tr.node (0) branch4878
    branch9049))) (Tr.node (0) (Tr.node (376918859649122807017543861) (Tr.node (0) branch6156
    .nil) .nil) (Tr.node (0) (Tr.node (318877551020408163265306122) branch6443 .nil) (Tr.node (0)
    branch4462 branch8626))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9051 : Tr ℤ :=
  (Tr.node (0) (Tr.node (106022052586938083121289228) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9052 : Tr ℤ :=
  (Tr.node (0) (Tr.node (667735042735042735042735043) (Tr.node (-338360402165506573859242073)
    (Tr.node (0) branch8025 .nil) .nil) (Tr.node (0) (Tr.node (262605042016806722689075630)
    branch7053 .nil) (Tr.node (0) branch4977 branch9051))) (Tr.node (0) (Tr.node
    (419061302681992337164750958) (Tr.node (-306748466257668711656441717) branch6900 .nil)
    (Tr.node (0) branch5646 .nil)) (Tr.node (0) (Tr.node (-277777777777777777777777777)
    branch6273 .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9053 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-81380208333333333333333333) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9054 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-603563103563103563103563105) (Tr.node (-347222222222222222222222222)
    (Tr.node (-274423710208562019758507135) branch6367 .nil) (Tr.node (0) branch5839 .nil))
    (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4501 branch9053))) (Tr.node (0)
    (Tr.node (0) (Tr.node (306372549019607843137254901) .nil .nil) (Tr.node (0) branch5454 .nil))
    (Tr.node (0) (Tr.node (0) branch6445 .nil) (Tr.node (0) branch4467 branch8413))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9055 : Tr ℤ :=
  (Tr.node (0) (Tr.node (473484848484848484848484850) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) branch8028 .nil) (Tr.node (0) branch6053 .nil)) (Tr.node (0)
    (Tr.node (235552763819095477386934674) .nil .nil) (Tr.node (0) branch5063 .nil))) (Tr.node
    (0) (Tr.node (335038986354775828460038987) (Tr.node (227686703096539162112932604) branch5880
    .nil) (Tr.node (0) branch4510 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687831)
    .nil .nil) (Tr.node (0) branch4675 branch8629))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9056 : Tr ℤ :=
  (Tr.node (0) (Tr.node (94696969696969696969696969) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9057 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-358312858312858312858312859) (Tr.node (0) branch8030 .nil)
    (Tr.node (0) branch5640 .nil)) (Tr.node (0) (Tr.node (258264462809917355371900827) branch7058
    .nil) (Tr.node (0) branch4573 branch9056))) (Tr.node (0) (Tr.node
    (465029761904761904761904763) (Tr.node (-316055625790139064475347661) branch7228 .nil) .nil)
    (Tr.node (0) (Tr.node (-325520833333333333333333333) branch5813 .nil) (Tr.node (0) branch4441
    branch8416))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9058 : Tr ℤ :=
  (Tr.node (0) (Tr.node (84631008801624915368991198) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9059 : Tr ℤ :=
  (Tr.node (0) (Tr.node (421626984126984126984126985) (Tr.node (324074074074074074074074075)
    (Tr.node (-267379679144385026737967914) branch7298 .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) (Tr.node (0) branch5066 branch9058))) (Tr.node (0)
    (Tr.node (0) (Tr.node (270562770562770562770562770) branch7635 .nil) .nil) (Tr.node (0)
    (Tr.node (-340290381125226860254083485) branch6450 .nil) (Tr.node (0) branch4471
    branch8631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-579868097473731276548177960`. -/
def branch9060 : Tr ℤ :=
  (Tr.node (-579868097473731276548177960) (Tr.node (-610853909465020576131687243) (Tr.node
    (385802469135802469135802469) (Tr.node (193798449612403100775193798) branch8216 .nil) .nil)
    (Tr.node (0) (Tr.node (-263713080168776371308016878) .nil .nil) (Tr.node (0) branch5068
    .nil))) (Tr.node (0) (Tr.node (-445973496432212028542303772) (Tr.node
    (-224014336917562724014336917) branch7637 .nil) (Tr.node (0) branch5653 .nil)) (Tr.node (0)
    (Tr.node (0) branch6642 .nil) (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9061 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-114521300961978928080622995) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9062 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (399106002554278416347381865) (Tr.node
    (263713080168776371308016877) branch8034 .nil) (Tr.node (0) branch5847 .nil)) (Tr.node (0)
    (Tr.node (267857142857142857142857143) branch5464 .nil) (Tr.node (0) .nil branch9061)))
    (Tr.node (0) (Tr.node (-435678073510773130544993663) (Tr.node (241779497098646034816247582)
    branch5120 .nil) (Tr.node (0) branch5458 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4474
    branch8419))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9063 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1510031989938016347989800722) (Tr.node (1420282576925518482446856518)
    (Tr.node (-818846056941295036533131773) branch8823 branch8625) (Tr.node (0) branch9048
    branch9050)) (Tr.node (0) (Tr.node (1150814747305975376150814751) branch8827 branch9052)
    (Tr.node (0) branch8830 branch9054))) (Tr.node (0) (Tr.node (1806240523427512293517099516)
    (Tr.node (1136092624579466684729842628) branch8415 branch9055) (Tr.node (0) branch8833
    branch9057)) (Tr.node (0) (Tr.node (1426080556768605014219049310) branch8835 branch9059)
    (Tr.node (0) branch9060 branch9062))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9064 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-253182870370370370370370371) (Tr.node
    (-183823529411764705882352941) branch8219 .nil) (Tr.node (0) branch6058 .nil)) (Tr.node (0)
    (Tr.node (-202922077922077922077922078) branch7061 .nil) (Tr.node (0) branch4501 .nil)))
    (Tr.node (0) (Tr.node (-363756613756613756613756614) (Tr.node (-302297460701330108827085852)
    branch7642 .nil) .nil) (Tr.node (0) (Tr.node (328083989501312335958005249) branch6646 .nil)
    (Tr.node (0) branch4682 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9065 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) branch8221 .nil)
    (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (246710526315789473684210526) branch7250
    .nil) (Tr.node (0) branch5271 .nil))) (Tr.node (0) (Tr.node (394144144144144144144144145)
    (Tr.node (-181159420289855072463768115) branch6233 .nil) (Tr.node (0) branch5658 .nil))
    (Tr.node (0) (Tr.node (-310945273631840796019900497) .nil .nil) (Tr.node (0) .nil
    branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9066 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-443817878028404344193817879) (Tr.node (365497076023391812865497076)
    (Tr.node (221631205673758865248226950) branch8038 .nil) (Tr.node (0) branch6063 .nil))
    (Tr.node (0) (Tr.node (-274524158125915080527086383) branch7065 .nil) .nil)) (Tr.node (0)
    (Tr.node (434027777777777777777777778) (Tr.node (-217013888888888888888888888) branch5880
    .nil) (Tr.node (0) branch4651 .nil)) (Tr.node (0) (Tr.node (294811320754716981132075471)
    branch6650 .nil) (Tr.node (0) branch4478 branch8636))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9067 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-114311842706904435299497027) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9068 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-789734753550543024227234754) (Tr.node (-369198312236286919831223629)
    (Tr.node (0) branch8040 .nil) .nil) (Tr.node (0) (Tr.node (271739130434782608695652174)
    branch6470 .nil) (Tr.node (0) branch4882 branch9067))) (Tr.node (0) (Tr.node
    (389739229024943310657596373) (Tr.node (-231481481481481481481481481) branch7444 .nil)
    (Tr.node (0) branch5464 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687830)
    branch5157 .nil) (Tr.node (0) branch4480 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9069 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-113895216400911161731207289) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9070 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-587139617751862649821833497) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) branch7586 .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (-217013888888888888888888889) branch6049 .nil) (Tr.node (0) branch4885
    branch9069))) (Tr.node (0) (Tr.node (461497890295358649789029536) (Tr.node
    (238095238095238095238095238) branch7448 .nil) (Tr.node (0) branch4955 .nil)) (Tr.node (0)
    (Tr.node (322164948453608247422680413) .nil .nil) (Tr.node (0) branch4485 branch8430))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9071 : Tr ℤ :=
  (Tr.node (0) (Tr.node (109649122807017543859649122) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9072 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-662667410714285714285714287) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) branch8045 .nil) (Tr.node (0) branch4796 .nil)) (Tr.node (0)
    (Tr.node (-277777777777777777777777778) .nil .nil) (Tr.node (0) branch4817 branch9071)))
    (Tr.node (0) (Tr.node (-393757159221076746849942728) (Tr.node (0) branch7651 .nil) (Tr.node
    (0) branch5469 .nil)) (Tr.node (0) (Tr.node (0) branch6461 .nil) (Tr.node (0) .nil
    branch8642))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9073 : Tr ℤ :=
  (Tr.node (0) (Tr.node (62003968253968253968253968) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9074 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-552829274203320004846722405) (Tr.node (-289351851851851851851851853)
    (Tr.node (231481481481481481481481481) branch7859 .nil) .nil) (Tr.node (0) (Tr.node
    (291375291375291375291375291) branch5449 .nil) (Tr.node (0) branch4609 branch9073))) (Tr.node
    (0) (Tr.node (0) (Tr.node (-324254215304798962386511024) branch7451 .nil) (Tr.node (0)
    branch5471 .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch5930 .nil)
    (Tr.node (0) .nil branch8435))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9075 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1509905297790916922659164235) (Tr.node (-793602210880119968675217229)
    (Tr.node (986805845632600018564930849) branch8840 branch9064) (Tr.node (0) branch9065
    branch8425)) (Tr.node (0) (Tr.node (0) branch8426 branch9066) (Tr.node (0) branch8843
    branch9068))) (Tr.node (0) (Tr.node (0) (Tr.node (1073349013316118579276474016) branch8845
    branch8846) (Tr.node (0) branch8226 branch9070)) (Tr.node (0) (Tr.node
    (-853457072836165729689862606) branch8848 branch9072) (Tr.node (0) branch8849 branch9074))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9076 : Tr ℤ :=
  (Tr.node (0) (Tr.node (593932748538011695906432749) (Tr.node (350729517396184062850729517)
    (Tr.node (252525252525252525252525252) branch7783 .nil) .nil) (Tr.node (0) (Tr.node
    (-267475035663338088445078459) branch7073 .nil) .nil)) (Tr.node (0) (Tr.node
    (400641025641025641025641026) (Tr.node (165343915343915343915343915) branch7657 .nil)
    (Tr.node (0) branch5344 .nil)) (Tr.node (0) (Tr.node (312500000000000000000000000) branch6660
    .nil) (Tr.node (0) branch4694 branch8648))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9077 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-113378684807256235827664399) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9078 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-663442460317460317460317461) (Tr.node (325520833333333333333333334)
    (Tr.node (0) branch7345 .nil) (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node (0)
    branch7075 .nil) (Tr.node (0) branch5081 branch9077))) (Tr.node (0) (Tr.node
    (374455337690631808278867104) (Tr.node (-313676286072772898368883312) branch7455 .nil)
    (Tr.node (0) branch5477 .nil)) (Tr.node (0) (Tr.node (-300480769230769230769230769)
    branch5449 .nil) (Tr.node (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9079 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-89031339031339031339031339) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9080 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-612124282337048294495103008) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5865 .nil)) (Tr.node (0) (Tr.node
    (250668449197860962566844920) branch7079 .nil) (Tr.node (0) branch4895 branch9079))) (Tr.node
    (0) (Tr.node (0) (Tr.node (0) branch7458 .nil) (Tr.node (0) branch5482 .nil)) (Tr.node (0)
    (Tr.node (-357142857142857142857142857) branch6470 .nil) (Tr.node (0) branch4448
    branch8443))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-512142178808845475512142180`. -/
def branch9081 : Tr ℤ :=
  (Tr.node (-512142178808845475512142180) (Tr.node (424382716049382716049382717) (Tr.node
    (-374251497005988023952095808) (Tr.node (-246791707798617966436327739) branch8445 .nil)
    (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (247524752475247524752475247) branch5880
    .nil) .nil)) (Tr.node (0) (Tr.node (-361689814814814814814814815) (Tr.node
    (-282485875706214689265536723) branch7867 .nil) (Tr.node (0) branch5867 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch6875 .nil) (Tr.node (0) .nil branch8858))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9082 : Tr ℤ :=
  (Tr.node (0) (Tr.node (645661157024793388429752067) (Tr.node (-333714721586575133485888635)
    (Tr.node (144675925925925925925925925) branch7776 .nil) (Tr.node (0) branch6079 .nil))
    (Tr.node (0) (Tr.node (254065040650406504065040650) .nil .nil) (Tr.node (0) branch4730
    .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523811) (Tr.node (0) branch6932 .nil)
    (Tr.node (0) branch5672 .nil)) (Tr.node (0) (Tr.node (0) branch5436 .nil) (Tr.node (0)
    branch4701 branch8655))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9083 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-81699346405228758169934640) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9084 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-688932980599647266313932982) (Tr.node (-360082304526748971193415638)
    (Tr.node (257731958762886597938144329) branch8055 .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch6425 .nil) (Tr.node (0) branch4897 branch9083))) (Tr.node
    (0) (Tr.node (0) (Tr.node (263713080168776371308016877) branch7462 .nil) .nil) (Tr.node (0)
    (Tr.node (-351782363977485928705440900) branch6174 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `764198908730158730158730161`. -/
def branch9085 : Tr ℤ :=
  (Tr.node (764198908730158730158730161) (Tr.node (-588037634408602150537634408) (Tr.node
    (337230215827338129496402878) (Tr.node (0) branch6396 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-253036437246963562753036437) branch7265 .nil) (Tr.node (0) branch5292
    .nil))) (Tr.node (0) (Tr.node (-408496732026143790849673204) (Tr.node (0) branch6614 .nil)
    (Tr.node (0) branch5869 .nil)) (Tr.node (0) (Tr.node (-284090909090909090909090909)
    branch6878 .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9086 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-459956709956709956709956712) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) branch8057 .nil) (Tr.node (0) branch6083 .nil)) (Tr.node (0)
    (Tr.node (-276957163958641063515509601) branch7085 .nil) (Tr.node (0) branch5089
    branch8629))) (Tr.node (0) (Tr.node (-391069397042093287827076224) (Tr.node
    (-219298245614035087719298245) branch6470 .nil) (Tr.node (0) branch4891 .nil)) (Tr.node (0)
    (Tr.node (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4495 branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9087 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-96006144393241167434715821) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9088 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (400641025641025641025641026) (Tr.node
    (207986688851913477537437603) branch7872 .nil) (Tr.node (0) branch5872 .nil)) (Tr.node (0)
    (Tr.node (-290697674418604651162790697) .nil .nil) (Tr.node (0) branch4900 branch9087)))
    (Tr.node (0) (Tr.node (486111111111111111111111112) (Tr.node (295508274231678486997635933)
    branch7466 .nil) .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) branch6473 .nil)
    (Tr.node (0) branch4497 branch8448))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1679970081626777785913149460`. -/
def branch9089 : Tr ℤ :=
  (Tr.node (-1679970081626777785913149460) (Tr.node (2225374490864401342387412635) (Tr.node
    (1525950114950213433296536378) (Tr.node (0) branch8852 branch9076) (Tr.node (0) branch8854
    branch9078)) (Tr.node (0) (Tr.node (-725113499236306253850113504) branch8856 branch8651)
    (Tr.node (0) branch8857 branch9080))) (Tr.node (0) (Tr.node (-1012841744213611721225972364)
    (Tr.node (-821136961901609369335287910) branch9081 branch9082) (Tr.node (0) branch8861
    branch9084)) (Tr.node (0) (Tr.node (0) branch9085 branch9086) (Tr.node (0) branch8863
    branch9088))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9090 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-506756756756756756756756759) (Tr.node (315656565656565656565656566)
    (Tr.node (253036437246963562753036437) branch8240 .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) branch7088 .nil) (Tr.node (0) branch4813 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-303030303030303030303030303) branch7666 .nil) (Tr.node (0) branch5678
    .nil)) (Tr.node (0) (Tr.node (0) branch5380 .nil) (Tr.node (0) branch4584 branch8662))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `820059891240446796002351560`. -/
def branch9091 : Tr ℤ :=
  (Tr.node (820059891240446796002351560) (Tr.node (0) (Tr.node (378024193548387096774193548)
    (Tr.node (-175070028011204481792717086) branch7571 .nil) (Tr.node (0) branch6278 .nil))
    (Tr.node (0) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch5297
    .nil))) (Tr.node (0) (Tr.node (368265993265993265993265994) (Tr.node
    (277777777777777777777777777) branch7877 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6675
    .nil) (Tr.node (0) branch4710 branch8865))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9092 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-113584734211721944570649704) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9093 : Tr ℤ :=
  (Tr.node (0) (Tr.node (558035714285714285714285716) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) branch8061 .nil) (Tr.node (0) branch6070 .nil))
    (Tr.node (0) (Tr.node (-281954887218045112781954887) branch6779 .nil) (Tr.node (0) .nil
    branch9092))) (Tr.node (0) (Tr.node (-407769869513641755634638199) (Tr.node
    (-205592105263157894736842105) .nil .nil) (Tr.node (0) branch5223 .nil)) (Tr.node (0)
    (Tr.node (328947368421052631578947369) branch6478 .nil) (Tr.node (0) branch4501
    branch8454))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-645077475434618291761148905`. -/
def branch9094 : Tr ℤ :=
  (Tr.node (-645077475434618291761148905) (Tr.node (0) (Tr.node (-289351851851851851851851852)
    (Tr.node (-249750249750249750249750249) branch6504 .nil) (Tr.node (0) branch6280 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4445 .nil))) (Tr.node (0) (Tr.node
    (-391604010025062656641604010) (Tr.node (-286368843069873997709049255) .nil .nil) (Tr.node
    (0) branch4724 .nil)) (Tr.node (0) (Tr.node (-303889789303079416531604538) branch6882 .nil)
    (Tr.node (0) branch4905 branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9095 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-112764997744700045105999097) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9096 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-343137254901960784313725491) (Tr.node
    (200000000000000000000000000) branch6176 .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0)
    (Tr.node (240384615384615384615384615) branch7092 .nil) (Tr.node (0) branch4942 branch9095)))
    (Tr.node (0) (Tr.node (-385802469135802469135802470) (Tr.node (257201646090534979423868312)
    branch7670 .nil) .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch5768 .nil)
    (Tr.node (0) branch4503 branch8664))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9097 : Tr ℤ :=
  (Tr.node (0) (Tr.node (102880658436213991769547325) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9098 : Tr ℤ :=
  (Tr.node (0) (Tr.node (612745098039215686274509805) (Tr.node (360438292964244521337946944)
    (Tr.node (-264550264550264550264550264) .nil .nil) (Tr.node (0) branch6090 .nil)) (Tr.node
    (0) (Tr.node (-208333333333333333333333333) branch5436 .nil) (Tr.node (0) branch5098
    branch9097))) (Tr.node (0) (Tr.node (353652263374485596707818931) (Tr.node (0) branch7568
    .nil) (Tr.node (0) branch5682 .nil)) (Tr.node (0) (Tr.node (-334224598930481283422459893)
    branch6679 .nil) (Tr.node (0) branch4505 branch8668))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9099 : Tr ℤ :=
  (Tr.node (0) (Tr.node (477430555555555555555555556) (Tr.node (389408099688473520249221183)
    (Tr.node (0) branch8249 .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0) (Tr.node
    (222156398104265402843601896) branch7274 .nil) .nil)) (Tr.node (0) (Tr.node
    (385802469135802469135802470) (Tr.node (216637781629116117850953206) branch7178 .nil)
    (Tr.node (0) branch5883 .nil)) (Tr.node (0) (Tr.node (256147540983606557377049181) branch6888
    .nil) (Tr.node (0) branch4713 branch8874))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9100 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-471384205856255545696539487) (Tr.node (-349720223820943245403677059)
    (Tr.node (224014336917562724014336917) branch6233 .nil) (Tr.node (0) branch6046 .nil))
    (Tr.node (0) (Tr.node (0) branch7097 .nil) (Tr.node (0) branch5102 branch8393))) (Tr.node (0)
    (Tr.node (434027777777777777777777777) (Tr.node (-312109862671660424469413233) .nil .nil)
    (Tr.node (0) branch5278 .nil)) (Tr.node (0) (Tr.node (-344036697247706422018348624) .nil
    .nil) (Tr.node (0) branch4510 branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9101 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-114836931557188791915480018) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9102 : Tr ℤ :=
  (Tr.node (0) (Tr.node (664555352055352055352055354) (Tr.node (0) (Tr.node
    (262054507337526205450733752) branch7277 .nil) .nil) (Tr.node (0) (Tr.node
    (267094017094017094017094017) branch6891 .nil) (Tr.node (0) branch4867 branch9101))) (Tr.node
    (0) (Tr.node (409226190476190476190476192) (Tr.node (0) branch6476 .nil) (Tr.node (0)
    branch4959 .nil)) (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0)
    branch4335 branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9103 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2943228363798855792955111207) (Tr.node (0) (Tr.node
    (-867941051459056999223204211) branch8451 branch9090) (Tr.node (0) branch9091 branch9093))
    (Tr.node (0) (Tr.node (-767626830688448146727992689) branch9094 branch9096) (Tr.node (0)
    branch8868 branch8458))) (Tr.node (0) (Tr.node (-1275452439152995026997479274) (Tr.node
    (-1508953943751876082703150376) branch8870 branch9098) (Tr.node (0) branch8873 branch8462))
    (Tr.node (0) (Tr.node (-883961134461241897332555240) branch9099 branch9100) (Tr.node (0)
    branch8876 branch9102))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-568004979769685652038593216`. -/
def branch9104 : Tr ℤ :=
  (Tr.node (-568004979769685652038593216) (Tr.node (-448467058056099151989562949) (Tr.node
    (304878048780487804878048780) (Tr.node (-244259892525647288715192965) branch5120 .nil)
    (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch7477 .nil) (Tr.node (0)
    branch4584 .nil))) (Tr.node (0) (Tr.node (-351914414414414414414414415) (Tr.node
    (-279173646007816862088218872) .nil .nil) (Tr.node (0) branch5887 .nil)) (Tr.node (0)
    (Tr.node (-293197810789679437060203284) branch6894 .nil) (Tr.node (0) branch4914
    branch8744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `793650793650793650793650796`. -/
def branch9105 : Tr ℤ :=
  (Tr.node (793650793650793650793650796) (Tr.node (477430555555555555555555556) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) branch6300 .nil) (Tr.node (0) branch6293 .nil))
    (Tr.node (0) (Tr.node (239463601532567049808429119) branch5695 .nil) (Tr.node (0) branch5309
    .nil))) (Tr.node (0) (Tr.node (443262411347517730496453901) (Tr.node
    (217013888888888888888888888) branch7887 .nil) (Tr.node (0) branch5889 .nil)) (Tr.node (0)
    (Tr.node (269396551724137931034482759) .nil .nil) (Tr.node (0) .nil branch8879))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9106 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-112435349673937485945581290) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9107 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-534188034188034188034188034) (Tr.node (0) (Tr.node (0) branch8071 .nil)
    (Tr.node (0) branch6101 .nil)) (Tr.node (0) (Tr.node (-272727272727272727272727273) .nil
    .nil) (Tr.node (0) .nil branch9106))) (Tr.node (0) (Tr.node (-377539813289401427786930260)
    (Tr.node (229779411764705882352941176) branch7685 .nil) (Tr.node (0) branch5691 .nil))
    (Tr.node (0) (Tr.node (-335120643431635388739946380) branch4905 .nil) (Tr.node (0) branch4514
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9108 : Tr ℤ :=
  (Tr.node (0) (Tr.node (95020904599011782592170277) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9109 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720796130952380952380952383) (Tr.node (-365039632874426366291197330)
    (Tr.node (0) branch8073 .nil) (Tr.node (0) branch5894 .nil)) (Tr.node (0) (Tr.node
    (-286041189931350114416475972) branch5493 .nil) (Tr.node (0) branch4642 branch9108)))
    (Tr.node (0) (Tr.node (-488281250000000000000000000) (Tr.node (295159386068476977567886658)
    branch7482 .nil) (Tr.node (0) branch5501 .nil)) (Tr.node (0) (Tr.node
    (-328947368421052631578947368) branch6491 .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9110 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-510899182561307901907356948) (Tr.node (289351851851851851851851853)
    (Tr.node (218722659667541557305336832) branch8259 .nil) (Tr.node (0) branch6104 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node
    (-434027777777777777777777778) (Tr.node (292397660818713450292397660) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-330396475770925110132158590) branch6098 .nil) (Tr.node (0) branch4724
    branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-655045351473922902494331068`. -/
def branch9111 : Tr ℤ :=
  (Tr.node (-655045351473922902494331068) (Tr.node (-620039682539682539682539683) (Tr.node
    (-297619047619047619047619047) (Tr.node (0) branch8261 .nil) (Tr.node (0) branch6298 .nil))
    (Tr.node (0) (Tr.node (-257731958762886597938144330) branch7283 .nil) (Tr.node (0) branch5316
    .nil))) (Tr.node (0) (Tr.node (-424551188743328481319747696) (Tr.node
    (267094017094017094017094017) branch7891 .nil) (Tr.node (0) branch5695 .nil)) (Tr.node (0)
    (Tr.node (-289351851851851851851851851) branch6693 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9112 : Tr ℤ :=
  (Tr.node (0) (Tr.node (107758620689655172413793103) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9113 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) branch5891 .nil)
    .nil) (Tr.node (0) (Tr.node (246710526315789473684210526) branch6312 .nil) (Tr.node (0)
    branch5114 branch9112))) (Tr.node (0) (Tr.node (-409958258795468097793679190) (Tr.node
    (-196540880503144654088050314) branch7485 .nil) (Tr.node (0) branch4929 .nil)) (Tr.node (0)
    (Tr.node (-350140056022408963585434174) .nil .nil) (Tr.node (0) branch4441 branch8470))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9114 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-112841345068833220491988264) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9115 : Tr ℤ :=
  (Tr.node (0) (Tr.node (617825255102040816326530614) (Tr.node (-344352617079889807162534436)
    (Tr.node (-189393939393939393939393939) branch8077 .nil) (Tr.node (0) branch5856 .nil))
    (Tr.node (0) (Tr.node (-223214285714285714285714286) .nil .nil) (Tr.node (0) branch5116
    branch9114))) (Tr.node (0) (Tr.node (-387760857304004512126339538) (Tr.node
    (-309597523219814241486068111) .nil .nil) (Tr.node (0) branch5506 .nil)) (Tr.node (0)
    (Tr.node (0) branch6696 .nil) (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1163401124338624338624338628`. -/
def branch9116 : Tr ℤ :=
  (Tr.node (-1163401124338624338624338628) (Tr.node (-469924812030075187969924812) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) (Tr.node (0)
    branch5887 .nil)) (Tr.node (0) (Tr.node (219298245614035087719298245) branch6932 .nil)
    (Tr.node (0) branch4966 .nil))) (Tr.node (0) (Tr.node (-337577160493827160493827161) (Tr.node
    (0) branch6705 .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node
    (-321336760925449871465295630) branch6698 .nil) (Tr.node (0) branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9117 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-636970655420839922684941136) (Tr.node (398089171974522292993630573)
    (Tr.node (-276701715550636413945766463) branch8077 .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) branch6176 .nil) (Tr.node (0) branch4923 branch8416))) (Tr.node
    (0) (Tr.node (0) (Tr.node (281531531531531531531531531) branch7488 .nil) (Tr.node (0)
    branch5508 .nil)) (Tr.node (0) (Tr.node (344669117647058823529411764) branch6495 .nil)
    (Tr.node (0) .nil branch8474))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1985995964311184006477146970`. -/
def branch9118 : Tr ℤ :=
  (Tr.node (-1985995964311184006477146970) (Tr.node (-1560176639586217693684198407) (Tr.node (0)
    (Tr.node (1078180114638447971781305116) branch9104 branch8675) (Tr.node (0) branch9105
    branch8677)) (Tr.node (0) (Tr.node (0) branch8882 branch9107) (Tr.node (0) branch8883
    branch9109))) (Tr.node (0) (Tr.node (1827784322440683234151725118) (Tr.node
    (1218323586744639376218323587) branch8885 branch9110) (Tr.node (0) branch9111 branch9113))
    (Tr.node (0) (Tr.node (-884681576720217626280251199) branch8887 branch9115) (Tr.node (0)
    branch9116 branch9117))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9119 : Tr ℤ :=
  (Tr.node (0) (Tr.node (578703703703703703703703705) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) branch8267 .nil) (Tr.node (0) branch6109 .nil)) (Tr.node (0)
    (Tr.node (-268048606147248034310221587) branch7108 .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (334062196307094266277939748) (Tr.node (226449275362318840579710144)
    branch7696 .nil) (Tr.node (0) branch5701 .nil)) (Tr.node (0) (Tr.node
    (272925764192139737991266376) .nil .nil) (Tr.node (0) branch4730 branch8683))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9120 : Tr ℤ :=
  (Tr.node (0) (Tr.node (99206349206349206349206349) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9121 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (202922077922077922077922077) branch8081 .nil) (Tr.node (0) branch6112 .nil)) (Tr.node (0)
    (Tr.node (263713080168776371308016878) branch7110 .nil) (Tr.node (0) branch4918 branch9120)))
    (Tr.node (0) (Tr.node (367254273504273504273504275) (Tr.node (-314267756128221244500314267)
    branch4759 .nil) .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil)
    (Tr.node (0) .nil branch8686))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9122 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-77160493827160493827160493) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9123 : Tr ℤ :=
  (Tr.node (0) (Tr.node (654186795491143317230273752) (Tr.node (-341130604288499025341130605)
    (Tr.node (0) branch8083 .nil) .nil) (Tr.node (0) (Tr.node (274122807017543859649122807)
    branch7112 .nil) (Tr.node (0) branch4560 branch9122))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) branch7699 .nil) (Tr.node (0) branch5508 .nil)) (Tr.node (0)
    (Tr.node (-337533753375337533753375338) branch6703 .nil) (Tr.node (0) branch4524
    branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `822961760461760461760461764`. -/
def branch9124 : Tr ℤ :=
  (Tr.node (822961760461760461760461764) (Tr.node (651041666666666666666666667) (Tr.node
    (372023809523809523809523810) (Tr.node (137061403508771929824561403) branch6512 .nil)
    (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-262054507337526205450733753) .nil
    .nil) (Tr.node (0) branch5327 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-296384113811499703615886188) branch6563 .nil) (Tr.node (0) branch5705 .nil)) (Tr.node (0)
    (Tr.node (0) branch6705 .nil) (Tr.node (0) branch4735 branch8689))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9125 : Tr ℤ :=
  (Tr.node (0) (Tr.node (105977108944467994913098770) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9126 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-618706263867554190134835298) (Tr.node (-361689814814814814814814815)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0)
    (Tr.node (239463601532567049808429119) branch7114 .nil) (Tr.node (0) .nil branch9125)))
    (Tr.node (0) (Tr.node (-428348909657320872274143303) (Tr.node (240384615384615384615384615)
    branch7496 .nil) (Tr.node (0) branch5515 .nil)) (Tr.node (0) (Tr.node
    (-279017857142857142857142857) branch6499 .nil) (Tr.node (0) branch4526 branch8480))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-518793375936233079090221949`. -/
def branch9127 : Tr ℤ :=
  (Tr.node (-518793375936233079090221949) (Tr.node (520833333333333333333333334) (Tr.node
    (-375375375375375375375375375) (Tr.node (205761316872427983539094650) branch8482 .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7122 .nil) (Tr.node (0) branch5329
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) branch7898 .nil)
    (Tr.node (0) branch5910 .nil)) (Tr.node (0) (Tr.node (276141384388807069219440354) branch6914
    .nil) (Tr.node (0) .nil branch8896))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9128 : Tr ℤ :=
  (Tr.node (0) (Tr.node (651041666666666666666666667) (Tr.node (-334864140834290088021431305)
    (Tr.node (0) branch6504 .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node
    (-195312500000000000000000000) branch7116 .nil) (Tr.node (0) branch5127 .nil))) (Tr.node (0)
    (Tr.node (-372628726287262872628726288) (Tr.node (292397660818713450292397660) branch7703
    .nil) .nil) (Tr.node (0) (Tr.node (332446808510638297872340425) branch6707 .nil) (Tr.node (0)
    branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9129 : Tr ℤ :=
  (Tr.node (0) (Tr.node (85382513661202185792349726) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9130 : Tr ℤ :=
  (Tr.node (0) (Tr.node (539434523809523809523809525) (Tr.node (-361420900454357703428335399)
    (Tr.node (238549618320610687022900763) branch8088 .nil) (Tr.node (0) branch5536 .nil))
    (Tr.node (0) (Tr.node (0) branch7119 .nil) (Tr.node (0) branch4929 branch9129))) (Tr.node (0)
    (Tr.node (481204710144927536231884058) (Tr.node (306372549019607843137254901) .nil .nil)
    (Tr.node (0) branch5518 .nil)) (Tr.node (0) (Tr.node (0) branch6502 .nil) (Tr.node (0)
    branch4528 branch8485))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-680735024327989152109755126`. -/
def branch9131 : Tr ℤ :=
  (Tr.node (-680735024327989152109755126) (Tr.node (0) (Tr.node (-387797311271975180972078594)
    (Tr.node (188253012048192771084337349) branch8077 .nil) (Tr.node (0) branch6314 .nil))
    (Tr.node (0) (Tr.node (-253549695740365111561866126) branch7298 .nil) (Tr.node (0) branch4764
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-288184438040345821325648414) branch7903 .nil)
    .nil) (Tr.node (0) (Tr.node (-254065040650406504065040650) branch6916 .nil) (Tr.node (0)
    branch4741 branch8900))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9132 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-89605734767025089605734767) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9133 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-464176496286588029707295764) (Tr.node (-338203463203463203463203463)
    .nil (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (266714082503556187766714082)
    branch7122 .nil) (Tr.node (0) branch5130 branch9132))) (Tr.node (0) (Tr.node
    (445156695156695156695156695) (Tr.node (0) branch7705 .nil) (Tr.node (0) branch5521 .nil))
    (Tr.node (0) (Tr.node (312500000000000000000000000) branch6504 .nil) (Tr.node (0) branch4530
    branch8693))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-687095825984714873603762495`. -/
def branch9134 : Tr ℤ :=
  (Tr.node (-687095825984714873603762495) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) branch8278 .nil) (Tr.node (0) branch6316 .nil))
    (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132
    .nil))) (Tr.node (0) (Tr.node (482253086419753086419753086) (Tr.node
    (276854928017718715393133997) branch7707 .nil) (Tr.node (0) branch5116 .nil)) (Tr.node (0)
    (Tr.node (282379518072289156626506024) .nil .nil) (Tr.node (0) .nil branch8695))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9135 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-376344086021505376344086022) (Tr.node
    (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch5914 .nil)) (Tr.node (0)
    (Tr.node (279017857142857142857142857) .nil .nil) (Tr.node (0) branch4933 branch9071)))
    (Tr.node (0) (Tr.node (410692951015531660692951017) (Tr.node (269687162891046386192017259)
    branch5930 .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch5130 .nil)
    (Tr.node (0) branch4532 branch8488))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9136 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-887398187998316921625711112) (Tr.node
    (1050885677736006683375104430) branch8477 branch9119) (Tr.node (0) branch8891 branch9121))
    (Tr.node (0) (Tr.node (-829938613513931118286835168) branch8893 branch9123) (Tr.node (0)
    branch9124 branch9126))) (Tr.node (0) (Tr.node (1835680942942182274502638985) (Tr.node
    (1108452197111344981019166485) branch9127 branch9128) (Tr.node (0) branch8899 branch9130))
    (Tr.node (0) (Tr.node (1314173394710233278427958683) branch9131 branch9133) (Tr.node (0)
    branch9134 branch9135))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-613010355657414480943892710`. -/
def branch9137 : Tr ℤ :=
  (Tr.node (-613010355657414480943892710) (Tr.node (-607638888888888888888888889) (Tr.node
    (372023809523809523809523810) (Tr.node (189393939393939393939393939) branch8281 .nil)
    (Tr.node (0) branch6319 .nil)) (Tr.node (0) (Tr.node (223214285714285714285714286) .nil .nil)
    (Tr.node (0) branch4749 .nil))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (-220458553791887125220458553) branch7908 .nil) (Tr.node (0) branch5713 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4746 branch8905))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9138 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-113352981183405123554749489) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9139 : Tr ℤ :=
  (Tr.node (0) (Tr.node (443817878028404344193817879) (Tr.node (-347222222222222222222222222)
    (Tr.node (-270124257158292814694759589) branch7676 .nil) (Tr.node (0) branch6121 .nil))
    (Tr.node (0) (Tr.node (-280059746079163554891710232) branch6337 .nil) (Tr.node (0) .nil
    branch9138))) (Tr.node (0) (Tr.node (444613821138211382113821139) (Tr.node
    (234962406015037593984962406) branch6176 .nil) (Tr.node (0) branch5528 .nil)) (Tr.node (0)
    (Tr.node (288018433179723502304147466) branch6512 .nil) (Tr.node (0) branch4536
    branch8699))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9140 : Tr ℤ :=
  (Tr.node (0) (Tr.node (93738282714660667416572928) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9141 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (317719680464778503994190270) (Tr.node
    (-165343915343915343915343915) branch8095 .nil) (Tr.node (0) branch6123 .nil)) (Tr.node (0)
    (Tr.node (-273522975929978118161925602) branch6934 .nil) (Tr.node (0) branch5139
    branch9140))) (Tr.node (0) (Tr.node (430440771349862258953168045) (Tr.node
    (-307314074984634296250768285) branch7713 .nil) .nil) (Tr.node (0) (Tr.node
    (336021505376344086021505376) .nil .nil) (Tr.node (0) branch4538 branch8701))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9142 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-321502057613168724279835391) (Tr.node
    (-263296471827277514481305950) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (260416666666666666666666667) branch7130 .nil) (Tr.node (0) branch5142 .nil)))
    (Tr.node (0) (Tr.node (-370220786214324178782983308) .nil (Tr.node (0) branch5717 .nil))
    (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6718 .nil) (Tr.node (0) branch4530
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9143 : Tr ℤ :=
  (Tr.node (0) (Tr.node (691964285714285714285714287) (Tr.node (-359638306617344841759145088)
    (Tr.node (204248366013071895424836601) branch8099 .nil) (Tr.node (0) branch6128 .nil))
    (Tr.node (0) .nil (Tr.node (0) .nil branch8371))) (Tr.node (0) (Tr.node
    (-412912912912912912912912913) (Tr.node (-248015873015873015873015873) branch7509 .nil)
    (Tr.node (0) branch5536 .nil)) (Tr.node (0) (Tr.node (0) branch6519 .nil) (Tr.node (0)
    branch4542 branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9144 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (385802469135802469135802469)
    (Tr.node (-250626566416040100250626566) .nil .nil) (Tr.node (0) branch6327 .nil)) (Tr.node
    (0) (Tr.node (210437710437710437710437710) branch5930 .nil) .nil)) (Tr.node (0) (Tr.node
    (-407925407925407925407925409) (Tr.node (-201612903225806451612903225) branch7915 .nil) .nil)
    (Tr.node (0) (Tr.node (279017857142857142857142857) branch5921 .nil) (Tr.node (0) branch4942
    branch8916))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9145 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-78320802005012531328320802) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9146 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-458567112645662494605092794) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) branch8101 .nil) (Tr.node (0) branch5436 .nil))
    (Tr.node (0) (Tr.node (0) branch7132 .nil) (Tr.node (0) branch4817 branch9145))) (Tr.node (0)
    (Tr.node (-409915123456790123456790124) (Tr.node (-310366232153941651148355058) .nil .nil)
    (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (0) branch5265 .nil) (Tr.node (0)
    branch4545 branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3503623629929524287847663863`. -/
def branch9147 : Tr ℤ :=
  (Tr.node (3503623629929524287847663863) (Tr.node (-1378522453187312651003696869) (Tr.node (0)
    (Tr.node (0) branch8904 branch8698) (Tr.node (0) branch9137 branch9139)) (Tr.node (0)
    (Tr.node (-717145219024918273038573795) branch8908 branch9141) (Tr.node (0) branch8911
    branch8496))) (Tr.node (0) (Tr.node (1760079881008000180589042589) (Tr.node
    (1084978795368049754014666300) branch8913 branch9142) (Tr.node (0) branch8915 branch9143))
    (Tr.node (0) (Tr.node (-904086816367518121904086818) branch9144 branch9146) (Tr.node (0)
    branch8919 branch8502))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1018931878306878306878306882`. -/
def branch9148 : Tr ℤ :=
  (Tr.node (-1018931878306878306878306882) (Tr.node (477430555555555555555555556) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0)
    branch6332 .nil)) (Tr.node (0) (Tr.node (-257025359835503769705277587) branch7316 .nil)
    (Tr.node (0) branch5346 .nil))) (Tr.node (0) (Tr.node (-422093584177520501688374337) .nil
    (Tr.node (0) branch5727 .nil)) (Tr.node (0) (Tr.node (-234962406015037593984962406)
    branch6934 .nil) (Tr.node (0) branch4757 branch8829))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9149 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-70861678004535147392290249) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9150 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-494416007445323406235458353) (Tr.node (-356125356125356125356125357)
    (Tr.node (-204248366013071895424836601) branch4764 .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) branch6925 .nil) (Tr.node (0) branch5151 branch9149))) (Tr.node
    (0) (Tr.node (0) (Tr.node (297619047619047619047619047) branch7519 .nil) (Tr.node (0)
    branch4560 .nil)) (Tr.node (0) (Tr.node (304383116883116883116883117) branch6527 .nil)
    (Tr.node (0) branch4551 branch8507))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-642020236214549010757541566`. -/
def branch9151 : Tr ℤ :=
  (Tr.node (-642020236214549010757541566) (Tr.node (567574786324786324786324787) (Tr.node
    (360576923076923076923076923) (Tr.node (0) branch8509 .nil) (Tr.node (0) branch6334 .nil))
    (Tr.node (0) (Tr.node (306372549019607843137254901) branch7318 .nil) (Tr.node (0) branch4675
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (250000000000000000000000000) branch7920 .nil)
    (Tr.node (0) branch5930 .nil)) (Tr.node (0) (Tr.node (303398058252427184466019417) branch6936
    .nil) (Tr.node (0) branch4949 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9152 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-447745469869363674673409189) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch8106 .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0)
    (Tr.node (0) branch6897 .nil) (Tr.node (0) branch5153 .nil))) (Tr.node (0) (Tr.node
    (363756613756613756613756614) (Tr.node (-212585034013605442176870748) branch7726 .nil)
    (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node (-338753387533875338753387534) .nil
    .nil) (Tr.node (0) branch4553 branch8709))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-666437209804556743332253539`. -/
def branch9153 : Tr ℤ :=
  (Tr.node (-666437209804556743332253539) (Tr.node (-578703703703703703703703705) (Tr.node
    (390625000000000000000000000) (Tr.node (-257864878803506962351727694) branch7335 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch7320 .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (247279920870425321463897131) .nil .nil) (Tr.node (0)
    branch5730 .nil)) (Tr.node (0) (Tr.node (-320239111870196413321947054) branch6730 .nil)
    (Tr.node (0) branch4759 branch8711))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9154 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-114390299702585220773278425) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9155 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) branch8108 .nil)
    (Tr.node (0) branch5933 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0)
    branch4951 branch9154))) (Tr.node (0) (Tr.node (-431575643440050219711236662) (Tr.node
    (-321543408360128617363344051) branch6934 .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) branch6530 .nil) (Tr.node (0) branch4555 branch8511))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9156 : Tr ℤ :=
  (Tr.node (0) (Tr.node (110035211267605633802816901) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9157 : Tr ℤ :=
  (Tr.node (0) (Tr.node (699759070294784580498866214) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) (Tr.node (0) branch6140 .nil)) (Tr.node (0)
    (Tr.node (260416666666666666666666667) .nil .nil) (Tr.node (0) branch4955 branch9156)))
    (Tr.node (0) (Tr.node (-418951858622790981109079830) (Tr.node (0) branch7525 .nil) (Tr.node
    (0) branch5546 .nil)) (Tr.node (0) (Tr.node (337837837837837837837837838) branch6533 .nil)
    (Tr.node (0) .nil branch8515))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9158 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-113147770988911518443086671) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9159 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-682043650793650793650793651) (Tr.node (-349301397205588822355289422)
    (Tr.node (0) branch8114 .nil) (Tr.node (0) branch6143 .nil)) (Tr.node (0) (Tr.node
    (-278396436525612472160356347) branch7142 .nil) (Tr.node (0) branch4675 branch9158)))
    (Tr.node (0) (Tr.node (363756613756613756613756614) (Tr.node (259605399792315680166147455)
    .nil .nil) (Tr.node (0) branch4966 .nil)) (Tr.node (0) (Tr.node (343406593406593406593406593)
    branch6535 .nil) (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9160 : Tr ℤ :=
  (Tr.node (0) (Tr.node (86088154269972451790633608) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9161 : Tr ℤ :=
  (Tr.node (0) (Tr.node (647597001763668430335097004) (Tr.node (357434640522875816993464053)
    (Tr.node (268528464017185821697099892) branch7903 .nil) (Tr.node (0) branch5940 .nil))
    (Tr.node (0) (Tr.node (0) branch6942 .nil) (Tr.node (0) branch4959 branch9160))) (Tr.node (0)
    (Tr.node (0) (Tr.node (305250305250305250305250305) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-365141187925998052580331061) branch4914 .nil) (Tr.node (0) branch4560 branch8518))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9162 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1712071909039854857634303702) (Tr.node (-1012761091839662247152118165)
    (Tr.node (-782753986415313646434927902) branch8922 branch8708) (Tr.node (0) branch9148
    branch9150)) (Tr.node (0) (Tr.node (-1665143872060904224646914711) branch9151 branch9152)
    (Tr.node (0) branch9153 branch9155))) (Tr.node (0) (Tr.node (1945411649917955039749088444)
    (Tr.node (-764412945433679085991685678) branch8925 branch8926) (Tr.node (0) branch8927
    branch9157)) (Tr.node (0) (Tr.node (1511283867303073584907201209) branch8929 branch9159)
    (Tr.node (0) branch8930 branch9161))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9163 : Tr ℤ :=
  (Tr.node (0) (Tr.node (84345479082321187584345479) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9164 : Tr ℤ :=
  (Tr.node (0) (Tr.node (496031746031746031746031748) (Tr.node (-338753387533875338753387534)
    (Tr.node (-265251989389920424403183023) .nil .nil) (Tr.node (0) branch6151 .nil)) (Tr.node
    (0) (Tr.node (0) branch7147 .nil) (Tr.node (0) branch5162 branch9163))) (Tr.node (0) (Tr.node
    (-395275297619047619047619048) (Tr.node (-306936771025168815224063842) .nil .nil) (Tr.node
    (0) branch5741 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6744 .nil)
    (Tr.node (0) branch4566 branch8722))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9165 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-114129194247888609906414060) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9166 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-605680868838763575605680870) (Tr.node (0) (Tr.node
    (251004016064257028112449799) branch8119 .nil) (Tr.node (0) branch5946 .nil)) (Tr.node (0)
    (Tr.node (-286478227654698242933537051) .nil .nil) (Tr.node (0) branch4966 branch9165)))
    (Tr.node (0) (Tr.node (397858796296296296296296298) (Tr.node (-208333333333333333333333333)
    .nil .nil) (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (296208530805687203791469194)
    .nil .nil) (Tr.node (0) branch4568 branch8526))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9167 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-332573166096541239072595971) (Tr.node
    (-171703296703296703296703296) branch7962 .nil) (Tr.node (0) branch6153 .nil)) (Tr.node (0)
    (Tr.node (-269978401727861771058315335) branch6833 .nil) .nil)) (Tr.node (0) (Tr.node
    (344094094094094094094094095) (Tr.node (-248015873015873015873015873) branch6998 .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6748 .nil) (Tr.node (0) branch4589
    branch8724))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1067157186948853615520282190`. -/
def branch9168 : Tr ℤ :=
  (Tr.node (-1067157186948853615520282190) (Tr.node (-534188034188034188034188035) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node
    (0) (Tr.node (-186011904761904761904761905) branch7338 .nil) (Tr.node (0) branch4885 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-204248366013071895424836601) branch7077 .nil) (Tr.node
    (0) branch5746 .nil)) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil .nil)
    (Tr.node (0) branch4776 branch8941))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9169 : Tr ℤ :=
  (Tr.node (0) (Tr.node (106428267347807577692635163) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9170 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539684) (Tr.node (369385342789598108747044917)
    (Tr.node (257997936016511867905056759) branch8124 .nil) (Tr.node (0) branch6159 .nil))
    (Tr.node (0) (Tr.node (-276344878408253500368459838) branch6831 .nil) (Tr.node (0) .nil
    branch9169))) (Tr.node (0) (Tr.node (353652263374485596707818931) (Tr.node (0) branch7744
    .nil) (Tr.node (0) branch5559 .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333)
    branch6547 .nil) (Tr.node (0) branch4573 branch8726))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-583980637172126533828661492`. -/
def branch9171 : Tr ℤ :=
  (Tr.node (-583980637172126533828661492) (Tr.node (432027649769585253456221200) (Tr.node
    (390625000000000000000000000) (Tr.node (215331610680447889750215331) branch6547 .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) branch7341 .nil) (Tr.node (0) branch5164
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) branch7581 .nil)
    (Tr.node (0) branch5288 .nil)) (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil)
    (Tr.node (0) branch4779 branch8728))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9172 : Tr ℤ :=
  (Tr.node (0) (Tr.node (768849206349206349206349207) (Tr.node (325520833333333333333333334)
    (Tr.node (0) branch7335 .nil) (Tr.node (0) branch5952 .nil)) (Tr.node (0) (Tr.node
    (-217013888888888888888888889) branch6934 .nil) (Tr.node (0) branch4973 branch8735)))
    (Tr.node (0) (Tr.node (-436507936507936507936507937) (Tr.node (304878048780487804878048780)
    branch7539 .nil) .nil) (Tr.node (0) (Tr.node (361271676300578034682080924) branch6549 .nil)
    (Tr.node (0) branch4576 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9173 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2190120338906766608983540647) (Tr.node (0) (Tr.node
    (1079164304610733182161753593) branch8933 branch8719) (Tr.node (0) branch8934 branch8721))
    (Tr.node (0) (Tr.node (1144749500012657907394749502) branch8935 branch9164) (Tr.node (0)
    branch8309 branch9166))) (Tr.node (0) (Tr.node (-1313021716632191665442090686) (Tr.node
    (1086905088241436925647451966) branch8939 branch9167) (Tr.node (0) branch9168 branch8122))
    (Tr.node (0) (Tr.node (0) branch8944 branch9170) (Tr.node (0) branch9171 branch9172))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9174 : Tr ℤ :=
  (Tr.node (0) (Tr.node (601851851851851851851851854) (Tr.node (313620071684587813620071685)
    (Tr.node (239463601532567049808429118) branch8315 .nil) (Tr.node (0) branch5891 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch5167 .nil))) (Tr.node (0) (Tr.node
    (421626984126984126984126985) (Tr.node (251762336354481369587109768) branch7749 .nil)
    (Tr.node (0) branch5752 .nil)) (Tr.node (0) (Tr.node (-328659070990359333917616126)
    branch5695 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9175 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (344669117647058823529411764) (Tr.node
    (-157828282828282828282828282) branch6934 .nil) (Tr.node (0) branch6352 .nil)) (Tr.node (0)
    (Tr.node (244140625000000000000000000) branch7345 .nil) (Tr.node (0) branch5372 .nil)))
    (Tr.node (0) (Tr.node (449640287769784172661870504) (Tr.node (-291205591147350029120559114)
    branch7943 .nil) .nil) (Tr.node (0) (Tr.node (-281531531531531531531531531) branch6962 .nil)
    (Tr.node (0) branch4782 branch8949))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9176 : Tr ℤ :=
  (Tr.node (0) (Tr.node (108506944444444444444444444) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9177 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-491215903837263060564031441) (Tr.node (380170316301703163017031630)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch6163 .nil)) (Tr.node
    (0) (Tr.node (-212585034013605442176870748) branch7155 .nil) (Tr.node (0) branch5169
    branch9176))) (Tr.node (0) (Tr.node (-405604719764011799410029500) (Tr.node (0) branch7544
    .nil) .nil) (Tr.node (0) (Tr.node (-348189415041782729805013928) branch6555 .nil) (Tr.node
    (0) branch4580 branch8535))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9178 : Tr ℤ :=
  (Tr.node (0) (Tr.node (106837606837606837606837606) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9179 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606986215538847117794486216) (Tr.node (-325520833333333333333333333)
    (Tr.node (0) branch4764 .nil) (Tr.node (0) branch6166 .nil)) (Tr.node (0) (Tr.node
    (-274725274725274725274725275) .nil .nil) (Tr.node (0) branch5171 branch9178))) (Tr.node (0)
    (Tr.node (-383863763260748185371300949) (Tr.node (269396551724137931034482758) branch5760
    .nil) (Tr.node (0) branch4914 .nil)) (Tr.node (0) (Tr.node (337837837837837837837837837)
    branch5157 .nil) (Tr.node (0) branch4582 .nil))))

end TernaryGoldbach.MinorArcs.SmallG2
