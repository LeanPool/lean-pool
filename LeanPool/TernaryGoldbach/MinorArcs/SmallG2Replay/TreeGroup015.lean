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
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8100 : Tr ℤ :=
  (Tr.node (0) (Tr.node (691964285714285714285714287) (Tr.node (-462392108508014796547472256)
    (Tr.node (204248366013071895424836601) branch8099 .nil) (Tr.node (0) branch6128 .nil)) .nil)
    (Tr.node (0) (Tr.node (-412912912912912912912912913) (Tr.node (-248015873015873015873015873)
    branch7509 .nil) (Tr.node (0) branch5536 .nil)) (Tr.node (0) (Tr.node (0) branch6519 .nil)
    (Tr.node (0) branch4542 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-127713920817369093231162196`. -/
def branch8101 : Tr ℤ :=
  (Tr.node (-127713920817369093231162196) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8102 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-566465256797583081570996980) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) branch8101 .nil) (Tr.node (0) branch5436 .nil))
    (Tr.node (0) (Tr.node (0) branch7132 .nil) (Tr.node (0) branch4817 .nil))) (Tr.node (0)
    (Tr.node (-482253086419753086419753086) (Tr.node (-310366232153941651148355058) .nil .nil)
    (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (0) branch5265 .nil) (Tr.node (0)
    branch4545 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8103 : Tr ℤ :=
  (Tr.node (0) (Tr.node (637755102040816326530612247) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) branch7676 .nil) (Tr.node (0) branch5926 .nil)) (Tr.node (0)
    (Tr.node (277777777777777777777777778) branch5695 .nil) (Tr.node (0) branch4945 .nil)))
    (Tr.node (0) (Tr.node (-434027777777777777777777778) (Tr.node (242248062015503875968992248)
    branch7513 .nil) (Tr.node (0) branch4749 .nil)) (Tr.node (0) (Tr.node
    (-362318840579710144927536232) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3716163172816830216691078406`. -/
def branch8104 : Tr ℤ :=
  (Tr.node (3716163172816830216691078406) (Tr.node (-1712106874965422828356294358) (Tr.node (0)
    (Tr.node (0) branch7907 branch7711) (Tr.node (0) branch8093 branch8094)) (Tr.node (0)
    (Tr.node (-831614083493782741903042659) branch7712 branch8096) (Tr.node (0) branch7716
    branch8097))) (Tr.node (0) (Tr.node (1962032545977121732343647564) (Tr.node
    (1167650753040007425972338257) branch7912 branch7131) (Tr.node (0) branch8098 branch8100))
    (Tr.node (0) (Tr.node (-839272001552703307089272004) branch7916 branch8102) (Tr.node (0)
    branch7721 branch8103))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8105 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-610749185667752442996742671) (Tr.node (-457875457875457875457875458)
    (Tr.node (-204248366013071895424836601) branch4764 .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) branch6925 .nil) (Tr.node (0) branch5151 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (297619047619047619047619047) branch7519 .nil) (Tr.node (0) branch4560
    .nil)) (Tr.node (0) (Tr.node (304383116883116883116883117) branch6527 .nil) (Tr.node (0)
    branch4551 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-79516539440203562340966921`. -/
def branch8106 : Tr ℤ :=
  (Tr.node (-79516539440203562340966921) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8107 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553097345132743362831858409) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch8106 .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0)
    (Tr.node (0) branch6897 .nil) (Tr.node (0) branch5153 .nil))) (Tr.node (0) (Tr.node
    (462962962962962962962962963) (Tr.node (-212585034013605442176870748) branch7726 .nil)
    (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node (-338753387533875338753387534) .nil
    .nil) (Tr.node (0) branch4553 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-129567245400362788287121015`. -/
def branch8108 : Tr ℤ :=
  (Tr.node (-129567245400362788287121015) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8109 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) branch8108 .nil)
    (Tr.node (0) branch5933 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0)
    branch4951 .nil))) (Tr.node (0) (Tr.node (-431575643440050219711236662) (Tr.node
    (-321543408360128617363344051) branch6934 .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) branch6530 .nil) (Tr.node (0) branch4555 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `819105054302422723475355055`. -/
def branch8110 : Tr ℤ :=
  (Tr.node (819105054302422723475355055) (Tr.node (536941580756013745704467355) (Tr.node (0)
    (Tr.node (226449275362318840579710144) .nil .nil) (Tr.node (0) branch6337 .nil)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) branch7523 .nil) (Tr.node (0) branch5351 .nil)))
    (Tr.node (0) (Tr.node (343946540880503144654088051) (Tr.node (0) branch7922 .nil) (Tr.node
    (0) branch5935 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466) .nil .nil) (Tr.node
    (0) branch4953 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-126935770500126935770500126`. -/
def branch8111 : Tr ℤ :=
  (Tr.node (-126935770500126935770500126) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8112 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-528169014084507042253521129) (Tr.node (-432525951557093425605536332)
    (Tr.node (250000000000000000000000000) branch8111 .nil) (Tr.node (0) branch6098 .nil))
    (Tr.node (0) (Tr.node (271739130434782608695652173) branch5760 .nil) .nil)) (Tr.node (0)
    (Tr.node (-456871345029239766081871345) (Tr.node (267094017094017094017094017) branch7730
    .nil) (Tr.node (0) branch5733 .nil)) (Tr.node (0) (Tr.node (277777777777777777777777778)
    branch6732 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8113 : Tr ℤ :=
  (Tr.node (0) (Tr.node (637755102040816326530612246) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) (Tr.node (0) branch6140 .nil)) (Tr.node (0)
    (Tr.node (260416666666666666666666667) .nil .nil) (Tr.node (0) branch4955 .nil))) (Tr.node
    (0) (Tr.node (-418951858622790981109079830) (Tr.node (0) branch7525 .nil) (Tr.node (0)
    branch5546 .nil)) (Tr.node (0) (Tr.node (337837837837837837837837838) branch6533 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `118652112007593735168485999`. -/
def branch8114 : Tr ℤ :=
  (Tr.node (118652112007593735168485999) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8115 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-749684343434343434343434343) (Tr.node (-449101796407185628742514970)
    (Tr.node (0) branch8114 .nil) (Tr.node (0) branch6143 .nil)) (Tr.node (0) (Tr.node
    (-371195248700816629547141796) branch7142 .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0)
    (Tr.node (462962962962962962962962963) (Tr.node (259605399792315680166147455) .nil .nil)
    (Tr.node (0) branch4966 .nil)) (Tr.node (0) (Tr.node (343406593406593406593406593) branch6535
    .nil) (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8116 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047621) (Tr.node (357434640522875816993464053)
    (Tr.node (268528464017185821697099892) branch7903 .nil) (Tr.node (0) branch5940 .nil))
    (Tr.node (0) (Tr.node (0) branch6942 .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (305250305250305250305250305) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-365141187925998052580331061) branch4914 .nil) (Tr.node (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8117 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1780609565977412433515377113) (Tr.node (-1079547065488380993910080609)
    (Tr.node (-806590752242926155969634234) branch7919 branch7725) (Tr.node (0) branch7518
    branch8105)) (Tr.node (0) (Tr.node (-1729444283583537969502881789) branch7921 branch8107)
    (Tr.node (0) branch7321 branch8109))) (Tr.node (0) (Tr.node (1954453895288325410119458815)
    (Tr.node (-999447271377095938499447276) branch8110 branch8112) (Tr.node (0) branch7732
    branch8113)) (Tr.node (0) (Tr.node (1537685557011214905951748060) branch7926 branch8115)
    (Tr.node (0) branch7734 branch8116))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8118 : Tr ℤ :=
  (Tr.node (0) (Tr.node (737028301886792452830188680) (Tr.node (-452352231604342581423401689)
    (Tr.node (148809523809523809523809523) branch7962 .nil) (Tr.node (0) branch5169 .nil))
    (Tr.node (0) (Tr.node (325520833333333333333333333) .nil .nil) (Tr.node (0) branch5159
    .nil))) (Tr.node (0) (Tr.node (543478260869565217391304348) (Tr.node
    (300480769230769230769230769) branch7531 .nil) (Tr.node (0) branch5552 .nil)) (Tr.node (0)
    (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4564 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `96899224806201550387596899`. -/
def branch8119 : Tr ℤ :=
  (Tr.node (96899224806201550387596899) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8120 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-532581453634085213032581455) (Tr.node (0) (Tr.node
    (251004016064257028112449799) branch8119 .nil) (Tr.node (0) branch5946 .nil)) (Tr.node (0)
    (Tr.node (-286478227654698242933537051) .nil .nil) (Tr.node (0) branch4966 .nil))) (Tr.node
    (0) (Tr.node (397858796296296296296296298) (Tr.node (-208333333333333333333333333) .nil .nil)
    (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil)
    (Tr.node (0) branch4568 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8121 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-427594070695553021664766248) (Tr.node
    (-171703296703296703296703296) branch7962 .nil) (Tr.node (0) branch6153 .nil)) (Tr.node (0)
    (Tr.node (-359971202303815694744420446) branch6833 .nil) .nil)) (Tr.node (0) (Tr.node
    (437937937937937937937937938) (Tr.node (-248015873015873015873015873) branch6998 .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6748 .nil) (Tr.node (0) branch4589
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8122 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-504271476032273374466065498) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) branch7172 .nil) (Tr.node (0) branch6156 .nil)) (Tr.node (0)
    (Tr.node (282805429864253393665158371) branch5760 .nil) (Tr.node (0) branch4597 .nil)))
    (Tr.node (0) (Tr.node (-482253086419753086419753086) (Tr.node (303030303030303030303030303)
    branch6504 .nil) (Tr.node (0) branch5557 .nil)) (Tr.node (0) (Tr.node
    (-350795135640785781103835360) branch5648 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-584591560201316298877274490`. -/
def branch8123 : Tr ℤ :=
  (Tr.node (-584591560201316298877274490) (Tr.node (574945887445887445887445888) (Tr.node
    (320512820512820512820512821) .nil (Tr.node (0) branch6049 .nil)) (Tr.node (0) (Tr.node
    (-336700336700336700336700336) .nil .nil) (Tr.node (0) branch5367 .nil))) (Tr.node (0)
    (Tr.node (-406787540678754067875406788) (Tr.node (0) branch7939 .nil) (Tr.node (0) branch5705
    .nil)) (Tr.node (0) (Tr.node (0) branch6957 .nil) (Tr.node (0) branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-83556149732620320855614973`. -/
def branch8124 : Tr ℤ :=
  (Tr.node (-83556149732620320855614973) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8125 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-694444444444444444444444445) (Tr.node (443262411347517730496453900)
    (Tr.node (257997936016511867905056759) branch8124 .nil) (Tr.node (0) branch6159 .nil))
    (Tr.node (0) (Tr.node (-368459837877671333824613117) branch6831 .nil) .nil)) (Tr.node (0)
    (Tr.node (450102880658436213991769548) (Tr.node (0) branch7744 .nil) (Tr.node (0) branch5559
    .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) branch6547 .nil) (Tr.node (0)
    branch4573 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8126 : Tr ℤ :=
  (Tr.node (0) (Tr.node (768849206349206349206349207) (Tr.node (325520833333333333333333334)
    (Tr.node (0) branch7335 .nil) (Tr.node (0) branch5952 .nil)) (Tr.node (0) (Tr.node
    (-217013888888888888888888889) branch6934 .nil) (Tr.node (0) branch4973 .nil))) (Tr.node (0)
    (Tr.node (-436507936507936507936507937) (Tr.node (304878048780487804878048780) branch7539
    .nil) .nil) (Tr.node (0) (Tr.node (361271676300578034682080924) branch6549 .nil) (Tr.node (0)
    branch4576 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8127 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2236022855615204370052880665) (Tr.node (0) (Tr.node
    (1017160336356764928193499625) branch7930 branch7737) (Tr.node (0) branch7932 branch8118))
    (Tr.node (0) (Tr.node (1335804789752158173210804791) branch7934 branch7935) (Tr.node (0)
    branch7740 branch8120))) (Tr.node (0) (Tr.node (-1147795904084950546772400589) (Tr.node
    (1212952628968253968253968256) branch7937 branch8121) (Tr.node (0) branch7938 branch8122))
    (Tr.node (0) (Tr.node (0) branch8123 branch8125) (Tr.node (0) branch7746 branch8126))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8128 : Tr ℤ :=
  (Tr.node (0) (Tr.node (685307017543859649122807018) (Tr.node (-325520833333333333333333333)
    (Tr.node (0) branch4764 .nil) (Tr.node (0) branch6166 .nil)) (Tr.node (0) (Tr.node
    (-366300366300366300366300366) .nil .nil) (Tr.node (0) branch5171 .nil))) (Tr.node (0)
    (Tr.node (-488553880513679508654383026) (Tr.node (269396551724137931034482758) branch5760
    .nil) (Tr.node (0) branch4914 .nil)) (Tr.node (0) (Tr.node (337837837837837837837837837)
    branch5157 .nil) (Tr.node (0) branch4582 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8129 : Tr ℤ :=
  (Tr.node (0) (Tr.node (669642857142857142857142859) (Tr.node (347222222222222222222222223)
    (Tr.node (0) branch6900 .nil) (Tr.node (0) branch5961 .nil)) (Tr.node (0) (Tr.node (0)
    branch6967 .nil) (Tr.node (0) branch4979 .nil))) (Tr.node (0) (Tr.node
    (-506365740740740740740740741) (Tr.node (293427230046948356807511737) .nil .nil) (Tr.node (0)
    branch5565 .nil)) (Tr.node (0) (Tr.node (-358851674641148325358851675) branch6557 .nil)
    (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-632494628127815900741664936`. -/
def branch8130 : Tr ℤ :=
  (Tr.node (-632494628127815900741664936) (Tr.node (-491898148148148148148148149) (Tr.node
    (-376128385155466399197592779) .nil (Tr.node (0) branch6356 .nil)) (Tr.node (0) (Tr.node
    (289351851851851851851851851) branch7547 .nil) (Tr.node (0) branch5375 .nil))) (Tr.node (0)
    (Tr.node (-393612235717498875393612236) (Tr.node (-283286118980169971671388101) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-248015873015873015873015873) branch5436 .nil) (Tr.node (0)
    branch4981 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8131 : Tr ℤ :=
  (Tr.node (0) (Tr.node (488281250000000000000000002) (Tr.node (0) (Tr.node
    (219876868953386103781882145) branch7676 .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) branch7158 .nil) (Tr.node (0) branch5175 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (228937728937728937728937728) branch7757 .nil) (Tr.node
    (0) branch5195 .nil)) (Tr.node (0) (Tr.node (307881773399014778325123153) .nil .nil) (Tr.node
    (0) branch4586 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-128965695125096724271343822`. -/
def branch8132 : Tr ℤ :=
  (Tr.node (-128965695125096724271343822) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8133 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-465838509316770186335403726) (Tr.node
    (-192901234567901234567901234) branch8132 .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (-284738041002277904328018223) branch7161 .nil) (Tr.node (0) branch4573 .nil)))
    (Tr.node (0) (Tr.node (-417425622343655130540376443) (Tr.node (-243664717348927875243664717)
    branch6962 .nil) .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch6560 .nil)
    (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-127909951394218470196981325`. -/
def branch8134 : Tr ℤ :=
  (Tr.node (-127909951394218470196981325) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8135 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (390625000000000000000000000)
    (Tr.node (0) branch8134 .nil) .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    branch7163 .nil) (Tr.node (0) branch5178 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-311526479750778816199376947) branch7760 .nil) (Tr.node (0) branch5568 .nil)) (Tr.node (0)
    (Tr.node (-260416666666666666666666667) branch6213 .nil) (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8136 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-661375661375661375661375664) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) branch7283 .nil) (Tr.node (0) branch5967 .nil))
    (Tr.node (0) (Tr.node (254755434782608695652173913) branch5869 .nil) .nil)) (Tr.node (0)
    (Tr.node (-443262411347517730496453901) (Tr.node (-223214285714285714285714285) branch7551
    .nil) (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0)
    branch4593 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8137 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1752796783173475854793393268) (Tr.node (-2324604781979855842168169485)
    (Tr.node (-792802876136209469542802878) branch7942 branch7750) (Tr.node (0) branch7944
    branch7545)) (Tr.node (0) (Tr.node (0) branch7946 branch8128) (Tr.node (0) branch7754
    branch8129))) (Tr.node (0) (Tr.node (-1171452136793175585602573379) (Tr.node
    (1236336091454125509853064038) branch8130 branch8131) (Tr.node (0) branch7947 branch8133))
    (Tr.node (0) (Tr.node (-1103476008128944818494780359) branch7950 branch8135) (Tr.node (0)
    branch7951 branch8136))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-128303823453938927380035925`. -/
def branch8138 : Tr ℤ :=
  (Tr.node (-128303823453938927380035925) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8139 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (-270416441319632233639805300) branch8138 .nil) (Tr.node (0) branch6176 .nil)) (Tr.node (0)
    (Tr.node (0) branch7167 .nil) (Tr.node (0) branch5184 .nil))) (Tr.node (0) (Tr.node
    (548245614035087719298245614) .nil (Tr.node (0) branch5575 .nil)) (Tr.node (0) (Tr.node
    (-346901017576318223866790010) branch6567 .nil) (Tr.node (0) branch4597 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8140 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737158289241622574955908291) (Tr.node (393081761006289308176100629)
    (Tr.node (-179597701149425287356321839) branch6367 .nil) (Tr.node (0) branch4878 .nil))
    (Tr.node (0) (Tr.node (-287356321839080459770114943) .nil .nil) (Tr.node (0) branch4990
    .nil))) (Tr.node (0) (Tr.node (402046783625730994152046785) (Tr.node
    (-320307495195387572069186418) branch6499 .nil) (Tr.node (0) branch5580 .nil)) (Tr.node (0)
    (Tr.node (0) branch6569 .nil) (Tr.node (0) branch4601 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-678301399455245609091762940`. -/
def branch8141 : Tr ℤ :=
  (Tr.node (-678301399455245609091762940) (Tr.node (623532863849765258215962442) (Tr.node
    (-400213447171824973319103522) (Tr.node (191131498470948012232415902) .nil .nil) (Tr.node (0)
    branch6371 .nil)) (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil .nil) (Tr.node
    (0) branch4584 .nil))) (Tr.node (0) (Tr.node (-428291727851199216837983358) (Tr.node
    (256147540983606557377049180) branch6833 .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0)
    (Tr.node (0) branch6773 .nil) (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8142 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-511063011063011063011063014) (Tr.node (0) (Tr.node
    (227066303360581289736603088) branch7783 .nil) (Tr.node (0) branch6182 .nil)) (Tr.node (0)
    (Tr.node (357142857142857142857142857) branch7175 .nil) .nil)) (Tr.node (0) (Tr.node
    (-413359788359788359788359789) (Tr.node (237642585551330798479087452) branch6367 .nil)
    (Tr.node (0) branch4732 .nil)) (Tr.node (0) (Tr.node (-352112676056338028169014085) .nil
    .nil) (Tr.node (0) branch4604 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8143 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-375375375375375375375375376) (Tr.node
    (256937307297019527235354573) branch6367 .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0)
    (Tr.node (290697674418604651162790697) branch6985 .nil) .nil)) (Tr.node (0) (Tr.node
    (508860153256704980842911878) (Tr.node (-323624595469255663430420711) branch7561 .nil)
    (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667)
    branch6573 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2161019786124448523487816317`. -/
def branch8144 : Tr ℤ :=
  (Tr.node (-2161019786124448523487816317) (Tr.node (0) (Tr.node (-1114908214171496465917227702)
    (Tr.node (-680506362324544142725960912) branch7955 branch7766) (Tr.node (0) branch7957
    branch8139)) (Tr.node (0) (Tr.node (1207277584744690007847902589) branch7959 branch7960)
    (Tr.node (0) branch7770 branch8140))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1218889236981342244500139240) branch7963 branch7773) (Tr.node (0) branch8141 branch8142))
    (Tr.node (0) (Tr.node (1463282223516141644796615561) branch7965 branch7775) (Tr.node (0)
    branch7777 branch8143))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8145 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (434027777777777777777777778)
    (Tr.node (0) branch7335 .nil) (Tr.node (0) branch5375 .nil)) (Tr.node (0) (Tr.node
    (-376222723852520692249811888) branch7184 .nil) (Tr.node (0) branch5195 .nil))) (Tr.node (0)
    (Tr.node (381944444444444444444444446) (Tr.node (-315457413249211356466876971) branch7565
    .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node (248015873015873015873015873) .nil
    .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-127518490181076256057128283`. -/
def branch8146 : Tr ℤ :=
  (Tr.node (-127518490181076256057128283) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8147 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-556379821958456973293768548) (Tr.node (-441696113074204946996466431)
    (Tr.node (-192901234567901234567901234) branch8146 .nil) (Tr.node (0) branch6190 .nil))
    (Tr.node (0) (Tr.node (275330396475770925110132158) branch7186 .nil) (Tr.node (0) branch4501
    .nil))) (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node
    (298685782556750298685782556) branch7783 .nil) (Tr.node (0) branch5593 .nil)) (Tr.node (0)
    (Tr.node (0) branch6782 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8148 : Tr ℤ :=
  (Tr.node (0) (Tr.node (712481962481962481962481964) (Tr.node (397582697201017811704834605)
    (Tr.node (-276395798783858485351022664) .nil .nil) (Tr.node (0) branch4966 .nil)) (Tr.node
    (0) (Tr.node (-289128758673862760215882806) branch6991 .nil) (Tr.node (0) branch4764 .nil)))
    (Tr.node (0) (Tr.node (479714912280701754385964913) (Tr.node (0) branch7568 .nil) (Tr.node
    (0) branch5595 .nil)) (Tr.node (0) (Tr.node (-360230547550432276657060518) branch5760 .nil)
    (Tr.node (0) branch4611 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-127000254000508001016002032`. -/
def branch8149 : Tr ℤ :=
  (Tr.node (-127000254000508001016002032) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8150 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-687210648148148148148148149) (Tr.node (-334821428571428571428571429)
    (Tr.node (198412698412698412698412698) branch8149 .nil) .nil) (Tr.node (0) (Tr.node
    (-363108206245461147421931735) .nil .nil) (Tr.node (0) branch5199 .nil))) (Tr.node (0)
    (Tr.node (-478927203065134099616858239) (Tr.node (254841997961264016309887869) branch6962
    .nil) (Tr.node (0) branch5252 .nil)) (Tr.node (0) (Tr.node (0) branch6786 .nil) (Tr.node (0)
    branch4613 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `107526881720430107526881720`. -/
def branch8151 : Tr ℤ :=
  (Tr.node (107526881720430107526881720) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8152 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-525210084033613445378151262) (Tr.node (-468164794007490636704119850)
    (Tr.node (264550264550264550264550264) branch8151 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch5436 .nil) (Tr.node (0) branch5003 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-318674314850223072020395156) branch7571 .nil) (Tr.node (0) branch5598 .nil)) (Tr.node (0)
    (Tr.node (-354777672658467360454115421) branch6580 .nil) (Tr.node (0) branch4616 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8153 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-584112149532710280373831779) (Tr.node (0) (Tr.node
    (260416666666666666666666666) branch7925 .nil) (Tr.node (0) branch6194 .nil)) (Tr.node (0)
    (Tr.node (-371747211895910780669144981) branch5760 .nil) (Tr.node (0) branch5202 .nil)))
    (Tr.node (0) (Tr.node (-505488157134604274985557481) (Tr.node (-212585034013605442176870748)
    branch7573 .nil) (Tr.node (0) branch5395 .nil)) (Tr.node (0) (Tr.node
    (300480769230769230769230769) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8154 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2995567321800243119174700942) (Tr.node (-996059190610355728355390025)
    (Tr.node (0) branch7969 branch7780) (Tr.node (0) branch7970 branch8145)) (Tr.node (0)
    (Tr.node (1276582099978481557428925854) branch7971 branch8147) (Tr.node (0) branch7786
    branch8148))) (Tr.node (0) (Tr.node (2136501324561788560630881947) (Tr.node
    (-1020054431611675236200466804) branch7973 branch8150) (Tr.node (0) branch7790 branch8152))
    (Tr.node (0) (Tr.node (1444404722604001042031602308) branch7975 branch8153) (Tr.node (0)
    branch7792 branch7977))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3292414204919744179259613970`. -/
def branch8155 : Tr ℤ :=
  (Tr.node (3292414204919744179259613970) (Tr.node (-5192687739933626108473569995) (Tr.node
    (-3173976836628147007572005044) (Tr.node (4255597838311836454942562839) branch7988
    branch8001) (Tr.node (0) branch8013 branch8024)) (Tr.node (0) (Tr.node
    (-3046885574589050387637177563) branch8036 branch8049) (Tr.node (0) branch8060 branch8069)))
    (Tr.node (0) (Tr.node (-3913014664005930597902843499) (Tr.node
    (-2976072329247359976995286047) branch8080 branch8092) (Tr.node (0) branch8104 branch8117))
    (Tr.node (0) (Tr.node (0) branch8127 branch8137) (Tr.node (0) branch8144 branch8154))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `113533151680290644868301544`. -/
def branch8156 : Tr ℤ :=
  (Tr.node (113533151680290644868301544) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-705553488756613756613756617`. -/
def branch8157 : Tr ℤ :=
  (Tr.node (-705553488756613756613756617) (Tr.node (578703703703703703703703704) (Tr.node
    (367647058823529411764705883) (Tr.node (-252016129032258064516129032) branch8156 .nil)
    (Tr.node (0) branch6200 .nil)) (Tr.node (0) (Tr.node (0) branch6028 .nil) (Tr.node (0)
    branch4413 .nil))) (Tr.node (0) (Tr.node (-382965686274509803921568627) (Tr.node
    (240847784200385356454720616) .nil .nil) (Tr.node (0) branch5786 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch6402 .nil) (Tr.node (0) branch4623 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8158 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-450721153846153846153846154) (Tr.node
    (201938610662358642972536348) branch7980 .nil) (Tr.node (0) branch4895 .nil)) (Tr.node (0)
    (Tr.node (-279017857142857142857142857) branch6470 .nil) (Tr.node (0) branch5010 .nil)))
    (Tr.node (0) (Tr.node (-397858796296296296296296298) (Tr.node (272925764192139737991266375)
    branch7382 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6394 .nil) (Tr.node (0) branch4406
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `118483412322274881516587677`. -/
def branch8159 : Tr ℤ :=
  (Tr.node (118483412322274881516587677) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868331128747795414462081131`. -/
def branch8160 : Tr ℤ :=
  (Tr.node (868331128747795414462081131) (Tr.node (636990407673860911270983215) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) branch8159 .nil)
    (Tr.node (0) branch6203 .nil)) (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil
    .nil) (Tr.node (0) branch5212 .nil))) (Tr.node (0) (Tr.node (405092592592592592592592593)
    (Tr.node (-294811320754716981132075471) branch4966 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch6569 .nil) (Tr.node (0) branch4626 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8161 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-354308390022675736961451247) (Tr.node
    (239463601532567049808429118) branch7018 .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0)
    (Tr.node (274926686217008797653958944) branch4878 .nil) .nil)) (Tr.node (0) (Tr.node
    (-421262254901960784313725491) (Tr.node (173611111111111111111111111) branch7385 .nil)
    (Tr.node (0) branch4703 .nil)) (Tr.node (0) (Tr.node (-355113636363636363636363636)
    branch6396 .nil) (Tr.node (0) branch4411 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `110619469026548672566371681`. -/
def branch8162 : Tr ℤ :=
  (Tr.node (110619469026548672566371681) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8163 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-426136363636363636363636364) (Tr.node (0) branch8162 .nil)
    (Tr.node (0) branch5999 .nil)) (Tr.node (0) (Tr.node (0) branch7006 .nil) (Tr.node (0)
    branch5016 .nil))) (Tr.node (0) (Tr.node (441919191919191919191919192) (Tr.node
    (252525252525252525252525252) branch6026 .nil) (Tr.node (0) branch5607 .nil)) (Tr.node (0)
    (Tr.node (329815303430079155672823218) branch6591 .nil) (Tr.node (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `93353248693054518297236743`. -/
def branch8164 : Tr ℤ :=
  (Tr.node (93353248693054518297236743) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8165 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-530478395061728395061728397) (Tr.node (-365497076023391812865497076)
    (Tr.node (211505922165820642978003384) branch8164 .nil) (Tr.node (0) branch6206 .nil))
    (Tr.node (0) (Tr.node (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-190548780487804878048780487) branch7802 .nil) (Tr.node (0) branch4415 .nil))
    (Tr.node (0) (Tr.node (-312500000000000000000000000) branch6593 .nil) (Tr.node (0) branch4629
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `102880658436213991769547325`. -/
def branch8166 : Tr ℤ :=
  (Tr.node (102880658436213991769547325) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `723576467624086671705719327`. -/
def branch8167 : Tr ℤ :=
  (Tr.node (723576467624086671705719327) (Tr.node (0) (Tr.node (-384221311475409836065573770)
    (Tr.node (-177556818181818181818181818) branch8166 .nil) (Tr.node (0) branch4528 .nil))
    (Tr.node (0) (Tr.node (0) branch7196 .nil) (Tr.node (0) branch5216 .nil))) (Tr.node (0)
    (Tr.node (-405092592592592592592592593) (Tr.node (262054507337526205450733752) branch5501
    .nil) .nil) (Tr.node (0) (Tr.node (304136253041362530413625304) branch6800 .nil) (Tr.node (0)
    branch4820 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `961356764928193499622071052`. -/
def branch8168 : Tr ℤ :=
  (Tr.node (961356764928193499622071052) (Tr.node (530478395061728395061728397) (Tr.node
    (-411184210526315789473684211) (Tr.node (0) branch6499 .nil) (Tr.node (0) branch6209 .nil))
    (Tr.node (0) (Tr.node (-241312741312741312741312741) branch6217 .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778) (Tr.node
    (-297619047619047619047619047) branch7586 .nil) (Tr.node (0) branch5611 .nil)) (Tr.node (0)
    (Tr.node (267094017094017094017094017) branch6597 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1970275555967967765726290217`. -/
def branch8169 : Tr ℤ :=
  (Tr.node (-1970275555967967765726290217) (Tr.node (0) (Tr.node (-933468673414556266848287225)
    (Tr.node (-1305527998236331569664903002) branch7796 branch7579) (Tr.node (0) branch8157
    branch8158)) (Tr.node (0) (Tr.node (-906672062099693678641047066) branch7798 branch7982)
    (Tr.node (0) branch8160 branch8161))) (Tr.node (0) (Tr.node (1679850455400573580273303973)
    (Tr.node (-921201814058956916099773245) branch7801 branch8163) (Tr.node (0) branch8165
    branch7984)) (Tr.node (0) (Tr.node (1244968921321260502547052261) branch8167 branch7585)
    (Tr.node (0) branch8168 branch7987))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8170 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-609485815602836879432624115) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) branch5813 .nil) (Tr.node (0) branch6006 .nil)) (Tr.node (0)
    (Tr.node (0) branch6934 .nil) (Tr.node (0) branch5025 .nil))) (Tr.node (0) (Tr.node
    (493680884676145339652448657) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0)
    branch5275 .nil)) (Tr.node (0) (Tr.node (-327797202797202797202797203) branch5464 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `115207373271889400921658986`. -/
def branch8171 : Tr ℤ :=
  (Tr.node (115207373271889400921658986) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-736229727398205659075224297`. -/
def branch8172 : Tr ℤ :=
  (Tr.node (-736229727398205659075224297) (Tr.node (602324263038548752834467121) (Tr.node
    (359195402298850574712643678) (Tr.node (0) branch8171 .nil) (Tr.node (0) branch6213 .nil))
    (Tr.node (0) (Tr.node (-341530054644808743169398907) branch7202 .nil) .nil)) (Tr.node (0)
    (Tr.node (385802469135802469135802470) (Tr.node (274725274725274725274725274) branch7253
    .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node (217013888888888888888888888)
    branch6049 .nil) (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8173 : Tr ℤ :=
  (Tr.node (0) (Tr.node (595238095238095238095238096) (Tr.node (0) (Tr.node
    (225225225225225225225225225) .nil .nil) (Tr.node (0) branch6009 .nil)) (Tr.node (0) (Tr.node
    (-280688622754491017964071856) branch5422 .nil) .nil)) (Tr.node (0) (Tr.node
    (456871345029239766081871345) (Tr.node (235404896421845574387947269) branch5880 .nil)
    (Tr.node (0) branch5415 .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) .nil .nil)
    (Tr.node (0) branch4421 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8174 : Tr ℤ :=
  (Tr.node (0) (Tr.node (608766233766233766233766236) (Tr.node (-368265993265993265993265994)
    (Tr.node (-275330396475770925110132158) branch5607 .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7014 .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-320512820512820512820512820) branch7395 .nil) (Tr.node (0) branch5420 .nil)) (Tr.node (0)
    (Tr.node (297619047619047619047619047) branch5682 .nil) (Tr.node (0) branch4425 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8175 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-520833333333333333333333334) (Tr.node (-372023809523809523809523809)
    (Tr.node (248015873015873015873015873) branch7561 .nil) (Tr.node (0) branch6014 .nil))
    (Tr.node (0) (Tr.node (-361271676300578034682080924) branch7016 .nil) .nil)) (Tr.node (0)
    (Tr.node (-473484848484848484848484849) (Tr.node (228519195612431444241316270) .nil .nil)
    (Tr.node (0) branch4968 .nil)) (Tr.node (0) (Tr.node (-248015873015873015873015873)
    branch6606 .nil) (Tr.node (0) branch4638 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868298708372237784002489889`. -/
def branch8176 : Tr ℤ :=
  (Tr.node (868298708372237784002489889) (Tr.node (0) (Tr.node (-400641025641025641025641026)
    (Tr.node (-255102040816326530612244897) branch7925 .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) branch7209 .nil) (Tr.node (0) branch5226 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-293427230046948356807511737) branch6593 .nil) (Tr.node (0) branch5221
    .nil)) (Tr.node (0) (Tr.node (-314597315436241610738255034) branch5265 .nil) (Tr.node (0)
    branch4640 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8177 : Tr ℤ :=
  (Tr.node (0) (Tr.node (698953823953823953823953825) (Tr.node (-347222222222222222222222222)
    (Tr.node (0) branch7995 .nil) (Tr.node (0) branch4715 .nil)) (Tr.node (0) (Tr.node
    (-223214285714285714285714286) branch7018 .nil) (Tr.node (0) branch4829 .nil))) (Tr.node (0)
    (Tr.node (-415157004830917874396135267) (Tr.node (301932367149758454106280193) branch7398
    .nil) (Tr.node (0) branch5422 .nil)) (Tr.node (0) (Tr.node (352112676056338028169014084) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `92798812175204157386785449`. -/
def branch8178 : Tr ℤ :=
  (Tr.node (92798812175204157386785449) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-973462301587301587301587304`. -/
def branch8179 : Tr ℤ :=
  (Tr.node (-973462301587301587301587304) (Tr.node (-502558479532163742690058480) (Tr.node (0)
    (Tr.node (219298245614035087719298245) branch8178 .nil) (Tr.node (0) branch6220 .nil))
    (Tr.node (0) (Tr.node (308641975308641975308641975) branch6817 .nil) (Tr.node (0) branch5228
    .nil))) (Tr.node (0) (Tr.node (-409644194756554307116104870) (Tr.node
    (-198412698412698412698412698) branch6176 .nil) (Tr.node (0) branch5805 .nil)) (Tr.node (0)
    (Tr.node (-306372549019607843137254902) .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-125754527162977867203219315`. -/
def branch8180 : Tr ℤ :=
  (Tr.node (-125754527162977867203219315) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-720340219421101774042950518`. -/
def branch8181 : Tr ℤ :=
  (Tr.node (-720340219421101774042950518) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (-161498708010335917312661498) branch8180 .nil) (Tr.node (0) branch6222 .nil))
    (Tr.node (0) (Tr.node (333333333333333333333333333) branch7212 .nil) (Tr.node (0) branch4528
    .nil))) (Tr.node (0) (Tr.node (-411184210526315789473684211) (Tr.node
    (-299043062200956937799043062) branch6060 .nil) .nil) (Tr.node (0) (Tr.node
    (322997416020671834625322997) branch6610 .nil) (Tr.node (0) branch4644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8182 : Tr ℤ :=
  (Tr.node (0) (Tr.node (599371693121693121693121696) (Tr.node (-361689814814814814814814815)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5808 .nil)) (Tr.node (0)
    (Tr.node (0) branch6156 .nil) (Tr.node (0) branch4834 .nil))) (Tr.node (0) (Tr.node
    (-440705128205128205128205129) (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4878 .nil))
    (Tr.node (0) (Tr.node (-363372093023255813953488372) branch6410 .nil) (Tr.node (0) branch4429
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8183 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1587006741317208213860640454) (Tr.node (1586274595971365171405119477)
    (Tr.node (-772982804232804232804232807) branch7807 branch8170) (Tr.node (0) branch8172
    branch8173)) (Tr.node (0) (Tr.node (0) branch7809 branch7990) (Tr.node (0) branch7592
    branch8174))) (Tr.node (0) (Tr.node (-1371961522714483597478561173) (Tr.node (0) branch7992
    branch8175) (Tr.node (0) branch8176 branch8177)) (Tr.node (0) (Tr.node
    (1440251361930559925547394222) branch8179 branch7998) (Tr.node (0) branch8181 branch8182))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-126135216952573158425832492`. -/
def branch8184 : Tr ℤ :=
  (Tr.node (-126135216952573158425832492) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8185 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-614872685185185185185185186) (Tr.node (-420403587443946188340807175)
    (Tr.node (195618153364632237871674491) branch8184 .nil) (Tr.node (0) branch6020 .nil))
    (Tr.node (0) (Tr.node (310945273631840796019900497) .nil .nil) (Tr.node (0) branch5037
    .nil))) (Tr.node (0) (Tr.node (434027777777777777777777779) (Tr.node
    (-301204819277108433734939759) branch7599 .nil) (Tr.node (0) branch5621 .nil)) (Tr.node (0)
    (Tr.node (0) branch5436 .nil) (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `122189638318670576735092864`. -/
def branch8186 : Tr ℤ :=
  (Tr.node (122189638318670576735092864) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-734826516076516076516076518`. -/
def branch8187 : Tr ℤ :=
  (Tr.node (-734826516076516076516076518) (Tr.node (-556229773462783171521035600) (Tr.node
    (-405844155844155844155844156) (Tr.node (-198412698412698412698412698) branch8186 .nil)
    (Tr.node (0) branch6229 .nil)) (Tr.node (0) (Tr.node (0) branch7219 .nil) (Tr.node (0)
    branch5234 .nil))) (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node
    (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5626 .nil)) (Tr.node (0) (Tr.node
    (277366863905325443786982249) branch6614 .nil) (Tr.node (0) branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8188 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (348883572567783094098883573) (Tr.node
    (205930807248764415156507413) branch7110 .nil) .nil) (Tr.node (0) (Tr.node
    (238549618320610687022900763) branch7026 .nil) (Tr.node (0) branch4840 .nil))) (Tr.node (0)
    (Tr.node (389739229024943310657596373) (Tr.node (308641975308641975308641975) branch5903
    .nil) .nil) (Tr.node (0) (Tr.node (356125356125356125356125356) branch6418 .nil) (Tr.node (0)
    branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `787999799075748442837050434`. -/
def branch8189 : Tr ℤ :=
  (Tr.node (787999799075748442837050434) (Tr.node (-465785907859078590785907860) (Tr.node (0)
    (Tr.node (205254515599343185550082101) .nil .nil) (Tr.node (0) branch5157 .nil)) (Tr.node (0)
    (Tr.node (288018433179723502304147465) branch7410 .nil) (Tr.node (0) branch5236 .nil)))
    (Tr.node (0) (Tr.node (-372023809523809523809523810) (Tr.node (211505922165820642978003384)
    branch7825 .nil) (Tr.node (0) branch5816 .nil)) (Tr.node (0) (Tr.node
    (271739130434782608695652174) .nil .nil) (Tr.node (0) branch4842 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8190 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-515109890109890109890109892) (Tr.node (400641025641025641025641026)
    (Tr.node (252525252525252525252525252) branch8006 .nil) (Tr.node (0) branch6026 .nil))
    (Tr.node (0) (Tr.node (0) branch7029 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-434027777777777777777777778) (Tr.node (287356321839080459770114942) branch6788
    .nil) (Tr.node (0) branch4686 .nil)) (Tr.node (0) (Tr.node (316722972972972972972972973)
    branch6616 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8191 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-398936170212765957446808510) (Tr.node
    (144675925925925925925925925) branch7077 .nil) .nil) (Tr.node (0) (Tr.node
    (-344352617079889807162534435) branch7221 .nil) (Tr.node (0) branch5239 .nil))) (Tr.node (0)
    (Tr.node (-426413255360623781676413256) (Tr.node (243664717348927875243664717) branch5921
    .nil) .nil) (Tr.node (0) (Tr.node (313283208020050125313283208) branch6618 .nil) (Tr.node (0)
    branch4654 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8192 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-505952380952380952380952383) (Tr.node (461254612546125461254612546)
    (Tr.node (-272331154684095860566448801) .nil .nil) (Tr.node (0) branch6028 .nil)) (Tr.node
    (0) (Tr.node (-283232628398791540785498489) branch7032 .nil) (Tr.node (0) branch4844 .nil)))
    (Tr.node (0) (Tr.node (374455337690631808278867104) (Tr.node (0) branch7412 .nil) (Tr.node
    (0) branch5285 .nil)) (Tr.node (0) (Tr.node (-252016129032258064516129032) branch5839 .nil)
    (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-123639960435212660731948565`. -/
def branch8193 : Tr ℤ :=
  (Tr.node (-123639960435212660731948565) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `708368142578668894458368144`. -/
def branch8194 : Tr ℤ :=
  (Tr.node (708368142578668894458368144) (Tr.node (-498188405797101449275362321) (Tr.node
    (367647058823529411764705883) (Tr.node (231910946196660482374768089) branch8193 .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) branch7223 .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 .nil)) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch6824 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-82236842105263157894736842`. -/
def branch8195 : Tr ℤ :=
  (Tr.node (-82236842105263157894736842) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8196 : Tr ℤ :=
  (Tr.node (0) (Tr.node (639619883040935672514619883) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) branch8195 .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) branch6606 .nil) .nil)) (Tr.node (0) (Tr.node
    (-447341513292433537832310839) (Tr.node (223613595706618962432915921) branch7607 .nil)
    (Tr.node (0) branch5630 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6622
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2286148649510504775959854504`. -/
def branch8197 : Tr ℤ :=
  (Tr.node (-2286148649510504775959854504) (Tr.node (2503078172097082994283093788) (Tr.node
    (1606015299182064331814101562) (Tr.node (1021825396825396825396825399) branch7818 branch8185)
    (Tr.node (0) branch7820 branch8002)) (Tr.node (0) (Tr.node (1168333146527119362433454120)
    branch7822 branch8004) (Tr.node (0) branch8187 branch8188))) (Tr.node (0) (Tr.node
    (1897553277270062116428506796) (Tr.node (1076515467962836383889015472) branch8189 branch8190)
    (Tr.node (0) branch8191 branch8192)) (Tr.node (0) (Tr.node (-828228948900694053048623687)
    branch8194 branch8010) (Tr.node (0) branch8196 branch8012))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-124378109452736318407960199`. -/
def branch8198 : Tr ℤ :=
  (Tr.node (-124378109452736318407960199) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-752590388007054673721340390`. -/
def branch8199 : Tr ℤ :=
  (Tr.node (-752590388007054673721340390) (Tr.node (481442577030812324929971990) (Tr.node
    (328947368421052631578947369) (Tr.node (-253549695740365111561866125) branch8198 .nil)
    (Tr.node (0) branch6233 .nil)) (Tr.node (0) (Tr.node (-223214285714285714285714285)
    branch7228 .nil) (Tr.node (0) branch5246 .nil))) (Tr.node (0) (Tr.node
    (450937950937950937950937951) (Tr.node (281531531531531531531531531) branch7830 .nil)
    (Tr.node (0) branch5636 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6831
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8200 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-714521919879062736205593350) (Tr.node (416666666666666666666666667)
    (Tr.node (203252032520325203252032520) branch7578 .nil) (Tr.node (0) branch5020 .nil))
    (Tr.node (0) (Tr.node (-281531531531531531531531532) .nil .nil) (Tr.node (0) branch5050
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7419 .nil) (Tr.node (0) branch5441
    .nil)) (Tr.node (0) (Tr.node (0) branch6430 .nil) (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-87904360056258790436005625`. -/
def branch8201 : Tr ℤ :=
  (Tr.node (-87904360056258790436005625) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `923520923520923520923520926`. -/
def branch8202 : Tr ℤ :=
  (Tr.node (923520923520923520923520926) (Tr.node (-545634920634920634920634922) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) branch8201 .nil) (Tr.node (0) branch5244 .nil))
    (Tr.node (0) (Tr.node (-346260387811634349030470914) branch7234 .nil) (Tr.node (0) branch5252
    .nil))) (Tr.node (0) (Tr.node (375859106529209621993127148) (Tr.node
    (-200320512820512820512820512) branch7618 .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4664 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8203 : Tr ℤ :=
  (Tr.node (0) (Tr.node (597075249853027630805408585) (Tr.node (-362769485903814262023217248)
    (Tr.node (-210437710437710437710437710) branch6383 .nil) (Tr.node (0) branch6040 .nil))
    (Tr.node (0) (Tr.node (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859
    .nil))) (Tr.node (0) (Tr.node (-492680180180180180180180181) (Tr.node
    (277777777777777777777777777) branch7426 .nil) (Tr.node (0) branch5278 .nil)) (Tr.node (0)
    (Tr.node (326655052264808362369337979) branch6046 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `108318890814558058925476603`. -/
def branch8204 : Tr ℤ :=
  (Tr.node (108318890814558058925476603) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `683421516754850088183421519`. -/
def branch8205 : Tr ℤ :=
  (Tr.node (683421516754850088183421519) (Tr.node (-591856060606060606060606060) (Tr.node
    (372023809523809523809523810) (Tr.node (0) branch8204 .nil) (Tr.node (0) branch6243 .nil))
    (Tr.node (0) (Tr.node (313283208020050125313283208) .nil .nil) (Tr.node (0) branch5254
    .nil))) (Tr.node (0) (Tr.node (440140845070422535211267606) (Tr.node
    (-288683602771362586605080831) branch6159 .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4666 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8206 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2700088307159214073279257928) (Tr.node (-1058786544998219820950271369)
    (Tr.node (-1432550016534391534391534395) branch7829 branch7037) (Tr.node (0) branch8199
    branch8200)) (Tr.node (0) (Tr.node (-776907320610328129125121609) branch7833 branch8015)
    (Tr.node (0) branch7614 branch8016))) (Tr.node (0) (Tr.node (-1052485304875290651717804361)
    (Tr.node (-989452798663324979114452800) branch8017 branch8019) (Tr.node (0) branch8202
    branch8203)) (Tr.node (0) (Tr.node (0) branch8205 branch8022) (Tr.node (0) branch7838
    branch8023))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8207 : Tr ℤ :=
  (Tr.node (0) (Tr.node (662878787878787878787878788) (Tr.node (-419463087248322147651006711)
    (Tr.node (-198412698412698412698412698) branch6888 .nil) (Tr.node (0) branch6046 .nil))
    (Tr.node (0) (Tr.node (266524520255863539445628997) branch7238 .nil) (Tr.node (0) branch5025
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-300842358604091456077015643) branch7625 .nil)
    (Tr.node (0) branch5223 .nil)) (Tr.node (0) (Tr.node (0) branch4759 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-124069478908188585607940446`. -/
def branch8208 : Tr ℤ :=
  (Tr.node (-124069478908188585607940446) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-712980367585630743525480370`. -/
def branch8209 : Tr ℤ :=
  (Tr.node (-712980367585630743525480370) (Tr.node (0) (Tr.node (325520833333333333333333333)
    (Tr.node (189107413010590015128593040) branch8208 .nil) (Tr.node (0) branch6247 .nil))
    (Tr.node (0) (Tr.node (-340136054421768707482993197) branch7240 .nil) (Tr.node (0) branch5259
    .nil))) (Tr.node (0) (Tr.node (392025089605734767025089606) (Tr.node
    (-231481481481481481481481481) branch7843 .nil) .nil) (Tr.node (0) (Tr.node
    (308641975308641975308641975) branch6217 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8210 : Tr ℤ :=
  (Tr.node (0) (Tr.node (705295138888888888888888890) (Tr.node (-390625000000000000000000000)
    (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch6049 .nil)) (Tr.node (0)
    (Tr.node (-279433681073025335320417287) branch7051 .nil) (Tr.node (0) branch4878 .nil)))
    (Tr.node (0) (Tr.node (376918859649122807017543861) (Tr.node (0) branch6156 .nil) .nil)
    (Tr.node (0) (Tr.node (318877551020408163265306122) branch6443 .nil) (Tr.node (0) branch4462
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `70861678004535147392290249`. -/
def branch8211 : Tr ℤ :=
  (Tr.node (70861678004535147392290249) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8212 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553542673107890499194847021) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) branch8211 .nil) (Tr.node (0) branch6251 .nil))
    (Tr.node (0) (Tr.node (0) branch7244 .nil) .nil)) (Tr.node (0) (Tr.node
    (400641025641025641025641026) (Tr.node (221238938053097345132743362) branch7629 .nil)
    (Tr.node (0) branch5648 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6637
    .nil) (Tr.node (0) branch4672 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8213 : Tr ℤ :=
  (Tr.node (0) (Tr.node (473484848484848484848484850) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) branch8028 .nil) (Tr.node (0) branch6053 .nil)) (Tr.node (0)
    (Tr.node (314070351758793969849246231) .nil .nil) (Tr.node (0) branch5063 .nil))) (Tr.node
    (0) (Tr.node (426413255360623781676413256) (Tr.node (227686703096539162112932604) branch5880
    .nil) (Tr.node (0) branch4510 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687831)
    .nil .nil) (Tr.node (0) branch4675 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-658809979930669585841999638`. -/
def branch8214 : Tr ℤ :=
  (Tr.node (-658809979930669585841999638) (Tr.node (-532945736434108527131782947) (Tr.node
    (347222222222222222222222222) (Tr.node (-254323499491353001017293997) branch6547 .nil)
    (Tr.node (0) branch6254 .nil)) (Tr.node (0) (Tr.node (0) branch6897 .nil) (Tr.node (0)
    branch4732 .nil))) (Tr.node (0) (Tr.node (454876273653566229985443960) (Tr.node
    (270562770562770562770562770) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node
    (260416666666666666666666667) branch6639 .nil) (Tr.node (0) branch4677 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8215 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-460687960687960687960687961) (Tr.node (0) branch8030 .nil)
    (Tr.node (0) branch5640 .nil)) (Tr.node (0) (Tr.node (258264462809917355371900827) branch7058
    .nil) (Tr.node (0) branch4573 .nil))) (Tr.node (0) (Tr.node (465029761904761904761904763)
    (Tr.node (-316055625790139064475347661) branch7228 .nil) .nil) (Tr.node (0) (Tr.node
    (-325520833333333333333333333) branch5813 .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-125565042692114515318935208`. -/
def branch8216 : Tr ℤ :=
  (Tr.node (-125565042692114515318935208) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-807274200760116253073999555`. -/
def branch8217 : Tr ℤ :=
  (Tr.node (-807274200760116253073999555) (Tr.node (-675154320987654320987654321) (Tr.node
    (385802469135802469135802469) (Tr.node (193798449612403100775193798) branch8216 .nil) .nil)
    (Tr.node (0) (Tr.node (-351617440225035161744022503) .nil .nil) (Tr.node (0) branch5068
    .nil))) (Tr.node (0) (Tr.node (-445973496432212028542303772) (Tr.node
    (-224014336917562724014336917) branch7637 .nil) (Tr.node (0) branch5653 .nil)) (Tr.node (0)
    (Tr.node (0) branch6642 .nil) (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8218 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1461586222742249152222604956) (Tr.node (1590489548603078395300887018)
    (Tr.node (-653502141597379692617787859) branch7842 branch8207) (Tr.node (0) branch8209
    branch8210)) (Tr.node (0) (Tr.node (1247265364589925993434765368) branch7845 branch8026)
    (Tr.node (0) branch8212 branch8027))) (Tr.node (0) (Tr.node (1753189168957152721116710790)
    (Tr.node (1224997318747318747318747322) branch7848 branch8213) (Tr.node (0) branch8214
    branch8215)) (Tr.node (0) (Tr.node (1457427007385888964836333261) branch8032 branch8033)
    (Tr.node (0) branch8217 branch8035))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `105218855218855218855218855`. -/
def branch8219 : Tr ℤ :=
  (Tr.node (105218855218855218855218855) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8220 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (-183823529411764705882352941) branch8219 .nil) (Tr.node (0) branch6058 .nil)) (Tr.node (0)
    (Tr.node (-270562770562770562770562770) branch7061 .nil) (Tr.node (0) branch4501 .nil)))
    (Tr.node (0) (Tr.node (-462962962962962962962962963) (Tr.node (-302297460701330108827085852)
    branch7642 .nil) .nil) (Tr.node (0) (Tr.node (328083989501312335958005249) branch6646 .nil)
    (Tr.node (0) branch4682 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-81380208333333333333333333`. -/
def branch8221 : Tr ℤ :=
  (Tr.node (-81380208333333333333333333) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8222 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) branch8221 .nil)
    (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947368) branch7250
    .nil) (Tr.node (0) branch5271 .nil))) (Tr.node (0) (Tr.node (394144144144144144144144145)
    (Tr.node (-181159420289855072463768115) branch6233 .nil) (Tr.node (0) branch5658 .nil))
    (Tr.node (0) (Tr.node (-310945273631840796019900497) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8223 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-489631336405529953917050693) (Tr.node (434027777777777777777777778)
    (Tr.node (-270855904658721560130010834) branch6547 .nil) (Tr.node (0) branch6060 .nil))
    (Tr.node (0) (Tr.node (-244140625000000000000000000) branch7063 .nil) (Tr.node (0) branch4528
    .nil))) (Tr.node (0) (Tr.node (-421626984126984126984126985) .nil (Tr.node (0) branch5461
    .nil)) (Tr.node (0) (Tr.node (289351851851851851851851852) branch5265 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1018931878306878306878306879`. -/
def branch8224 : Tr ℤ :=
  (Tr.node (1018931878306878306878306879) (Tr.node (-564449917898193760262725781) (Tr.node
    (339673913043478260869565217) (Tr.node (235404896421845574387947269) branch6524 .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) branch6817 .nil) (Tr.node (0) branch5275
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) branch6949 .nil)
    (Tr.node (0) branch5660 .nil)) (Tr.node (0) (Tr.node (-319420783645655877342419080)
    branch5449 .nil) (Tr.node (0) branch4686 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-124812780828756864702945581`. -/
def branch8225 : Tr ℤ :=
  (Tr.node (-124812780828756864702945581) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-690559858481545228533180342`. -/
def branch8226 : Tr ℤ :=
  (Tr.node (-690559858481545228533180342) (Tr.node (627955082742316784869976360) (Tr.node
    (-401498929336188436830835118) (Tr.node (0) branch8225 .nil) (Tr.node (0) branch5244 .nil))
    (Tr.node (0) (Tr.node (0) branch7253 .nil) (Tr.node (0) branch5278 .nil))) (Tr.node (0)
    (Tr.node (459558823529411764705882353) (Tr.node (283446712018140589569160997) branch7648
    .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node (-288018433179723502304147465)
    .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8227 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-516277939747327502429543248) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) branch7586 .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (-217013888888888888888888889) branch6049 .nil) (Tr.node (0) branch4885 .nil)))
    (Tr.node (0) (Tr.node (461497890295358649789029536) (Tr.node (238095238095238095238095238)
    branch7448 .nil) (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node
    (322164948453608247422680413) .nil .nil) (Tr.node (0) branch4485 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8228 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-732421875000000000000000001) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) branch8045 .nil) (Tr.node (0) branch4796 .nil)) (Tr.node (0)
    (Tr.node (-277777777777777777777777778) .nil .nil) (Tr.node (0) branch4817 .nil))) (Tr.node
    (0) (Tr.node (-501145475372279495990836198) (Tr.node (0) branch7651 .nil) (Tr.node (0)
    branch5469 .nil)) (Tr.node (0) (Tr.node (0) branch6461 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8229 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1773047952612068353326003688) (Tr.node (-923121611232853654742236628)
    (Tr.node (1078180114638447971781305118) branch7851 branch8220) (Tr.node (0) branch8222
    branch8223)) (Tr.node (0) (Tr.node (0) branch7443 branch8039) (Tr.node (0) branch8224
    branch8041))) (Tr.node (0) (Tr.node (0) (Tr.node (1267252332219437482595377334) branch7854
    branch8043) (Tr.node (0) branch8226 branch8227)) (Tr.node (0) (Tr.node
    (-1087712065155674178230569211) branch7858 branch8228) (Tr.node (0) branch8047 branch8048))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8230 : Tr ℤ :=
  (Tr.node (0) (Tr.node (685307017543859649122807018) (Tr.node (420875420875420875420875420)
    (Tr.node (252525252525252525252525252) branch7783 .nil) .nil) (Tr.node (0) (Tr.node
    (-356633380884450784593437945) branch7073 .nil) .nil)) (Tr.node (0) (Tr.node
    (400641025641025641025641026) (Tr.node (165343915343915343915343915) branch7657 .nil)
    (Tr.node (0) branch5344 .nil)) (Tr.node (0) (Tr.node (312500000000000000000000000) branch6660
    .nil) (Tr.node (0) branch4694 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `844172545561434450323339214`. -/
def branch8231 : Tr ℤ :=
  (Tr.node (844172545561434450323339214) (Tr.node (-518476621417797888386123681) (Tr.node
    (-393081761006289308176100629) (Tr.node (-182748538011695906432748538) branch7811 .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) branch7259 .nil) (Tr.node (0) branch5285
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) branch7561 .nil)
    .nil) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6871 .nil) (Tr.node (0)
    branch4696 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8232 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737847222222222222222222222) (Tr.node (418526785714285714285714286)
    (Tr.node (0) branch7345 .nil) (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node (0)
    branch7075 .nil) (Tr.node (0) branch5081 .nil))) (Tr.node (0) (Tr.node
    (374455337690631808278867104) (Tr.node (-313676286072772898368883312) branch7455 .nil)
    (Tr.node (0) branch5477 .nil)) (Tr.node (0) (Tr.node (-300480769230769230769230769)
    branch5449 .nil) (Tr.node (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-618979785646452313118979786`. -/
def branch8233 : Tr ℤ :=
  (Tr.node (-618979785646452313118979786) (Tr.node (424382716049382716049382717) (Tr.node
    (-374251497005988023952095808) (Tr.node (-246791707798617966436327739) .nil .nil) (Tr.node
    (0) branch5760 .nil)) (Tr.node (0) (Tr.node (247524752475247524752475247) branch5880 .nil)
    .nil)) (Tr.node (0) (Tr.node (-361689814814814814814814815) (Tr.node
    (-282485875706214689265536723) branch7867 .nil) (Tr.node (0) branch5867 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch6875 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8234 : Tr ℤ :=
  (Tr.node (0) (Tr.node (645661157024793388429752067) (Tr.node (-429061784897025171624713959)
    (Tr.node (144675925925925925925925925) branch7776 .nil) (Tr.node (0) branch6079 .nil))
    (Tr.node (0) (Tr.node (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4730
    .nil))) (Tr.node (0) (Tr.node (-446428571428571428571428572) (Tr.node (0) branch6932 .nil)
    (Tr.node (0) branch5672 .nil)) (Tr.node (0) (Tr.node (0) branch5436 .nil) (Tr.node (0)
    branch4701 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8235 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-688932980599647266313932982) (Tr.node (-360082304526748971193415638)
    (Tr.node (257731958762886597938144329) branch8055 .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch6425 .nil) (Tr.node (0) branch4897 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (263713080168776371308016877) branch7462 .nil) .nil) (Tr.node (0)
    (Tr.node (-351782363977485928705440900) branch6174 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `694444444444444444444444447`. -/
def branch8236 : Tr ℤ :=
  (Tr.node (694444444444444444444444447) (Tr.node (-588037634408602150537634408) (Tr.node
    (337230215827338129496402878) (Tr.node (0) branch6396 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-337381916329284750337381916) branch7265 .nil) (Tr.node (0) branch5292
    .nil))) (Tr.node (0) (Tr.node (-408496732026143790849673204) (Tr.node (0) branch6614 .nil)
    (Tr.node (0) branch5869 .nil)) (Tr.node (0) (Tr.node (-284090909090909090909090909)
    branch6878 .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-99681020733652312599681020`. -/
def branch8237 : Tr ℤ :=
  (Tr.node (-99681020733652312599681020) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8238 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-581641285956006768189509306) (Tr.node (-413907284768211920529801324)
    (Tr.node (243664717348927875243664717) branch8237 .nil) (Tr.node (0) branch5760 .nil))
    (Tr.node (0) (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4452 .nil))) (Tr.node (0)
    (Tr.node (480030721966205837173579109) (Tr.node (-298685782556750298685782556) .nil .nil)
    (Tr.node (0) branch4686 .nil)) (Tr.node (0) (Tr.node (306372549019607843137254902) .nil .nil)
    (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2505452490498914822646871543`. -/
def branch8239 : Tr ℤ :=
  (Tr.node (-2505452490498914822646871543) (Tr.node (2400218032967720569339944885) (Tr.node
    (1643906613115044931461367876) (Tr.node (0) branch7862 branch8230) (Tr.node (0) branch8231
    branch8232)) (Tr.node (0) (Tr.node (-840854239977046994590854244) branch7865 branch8051)
    (Tr.node (0) branch7262 branch8052))) (Tr.node (0) (Tr.node (-1416257205839857661197402529)
    (Tr.node (-849214230544915748490723669) branch8233 branch8234) (Tr.node (0) branch8054
    branch8235)) (Tr.node (0) (Tr.node (0) branch8236 branch8058) (Tr.node (0) branch8238
    branch8059))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-126454223571067273646939807`. -/
def branch8240 : Tr ℤ :=
  (Tr.node (-126454223571067273646939807) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8241 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-619369369369369369369369371) (Tr.node (405844155844155844155844156)
    (Tr.node (253036437246963562753036437) branch8240 .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) branch7088 .nil) (Tr.node (0) branch4813 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-303030303030303030303030303) branch7666 .nil) (Tr.node (0) branch5678
    .nil)) (Tr.node (0) (Tr.node (0) branch5380 .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `916510508524397413286302177`. -/
def branch8242 : Tr ℤ :=
  (Tr.node (916510508524397413286302177) (Tr.node (0) (Tr.node (378024193548387096774193548)
    (Tr.node (-175070028011204481792717086) branch7571 .nil) (Tr.node (0) branch6278 .nil))
    (Tr.node (0) (Tr.node (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5297
    .nil))) (Tr.node (0) (Tr.node (368265993265993265993265994) (Tr.node
    (277777777777777777777777777) branch7877 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6675
    .nil) (Tr.node (0) branch4710 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8243 : Tr ℤ :=
  (Tr.node (0) (Tr.node (558035714285714285714285716) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) branch8061 .nil) (Tr.node (0) branch6070 .nil))
    (Tr.node (0) (Tr.node (-281954887218045112781954887) branch6779 .nil) .nil)) (Tr.node (0)
    (Tr.node (-407769869513641755634638199) (Tr.node (-205592105263157894736842105) .nil .nil)
    (Tr.node (0) branch5223 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947369) branch6478
    .nil) (Tr.node (0) branch4501 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-570672713529856386999244144`. -/
def branch8244 : Tr ℤ :=
  (Tr.node (-570672713529856386999244144) (Tr.node (0) (Tr.node (-289351851851851851851851852)
    (Tr.node (-249750249750249750249750249) branch6504 .nil) (Tr.node (0) branch6280 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4445 .nil))) (Tr.node (0) (Tr.node
    (-391604010025062656641604010) (Tr.node (-286368843069873997709049255) .nil .nil) (Tr.node
    (0) branch4724 .nil)) (Tr.node (0) (Tr.node (-303889789303079416531604538) branch6882 .nil)
    (Tr.node (0) branch4905 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `94055680963130173062452972`. -/
def branch8245 : Tr ℤ :=
  (Tr.node (94055680963130173062452972) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1036605118237771298995788795`. -/
def branch8246 : Tr ℤ :=
  (Tr.node (1036605118237771298995788795) (Tr.node (516141141141141141141141143) (Tr.node (0)
    (Tr.node (0) branch8245 .nil) (Tr.node (0) branch6283 .nil)) (Tr.node (0) (Tr.node
    (-350631136044880785413744740) branch7270 .nil) (Tr.node (0) branch5095 .nil))) (Tr.node (0)
    (Tr.node (473484848484848484848484849) (Tr.node (-208333333333333333333333333) branch7672
    .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node (-320512820512820512820512821)
    .nil .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `930059523809523809523809525`. -/
def branch8247 : Tr ℤ :=
  (Tr.node (930059523809523809523809525) (Tr.node (620039682539682539682539683) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) branch7077 .nil) (Tr.node (0) branch6288 .nil))
    (Tr.node (0) (Tr.node (0) branch7272 .nil) (Tr.node (0) branch5304 .nil))) (Tr.node (0)
    (Tr.node (462962962962962962962962963) (Tr.node (-212585034013605442176870748) branch7676
    .nil) (Tr.node (0) branch5684 .nil)) (Tr.node (0) (Tr.node (-316188870151770657672849915)
    branch6174 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8248 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713365243004418262150220915) (Tr.node (317028985507246376811594204)
    (Tr.node (205254515599343185550082101) branch7341 .nil) (Tr.node (0) branch5640 .nil))
    (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-419719169719169719169719171) (Tr.node (307125307125307125307125307) branch7473 .nil)
    (Tr.node (0) branch5493 .nil)) (Tr.node (0) (Tr.node (0) branch6482 .nil) (Tr.node (0)
    branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `92936802973977695167286245`. -/
def branch8249 : Tr ℤ :=
  (Tr.node (92936802973977695167286245) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8250 : Tr ℤ :=
  (Tr.node (0) (Tr.node (477430555555555555555555556) (Tr.node (389408099688473520249221183)
    (Tr.node (0) branch8249 .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0) (Tr.node
    (296208530805687203791469194) branch7274 .nil) .nil)) (Tr.node (0) (Tr.node
    (385802469135802469135802470) (Tr.node (216637781629116117850953206) branch7178 .nil)
    (Tr.node (0) branch5883 .nil)) (Tr.node (0) (Tr.node (256147540983606557377049181) branch6888
    .nil) (Tr.node (0) branch4713 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `850107038429406850459482040`. -/
def branch8251 : Tr ℤ :=
  (Tr.node (850107038429406850459482040) (Tr.node (686369509043927648578811370) (Tr.node
    (347222222222222222222222222) (Tr.node (0) branch7986 .nil) (Tr.node (0) branch6094 .nil))
    (Tr.node (0) (Tr.node (-354609929078014184397163120) branch7277 .nil) (Tr.node (0) branch4808
    .nil))) (Tr.node (0) (Tr.node (-454309449636552440290758049) (Tr.node
    (-300120048019207683073229291) branch7679 .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (324675324675324675324675324) branch6683 .nil) (Tr.node (0) branch4715 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8252 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3013974510539320715238215309) (Tr.node (0) (Tr.node
    (-905040378724589250905040380) branch7876 branch8241) (Tr.node (0) branch8242 branch8243))
    (Tr.node (0) (Tr.node (-795856279649604424957441650) branch8244 branch8063) (Tr.node (0)
    branch8246 branch8065))) (Tr.node (0) (Tr.node (-1330659180940619167562796310) (Tr.node
    (-1576594636392568723395791068) branch7880 branch8066) (Tr.node (0) branch8247 branch8248))
    (Tr.node (0) (Tr.node (-905181743917145470883187614) branch8250 branch8068) (Tr.node (0)
    branch8251 branch7884))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-126039828585833123266952356`. -/
def branch8253 : Tr ℤ :=
  (Tr.node (-126039828585833123266952356) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8254 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-418994413407821229050279330) (Tr.node
    (195312500000000000000000000) branch8253 .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0)
    (Tr.node (340136054421768707482993197) .nil .nil) (Tr.node (0) branch5106 .nil))) (Tr.node
    (0) (Tr.node (-456442357850808555033907147) (Tr.node (0) branch7682 .nil) .nil) (Tr.node (0)
    (Tr.node (-297619047619047619047619047) branch6686 .nil) (Tr.node (0) branch4718 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `875031001984126984126984129`. -/
def branch8255 : Tr ℤ :=
  (Tr.node (875031001984126984126984129) (Tr.node (477430555555555555555555556) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) branch6300 .nil) (Tr.node (0) branch6293 .nil))
    (Tr.node (0) (Tr.node (319284802043422733077905491) branch5695 .nil) (Tr.node (0) branch5309
    .nil))) (Tr.node (0) (Tr.node (443262411347517730496453901) (Tr.node
    (217013888888888888888888888) branch7887 .nil) (Tr.node (0) branch5889 .nil)) (Tr.node (0)
    (Tr.node (269396551724137931034482759) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8256 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (411184210526315789473684211) (Tr.node
    (-269541778975741239892183288) branch7581 .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) branch7100 .nil) (Tr.node (0) branch5108 .nil)))
    (Tr.node (0) (Tr.node (461154513888888888888888889) (Tr.node (297619047619047619047619047)
    branch7110 .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node
    (330687830687830687830687831) branch6489 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-720961864829789358091244887`. -/
def branch8257 : Tr ℤ :=
  (Tr.node (-720961864829789358091244887) (Tr.node (-552208835341365461847389559) (Tr.node
    (378787878787878787878787879) (Tr.node (248015873015873015873015873) branch7911 .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) branch6784 .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-294985250737463126843657817) branch7687 .nil) (Tr.node (0) branch5693
    .nil)) (Tr.node (0) (Tr.node (-236742424242424242424242424) branch5436 .nil) (Tr.node (0)
    branch4722 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8258 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720796130952380952380952383) (Tr.node (-365039632874426366291197330)
    (Tr.node (0) branch8073 .nil) (Tr.node (0) branch5894 .nil)) (Tr.node (0) (Tr.node
    (-286041189931350114416475972) branch5493 .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0)
    (Tr.node (-488281250000000000000000000) (Tr.node (295159386068476977567886658) branch7482
    .nil) (Tr.node (0) branch5501 .nil)) (Tr.node (0) (Tr.node (-328947368421052631578947368)
    branch6491 .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-126550240445456846368008099`. -/
def branch8259 : Tr ℤ :=
  (Tr.node (-126550240445456846368008099) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8260 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-510899182561307901907356948) (Tr.node (372023809523809523809523810)
    (Tr.node (218722659667541557305336832) branch8259 .nil) (Tr.node (0) branch6104 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (292397660818713450292397660) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-330396475770925110132158590) branch6098 .nil) (Tr.node (0) branch4724
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-102796052631578947368421052`. -/
def branch8261 : Tr ℤ :=
  (Tr.node (-102796052631578947368421052) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-655045351473922902494331068`. -/
def branch8262 : Tr ℤ :=
  (Tr.node (-655045351473922902494331068) (Tr.node (-620039682539682539682539683) (Tr.node
    (-297619047619047619047619047) (Tr.node (0) branch8261 .nil) (Tr.node (0) branch6298 .nil))
    (Tr.node (0) (Tr.node (-343642611683848797250859106) branch7283 .nil) (Tr.node (0) branch5316
    .nil))) (Tr.node (0) (Tr.node (-424551188743328481319747696) (Tr.node
    (267094017094017094017094017) branch7891 .nil) (Tr.node (0) branch5695 .nil)) (Tr.node (0)
    (Tr.node (-289351851851851851851851851) branch6693 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8263 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) branch5891 .nil)
    .nil) (Tr.node (0) (Tr.node (246710526315789473684210526) branch6312 .nil) (Tr.node (0)
    branch5114 .nil))) (Tr.node (0) (Tr.node (-409958258795468097793679190) (Tr.node
    (-196540880503144654088050314) branch7485 .nil) (Tr.node (0) branch4929 .nil)) (Tr.node (0)
    (Tr.node (-350140056022408963585434174) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-123548307388188781813689152`. -/
def branch8264 : Tr ℤ :=
  (Tr.node (-123548307388188781813689152) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `759755291005291005291005293`. -/
def branch8265 : Tr ℤ :=
  (Tr.node (759755291005291005291005293) (Tr.node (0) (Tr.node (-384615384615384615384615384)
    (Tr.node (218531468531468531468531468) branch8264 .nil) (Tr.node (0) branch6300 .nil))
    (Tr.node (0) (Tr.node (252016129032258064516129032) branch7285 .nil) (Tr.node (0) branch5318
    .nil))) (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node
    (-220458553791887125220458553) .nil .nil) (Tr.node (0) branch4938 .nil)) (Tr.node (0)
    (Tr.node (289351851851851851851851852) branch6174 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1762351939794378697364194915`. -/
def branch8266 : Tr ℤ :=
  (Tr.node (-1762351939794378697364194915) (Tr.node (-1421837351089145185391493762) (Tr.node (0)
    (Tr.node (1005842151675485008818342154) branch7886 branch8254) (Tr.node (0) branch8255
    branch8256)) (Tr.node (0) (Tr.node (0) branch7889 branch8072) (Tr.node (0) branch8257
    branch8258))) (Tr.node (0) (Tr.node (1779731247043857837326328293) (Tr.node
    (1322751322751322751322751323) branch7890 branch8260) (Tr.node (0) branch8262 branch8263))
    (Tr.node (0) (Tr.node (-913983030072303889758919741) branch8265 branch8078) (Tr.node (0)
    branch7693 branch8079))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `74404761904761904761904761`. -/
def branch8267 : Tr ℤ :=
  (Tr.node (74404761904761904761904761) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8268 : Tr ℤ :=
  (Tr.node (0) (Tr.node (675154320987654320987654322) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) branch8267 .nil) (Tr.node (0) branch6109 .nil)) (Tr.node (0)
    (Tr.node (-357398141529664045746962115) branch7108 .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node (226449275362318840579710144)
    branch7696 .nil) (Tr.node (0) branch5701 .nil)) (Tr.node (0) (Tr.node
    (272925764192139737991266376) .nil .nil) (Tr.node (0) branch4730 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `103519668737060041407867494`. -/
def branch8269 : Tr ℤ :=
  (Tr.node (103519668737060041407867494) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `891739954239954239954239956`. -/
def branch8270 : Tr ℤ :=
  (Tr.node (891739954239954239954239956) (Tr.node (-522019741837509491268033410) (Tr.node
    (-394321766561514195583596215) (Tr.node (231481481481481481481481481) branch8269 .nil)
    (Tr.node (0) branch6307 .nil)) (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0)
    branch5322 .nil))) (Tr.node (0) (Tr.node (448994252873563218390804598) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch5703 .nil)) (Tr.node (0) (Tr.node
    (292968750000000000000000000) branch6909 .nil) (Tr.node (0) branch4732 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8271 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (202922077922077922077922077) branch8081 .nil) (Tr.node (0) branch6112 .nil)) (Tr.node (0)
    (Tr.node (263713080168776371308016878) branch7110 .nil) (Tr.node (0) branch4918 .nil)))
    (Tr.node (0) (Tr.node (367254273504273504273504275) (Tr.node (-314267756128221244500314267)
    branch4759 .nil) .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `917658730158730158730158733`. -/
def branch8272 : Tr ℤ :=
  (Tr.node (917658730158730158730158733) (Tr.node (651041666666666666666666667) (Tr.node
    (372023809523809523809523810) (Tr.node (137061403508771929824561403) branch6512 .nil)
    (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil
    .nil) (Tr.node (0) branch5327 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-296384113811499703615886188) branch6563 .nil) (Tr.node (0) branch5705 .nil)) (Tr.node (0)
    (Tr.node (0) branch6705 .nil) (Tr.node (0) branch4735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8273 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-544034818228366615463389659) (Tr.node (-361689814814814814814814815)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0)
    (Tr.node (239463601532567049808429119) branch7114 .nil) .nil)) (Tr.node (0) (Tr.node
    (-428348909657320872274143303) (Tr.node (240384615384615384615384615) branch7496 .nil)
    (Tr.node (0) branch5515 .nil)) (Tr.node (0) (Tr.node (-279017857142857142857142857)
    branch6499 .nil) (Tr.node (0) branch4526 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `93562874251497005988023952`. -/
def branch8274 : Tr ℤ :=
  (Tr.node (93562874251497005988023952) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8275 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) (Tr.node
    (-255232261357835630423685553) branch8274 .nil) (Tr.node (0) branch6312 .nil)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) branch7296 .nil) .nil)) (Tr.node (0) (Tr.node
    (405092592592592592592592593) (Tr.node (-182748538011695906432748538) branch7900 .nil)
    (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node (-314861460957178841309823678)
    branch6176 .nil) (Tr.node (0) branch4739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8276 : Tr ℤ :=
  (Tr.node (0) (Tr.node (474330357142857142857142859) (Tr.node (-361420900454357703428335399)
    (Tr.node (238549618320610687022900763) branch8088 .nil) (Tr.node (0) branch5536 .nil))
    (Tr.node (0) (Tr.node (0) branch7119 .nil) (Tr.node (0) branch4929 .nil))) (Tr.node (0)
    (Tr.node (481204710144927536231884058) (Tr.node (306372549019607843137254901) .nil .nil)
    (Tr.node (0) branch5518 .nil)) (Tr.node (0) (Tr.node (0) branch6502 .nil) (Tr.node (0)
    branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-602217436388290659647443569`. -/
def branch8277 : Tr ℤ :=
  (Tr.node (-602217436388290659647443569) (Tr.node (0) (Tr.node (-387797311271975180972078594)
    (Tr.node (188253012048192771084337349) branch8077 .nil) (Tr.node (0) branch6314 .nil))
    (Tr.node (0) (Tr.node (-338066260987153482082488167) branch7298 .nil) (Tr.node (0) branch4764
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-288184438040345821325648414) branch7903 .nil)
    .nil) (Tr.node (0) (Tr.node (-254065040650406504065040650) branch6916 .nil) (Tr.node (0)
    branch4741 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-125786163522012578616352201`. -/
def branch8278 : Tr ℤ :=
  (Tr.node (-125786163522012578616352201) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-725676072898295120517342742`. -/
def branch8279 : Tr ℤ :=
  (Tr.node (-725676072898295120517342742) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) branch8278 .nil) (Tr.node (0) branch6316 .nil))
    (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132
    .nil))) (Tr.node (0) (Tr.node (482253086419753086419753086) (Tr.node
    (276854928017718715393133997) branch7707 .nil) (Tr.node (0) branch5116 .nil)) (Tr.node (0)
    (Tr.node (282379518072289156626506024) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8280 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-906337581937710861019650506) (Tr.node
    (1068018353174603174603174606) branch7894 branch8268) (Tr.node (0) branch8270 branch8271))
    (Tr.node (0) (Tr.node (-869849213769358959921573355) branch7896 branch8084) (Tr.node (0)
    branch8272 branch8273))) (Tr.node (0) (Tr.node (1977334134211601614097417177) (Tr.node
    (1198639787298935168609354075) branch8086 branch8087) (Tr.node (0) branch8275 branch8276))
    (Tr.node (0) (Tr.node (1484984326609874855488890582) branch8277 branch7706) (Tr.node (0)
    branch8279 branch8091))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-124161907126893469083685125`. -/
def branch8281 : Tr ℤ :=
  (Tr.node (-124161907126893469083685125) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-724418555300908242084712674`. -/
def branch8282 : Tr ℤ :=
  (Tr.node (-724418555300908242084712674) (Tr.node (-607638888888888888888888889) (Tr.node
    (372023809523809523809523810) (Tr.node (189393939393939393939393939) branch8281 .nil)
    (Tr.node (0) branch6319 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch4749 .nil))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (-220458553791887125220458553) branch7908 .nil) (Tr.node (0) branch5713 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4746 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8283 : Tr ℤ :=
  (Tr.node (0) (Tr.node (548245614035087719298245615) (Tr.node (-416666666666666666666666666)
    (Tr.node (-270124257158292814694759589) branch7676 .nil) (Tr.node (0) branch6121 .nil))
    (Tr.node (0) (Tr.node (-280059746079163554891710232) branch6337 .nil) .nil)) (Tr.node (0)
    (Tr.node (444613821138211382113821139) (Tr.node (234962406015037593984962406) branch6176
    .nil) (Tr.node (0) branch5528 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466)
    branch6512 .nil) (Tr.node (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `93843843843843843843843843`. -/
def branch8284 : Tr ℤ :=
  (Tr.node (93843843843843843843843843) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `976800976800976800976800980`. -/
def branch8285 : Tr ℤ :=
  (Tr.node (976800976800976800976800980) (Tr.node (-557583130575831305758313058) (Tr.node (0)
    (Tr.node (241545893719806763285024154) branch8284 .nil) (Tr.node (0) branch6322 .nil))
    (Tr.node (0) (Tr.node (328947368421052631578947368) branch6833 .nil) (Tr.node (0) branch5338
    .nil))) (Tr.node (0) (Tr.node (414299242424242424242424242) (Tr.node (0) branch7715 .nil)
    (Tr.node (0) branch4951 .nil)) (Tr.node (0) (Tr.node (-318066157760814249363867684) .nil
    .nil) (Tr.node (0) branch4749 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8286 : Tr ℤ :=
  (Tr.node (0) (Tr.node (687482595377332219437482596) (Tr.node (319809941520467836257309942)
    (Tr.node (-274876305662451896646509070) branch5921 .nil) (Tr.node (0) branch5921 .nil))
    (Tr.node (0) (Tr.node (-262605042016806722689075630) branch7128 .nil) (Tr.node (0) branch4609
    .nil))) (Tr.node (0) (Tr.node (491898148148148148148148149) (Tr.node (0) branch6504 .nil)
    (Tr.node (0) branch5532 .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) branch6514
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762284080298786181139122318`. -/
def branch8287 : Tr ℤ :=
  (Tr.node (762284080298786181139122318) (Tr.node (0) (Tr.node (310945273631840796019900497)
    (Tr.node (-161082474226804123711340206) .nil .nil) (Tr.node (0) branch6516 .nil)) (Tr.node
    (0) (Tr.node (305250305250305250305250305) .nil .nil) (Tr.node (0) branch5340 .nil)))
    (Tr.node (0) (Tr.node (-390450691655510932619366354) (Tr.node (-282326369282891022021456804)
    branch7911 .nil) .nil) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6925 .nil)
    (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `115580212667591308368007397`. -/
def branch8288 : Tr ℤ :=
  (Tr.node (115580212667591308368007397) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `814060433201058201058201061`. -/
def branch8289 : Tr ℤ :=
  (Tr.node (814060433201058201058201061) (Tr.node (-536690085870413739266198283) (Tr.node
    (-399361022364217252396166134) (Tr.node (0) branch8288 .nil) (Tr.node (0) branch6325 .nil))
    (Tr.node (0) (Tr.node (258264462809917355371900826) branch7309 .nil) .nil)) (Tr.node (0)
    (Tr.node (372023809523809523809523809) (Tr.node (-292911540714704159343878148) branch7913
    .nil) (Tr.node (0) branch5719 .nil)) (Tr.node (0) (Tr.node (-313807531380753138075313808)
    branch6720 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `122850122850122850122850122`. -/
def branch8290 : Tr ℤ :=
  (Tr.node (122850122850122850122850122) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-704793308210574397624757339`. -/
def branch8291 : Tr ℤ :=
  (Tr.node (-704793308210574397624757339) (Tr.node (670770202020202020202020202) (Tr.node (0)
    (Tr.node (0) branch8290 .nil) (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node
    (-352360817477096546863988724) branch7312 .nil) (Tr.node (0) branch5146 .nil))) (Tr.node (0)
    (Tr.node (-448028673835125448028673836) (Tr.node (280583613916947250280583613) branch7720
    .nil) (Tr.node (0) branch5721 .nil)) (Tr.node (0) (Tr.node (0) branch6722 .nil) (Tr.node (0)
    branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8292 : Tr ℤ :=
  (Tr.node (0) (Tr.node (708616780045351473922902496) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) branch7676 .nil) (Tr.node (0) branch5926 .nil)) (Tr.node (0)
    (Tr.node (277777777777777777777777778) branch5695 .nil) (Tr.node (0) branch4945 .nil)))
    (Tr.node (0) (Tr.node (-434027777777777777777777778) (Tr.node (242248062015503875968992248)
    branch7513 .nil) (Tr.node (0) branch4749 .nil)) (Tr.node (0) (Tr.node
    (-362318840579710144927536232) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3626950884282995630224912992`. -/
def branch8293 : Tr ℤ :=
  (Tr.node (3626950884282995630224912992) (Tr.node (-1590274516290958890734462000) (Tr.node (0)
    (Tr.node (0) branch7907 branch7711) (Tr.node (0) branch8282 branch8283)) (Tr.node (0)
    (Tr.node (-831614083493782741903042659) branch7712 branch8096) (Tr.node (0) branch8285
    branch8286))) (Tr.node (0) (Tr.node (2034370508940084695306610526) (Tr.node
    (1167650753040007425972338257) branch8287 branch7131) (Tr.node (0) branch8289 branch8100))
    (Tr.node (0) (Tr.node (-839272001552703307089272004) branch7916 branch8102) (Tr.node (0)
    branch8291 branch8292))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8294 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-632440476190476190476190477) (Tr.node (353107344632768361581920904)
    (Tr.node (-186011904761904761904761904) branch5120 .nil) (Tr.node (0) branch6134 .nil))
    (Tr.node (0) (Tr.node (-358422939068100358422939068) .nil .nil) (Tr.node (0) branch5149
    .nil))) (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node
    (-302846759539672925499697153) branch7724 .nil) (Tr.node (0) branch5725 .nil)) (Tr.node (0)
    (Tr.node (0) branch6726 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8295 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-494416007445323406235458353) (Tr.node (-457875457875457875457875458)
    (Tr.node (-204248366013071895424836601) branch4764 .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) branch6925 .nil) (Tr.node (0) branch5151 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (297619047619047619047619047) branch7519 .nil) (Tr.node (0) branch4560
    .nil)) (Tr.node (0) (Tr.node (304383116883116883116883117) branch6527 .nil) (Tr.node (0)
    branch4551 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-567968103513127209809674268`. -/
def branch8296 : Tr ℤ :=
  (Tr.node (-567968103513127209809674268) (Tr.node (567574786324786324786324787) (Tr.node
    (360576923076923076923076923) .nil (Tr.node (0) branch6334 .nil)) (Tr.node (0) (Tr.node
    (306372549019607843137254901) branch7318 .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (250000000000000000000000000) branch7920 .nil) (Tr.node (0) branch5930
    .nil)) (Tr.node (0) (Tr.node (303398058252427184466019417) branch6936 .nil) (Tr.node (0)
    branch4949 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-779815894611812979159917938`. -/
def branch8297 : Tr ℤ :=
  (Tr.node (-779815894611812979159917938) (Tr.node (-651041666666666666666666667) (Tr.node
    (390625000000000000000000000) (Tr.node (-257864878803506962351727694) branch7335 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch7320 .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (247279920870425321463897131) .nil .nil) (Tr.node (0)
    branch5730 .nil)) (Tr.node (0) (Tr.node (-320239111870196413321947054) branch6730 .nil)
    (Tr.node (0) branch4759 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `104036620890553474823137744`. -/
def branch8298 : Tr ℤ :=
  (Tr.node (104036620890553474823137744) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8299 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-402792696025778732545649839) (Tr.node
    (191717791411042944785276073) branch8298 .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (288350634371395617070357554) branch6504 .nil) (Tr.node (0) branch5354 .nil)))
    (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node (284090909090909090909090909)
    branch4759 .nil) .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6734 .nil)
    (Tr.node (0) branch4762 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-123915737298636926889714993`. -/
def branch8300 : Tr ℤ :=
  (Tr.node (-123915737298636926889714993) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-614570614570614570614570616`. -/
def branch8301 : Tr ℤ :=
  (Tr.node (-614570614570614570614570616) (Tr.node (471536351165980795610425242) (Tr.node (0)
    (Tr.node (241545893719806763285024154) branch8300 .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch7323 .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288850375505488157134604274) branch7925 .nil) (Tr.node (0) branch5938
    .nil)) (Tr.node (0) (Tr.node (-307629204265791632485643970) branch6174 .nil) (Tr.node (0)
    branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8302 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-749684343434343434343434343) (Tr.node (-449101796407185628742514970)
    (Tr.node (0) branch8114 .nil) (Tr.node (0) branch6143 .nil)) (Tr.node (0) (Tr.node
    (-278396436525612472160356347) branch7142 .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0)
    (Tr.node (363756613756613756613756614) (Tr.node (259605399792315680166147455) .nil .nil)
    (Tr.node (0) branch4966 .nil)) (Tr.node (0) (Tr.node (343406593406593406593406593) branch6535
    .nil) (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `94410876132930513595166163`. -/
def branch8303 : Tr ℤ :=
  (Tr.node (94410876132930513595166163) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8304 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-592161929371231696813092163) (Tr.node (416666666666666666666666666)
    (Tr.node (216450216450216450216450216) branch8303 .nil) (Tr.node (0) branch4938 .nil))
    (Tr.node (0) (Tr.node (-279017857142857142857142857) branch7326 .nil) .nil)) (Tr.node (0)
    (Tr.node (484496124031007751937984496) (Tr.node (-204248366013071895424836601) branch5760
    .nil) (Tr.node (0) branch5736 .nil)) (Tr.node (0) (Tr.node (-324675324675324675324675324)
    branch6738 .nil) (Tr.node (0) branch4766 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8305 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1983086639342643693483479185) (Tr.node (-956998045880537856655178649)
    (Tr.node (-897170462387853692201518291) branch7919 branch8294) (Tr.node (0) branch7518
    branch8295)) (Tr.node (0) (Tr.node (-1729444283583537969502881789) branch8296 branch8107)
    (Tr.node (0) branch8297 branch8109))) (Tr.node (0) (Tr.node (1954453895288325410119458815)
    (Tr.node (-879197151126975688379197156) branch8110 branch8112) (Tr.node (0) branch8299
    branch8113)) (Tr.node (0) (Tr.node (1537685557011214905951748060) branch8301 branch8302)
    (Tr.node (0) branch8304 branch8116))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `815145502645502645502645503`. -/
def branch8306 : Tr ℤ :=
  (Tr.node (815145502645502645502645503) (Tr.node (569661458333333333333333334) (Tr.node
    (-391849529780564263322884013) (Tr.node (237416904083570750237416904) branch5252 .nil)
    (Tr.node (0) branch6341 .nil)) (Tr.node (0) (Tr.node (-231481481481481481481481481)
    branch7331 .nil) (Tr.node (0) branch5359 .nil))) (Tr.node (0) (Tr.node
    (445156695156695156695156695) (Tr.node (-289855072463768115942028985) branch7931 .nil)
    (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (0) branch6947 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8307 : Tr ℤ :=
  (Tr.node (0) (Tr.node (737028301886792452830188680) (Tr.node (-452352231604342581423401689)
    (Tr.node (148809523809523809523809523) branch7962 .nil) (Tr.node (0) branch5169 .nil))
    (Tr.node (0) (Tr.node (244140625000000000000000000) .nil .nil) (Tr.node (0) branch5159
    .nil))) (Tr.node (0) (Tr.node (452898550724637681159420291) (Tr.node
    (300480769230769230769230769) branch7531 .nil) (Tr.node (0) branch5552 .nil)) (Tr.node (0)
    (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4564 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-125093820365273955466599949`. -/
def branch8308 : Tr ℤ :=
  (Tr.node (-125093820365273955466599949) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-730146092407238904054190680`. -/
def branch8309 : Tr ℤ :=
  (Tr.node (-730146092407238904054190680) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch8308 .nil)
    (Tr.node (0) branch6159 .nil)) (Tr.node (0) (Tr.node (0) branch7335 .nil) (Tr.node (0)
    branch5362 .nil))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (245821042281219272369714847) branch7739 .nil) (Tr.node (0) branch5743 .nil)) (Tr.node (0)
    (Tr.node (317258883248730964467005076) branch6425 .nil) (Tr.node (0) branch4773 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706469456469456469456469457`. -/
def branch8310 : Tr ℤ :=
  (Tr.node (706469456469456469456469457) (Tr.node (526094276094276094276094276) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) .nil .nil) (Tr.node (0) branch6542 .nil)) (Tr.node
    (0) (Tr.node (0) branch7534 .nil) (Tr.node (0) branch5364 .nil))) (Tr.node (0) (Tr.node
    (416666666666666666666666667) (Tr.node (234741784037558685446009389) .nil .nil) (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (-297383029341792228390166534) branch6953 .nil)
    (Tr.node (0) branch4968 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-123609394313967861557478368`. -/
def branch8311 : Tr ℤ :=
  (Tr.node (-123609394313967861557478368) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-584591560201316298877274490`. -/
def branch8312 : Tr ℤ :=
  (Tr.node (-584591560201316298877274490) (Tr.node (574945887445887445887445888) (Tr.node
    (320512820512820512820512821) (Tr.node (0) branch8311 .nil) (Tr.node (0) branch6049 .nil))
    (Tr.node (0) (Tr.node (-336700336700336700336700336) .nil .nil) (Tr.node (0) branch5367
    .nil))) (Tr.node (0) (Tr.node (-406787540678754067875406788) (Tr.node (0) branch7939 .nil)
    (Tr.node (0) branch5705 .nil)) (Tr.node (0) (Tr.node (0) branch6957 .nil) (Tr.node (0)
    branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-812999549701677361251829340`. -/
def branch8313 : Tr ℤ :=
  (Tr.node (-812999549701677361251829340) (Tr.node (528033794162826420890937021) (Tr.node
    (390625000000000000000000000) (Tr.node (215331610680447889750215331) branch6547 .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) branch7341 .nil) (Tr.node (0) branch5164
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) branch7581 .nil)
    (Tr.node (0) branch5288 .nil)) (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil)
    (Tr.node (0) branch4779 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8314 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2146737141329490084338594951) (Tr.node (0) (Tr.node
    (1017160336356764928193499625) branch7930 branch7737) (Tr.node (0) branch8306 branch8307))
    (Tr.node (0) (Tr.node (1236123769018505860611123771) branch7934 branch7935) (Tr.node (0)
    branch8309 branch8120))) (Tr.node (0) (Tr.node (-1247002253291299753121606938) (Tr.node
    (1110156576336675020885547204) branch8310 branch8121) (Tr.node (0) branch7938 branch8122))
    (Tr.node (0) (Tr.node (0) branch8312 branch8125) (Tr.node (0) branch8313 branch8126))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `122729504172803141875306823`. -/
def branch8315 : Tr ℤ :=
  (Tr.node (122729504172803141875306823) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8316 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444446) (Tr.node (403225806451612903225806452)
    (Tr.node (239463601532567049808429118) branch8315 .nil) (Tr.node (0) branch5891 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch5167 .nil))) (Tr.node (0) (Tr.node
    (496031746031746031746031746) (Tr.node (251762336354481369587109768) branch7749 .nil)
    (Tr.node (0) branch5752 .nil)) (Tr.node (0) (Tr.node (-328659070990359333917616126)
    branch5695 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8317 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (344669117647058823529411764) (Tr.node
    (-157828282828282828282828282) branch6934 .nil) (Tr.node (0) branch6352 .nil)) (Tr.node (0)
    (Tr.node (325520833333333333333333333) branch7345 .nil) (Tr.node (0) branch5372 .nil)))
    (Tr.node (0) (Tr.node (449640287769784172661870504) (Tr.node (-291205591147350029120559114)
    branch7943 .nil) .nil) (Tr.node (0) (Tr.node (-281531531531531531531531531) branch6962 .nil)
    (Tr.node (0) branch4782 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8318 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-491215903837263060564031441) (Tr.node (456204379562043795620437956)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch6163 .nil)) (Tr.node
    (0) (Tr.node (-212585034013605442176870748) branch7155 .nil) (Tr.node (0) branch5169 .nil)))
    (Tr.node (0) (Tr.node (-405604719764011799410029500) (Tr.node (0) branch7544 .nil) .nil)
    (Tr.node (0) (Tr.node (-348189415041782729805013928) branch6555 .nil) (Tr.node (0) branch4580
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `93984962406015037593984962`. -/
def branch8319 : Tr ℤ :=
  (Tr.node (93984962406015037593984962) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8320 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-565843621399176954732510289) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) branch8319 .nil) .nil) (Tr.node (0) (Tr.node
    (-349895031490552834149755073) branch6583 .nil) .nil)) (Tr.node (0) (Tr.node
    (-441250630358043368633383763) (Tr.node (222419928825622775800711743) branch7753 .nil)
    (Tr.node (0) branch5754 .nil)) (Tr.node (0) (Tr.node (-229779411764705882352941176)
    branch5921 .nil) (Tr.node (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-124843945068664169787765293`. -/
def branch8321 : Tr ℤ :=
  (Tr.node (-124843945068664169787765293) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `841187169312169312169312173`. -/
def branch8322 : Tr ℤ :=
  (Tr.node (841187169312169312169312173) (Tr.node (0) (Tr.node (334224598930481283422459893)
    (Tr.node (-202922077922077922077922077) branch8321 .nil) (Tr.node (0) branch6358 .nil))
    (Tr.node (0) (Tr.node (0) branch6176 .nil) (Tr.node (0) branch5378 .nil))) (Tr.node (0)
    (Tr.node (-413359788359788359788359789) (Tr.node (277777777777777777777777777) .nil .nil)
    (Tr.node (0) branch5757 .nil)) (Tr.node (0) (Tr.node (-315391084945332211942809084)
    branch6759 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8323 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-362318840579710144927536232) (Tr.node
    (-192901234567901234567901234) branch8132 .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (-284738041002277904328018223) branch7161 .nil) (Tr.node (0) branch4573 .nil)))
    (Tr.node (0) (Tr.node (-417425622343655130540376443) (Tr.node (-243664717348927875243664717)
    branch6962 .nil) .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch6560 .nil)
    (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `990532529884381736233588089`. -/
def branch8324 : Tr ℤ :=
  (Tr.node (990532529884381736233588089) (Tr.node (-685307017543859649122807018) (Tr.node
    (-416204217536071032186459489) (Tr.node (194704049844236760124610591) branch7676 .nil)
    (Tr.node (0) branch6170 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0)
    (Tr.node (-452196382428940568475452197) (Tr.node (289351851851851851851851851) branch7762
    .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch6159 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8325 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1438955480746017315405546076) (Tr.node (-2324604781979855842168169485)
    (Tr.node (-792802876136209469542802878) branch7942 branch8316) (Tr.node (0) branch8317
    branch8318)) (Tr.node (0) (Tr.node (0) branch7946 branch8128) (Tr.node (0) branch8320
    branch8129))) (Tr.node (0) (Tr.node (-1048602013943052735479723257) (Tr.node
    (1236336091454125509853064038) branch8130 branch8131) (Tr.node (0) branch8322 branch8323))
    (Tr.node (0) (Tr.node (-982703061269041436852268282) branch7950 branch8135) (Tr.node (0)
    branch8324 branch8136))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `93144560357675111773472429`. -/
def branch8326 : Tr ℤ :=
  (Tr.node (93144560357675111773472429) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8327 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-519652305366591080876795164) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) branch8326 .nil) (Tr.node (0) branch5741 .nil))
    (Tr.node (0) (Tr.node (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (364583333333333333333333334) (Tr.node (-205592105263157894736842105) branch7956 .nil)
    (Tr.node (0) branch4796 .nil)) (Tr.node (0) (Tr.node (-310173697270471464019851117)
    branch6563 .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8328 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (-270416441319632233639805300) branch8138 .nil) (Tr.node (0) branch6176 .nil)) (Tr.node (0)
    (Tr.node (0) branch7167 .nil) (Tr.node (0) branch5184 .nil))) (Tr.node (0) (Tr.node
    (466008771929824561403508772) .nil (Tr.node (0) branch5575 .nil)) (Tr.node (0) (Tr.node
    (-346901017576318223866790010) branch6567 .nil) (Tr.node (0) branch4597 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `104297037964121818940342094`. -/
def branch8329 : Tr ℤ :=
  (Tr.node (104297037964121818940342094) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `952327615634067246970472780`. -/
def branch8330 : Tr ℤ :=
  (Tr.node (952327615634067246970472780) (Tr.node (520833333333333333333333334) (Tr.node
    (355113636363636363636363636) (Tr.node (-257069408740359897172236503) branch8329 .nil)
    (Tr.node (0) branch6367 .nil)) (Tr.node (0) (Tr.node (-217013888888888888888888888)
    branch7356 .nil) .nil)) (Tr.node (0) (Tr.node (469219219219219219219219220) (Tr.node
    (270562770562770562770562770) branch6788 .nil) .nil) (Tr.node (0) (Tr.node
    (294348508634222919937205652) branch6769 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-865472056878306878306878309`. -/
def branch8331 : Tr ℤ :=
  (Tr.node (-865472056878306878306878309) (Tr.node (-468643490115882753919563737) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) (Tr.node
    (0) branch6369 .nil)) (Tr.node (0) (Tr.node (0) branch7558 .nil) (Tr.node (0) branch5338
    .nil))) (Tr.node (0) (Tr.node (-391498881431767337807606265) (Tr.node (0) branch7962 .nil)
    (Tr.node (0) branch5976 .nil)) (Tr.node (0) (Tr.node (260416666666666666666666667) branch6981
    .nil) (Tr.node (0) branch4992 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8332 : Tr ℤ :=
  (Tr.node (0) (Tr.node (600961538461538461538461539) (Tr.node (357142857142857142857142857)
    (Tr.node (-263574064312071692145492883) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch7172 .nil) (Tr.node (0) branch5190 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (286368843069873997709049255) branch7772 .nil) .nil) (Tr.node (0)
    (Tr.node (318336162988115449915110357) branch6771 .nil) (Tr.node (0) branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-124719381391868296333250187`. -/
def branch8333 : Tr ℤ :=
  (Tr.node (-124719381391868296333250187) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-678301399455245609091762940`. -/
def branch8334 : Tr ℤ :=
  (Tr.node (-678301399455245609091762940) (Tr.node (623532863849765258215962442) (Tr.node
    (-400213447171824973319103522) (Tr.node (191131498470948012232415902) branch8333 .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil
    .nil) (Tr.node (0) branch4584 .nil))) (Tr.node (0) (Tr.node (-428291727851199216837983358)
    (Tr.node (256147540983606557377049180) branch6833 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (0) branch6773 .nil) (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8335 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-511063011063011063011063014) (Tr.node (0) (Tr.node
    (227066303360581289736603088) branch7783 .nil) (Tr.node (0) branch6182 .nil)) (Tr.node (0)
    (Tr.node (267857142857142857142857143) branch7175 .nil) .nil)) (Tr.node (0) (Tr.node
    (-413359788359788359788359789) (Tr.node (237642585551330798479087452) branch6367 .nil)
    (Tr.node (0) branch4732 .nil)) (Tr.node (0) (Tr.node (-352112676056338028169014085) .nil
    .nil) (Tr.node (0) branch4604 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-123731749566938876515713932`. -/
def branch8336 : Tr ℤ :=
  (Tr.node (-123731749566938876515713932) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-596225223090894732685777464`. -/
def branch8337 : Tr ℤ :=
  (Tr.node (-596225223090894732685777464) (Tr.node (454695767195767195767195768) (Tr.node
    (357142857142857142857142857) (Tr.node (208855472013366750208855472) branch8336 .nil)
    (Tr.node (0) branch6373 .nil)) (Tr.node (0) (Tr.node (0) branch7359 .nil) (Tr.node (0)
    branch5389 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil
    .nil) (Tr.node (0) branch5979 .nil)) (Tr.node (0) (Tr.node (292968750000000000000000000)
    branch5891 .nil) (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-86088154269972451790633608`. -/
def branch8338 : Tr ℤ :=
  (Tr.node (-86088154269972451790633608) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1271081349206349206349206353`. -/
def branch8339 : Tr ℤ :=
  (Tr.node (-1271081349206349206349206353) (Tr.node (659282700421940928270042195) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) branch8338 .nil) (Tr.node (0) branch6375 .nil))
    (Tr.node (0) (Tr.node (-352858151023288637967537050) .nil .nil) (Tr.node (0) branch5192
    .nil))) (Tr.node (0) (Tr.node (-449409347714432460195172059) (Tr.node
    (-186011904761904761904761904) branch7776 .nil) (Tr.node (0) branch5770 .nil)) (Tr.node (0)
    (Tr.node (294811320754716981132075471) .nil .nil) (Tr.node (0) branch4798 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2265220769401350142409787683`. -/
def branch8340 : Tr ℤ :=
  (Tr.node (-2265220769401350142409787683) (Tr.node (0) (Tr.node (-993075855497032528295395344)
    (Tr.node (-766594516594516594516594520) branch7955 branch7766) (Tr.node (0) branch8327
    branch8328)) (Tr.node (0) (Tr.node (1207277584744690007847902589) branch7959 branch7960)
    (Tr.node (0) branch8330 branch8140))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1218889236981342244500139240) branch8331 branch8332) (Tr.node (0) branch8334 branch8335))
    (Tr.node (0) (Tr.node (1463282223516141644796615561) branch8337 branch7775) (Tr.node (0)
    branch8339 branch8143))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8341 : Tr ℤ :=
  (Tr.node (0) (Tr.node (561683006535947712418300655) (Tr.node (425170068027210884353741496)
    (Tr.node (242954324586977648202137998) branch7586 .nil) (Tr.node (0) branch6187 .nil))
    (Tr.node (0) (Tr.node (298685782556750298685782556) branch7181 .nil) .nil)) (Tr.node (0)
    (Tr.node (-466666666666666666666666667) (Tr.node (-197784810126582278481012658) branch7779
    .nil) (Tr.node (0) branch5773 .nil)) (Tr.node (0) (Tr.node (-329815303430079155672823219)
    branch6779 .nil) (Tr.node (0) branch4801 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `119904076738609112709832134`. -/
def branch8342 : Tr ℤ :=
  (Tr.node (119904076738609112709832134) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-765346157295309837682719041`. -/
def branch8343 : Tr ℤ :=
  (Tr.node (-765346157295309837682719041) (Tr.node (598659003831417624521072798) (Tr.node
    (-396825396825396825396825397) (Tr.node (244140625000000000000000000) branch8342 .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) branch7364 .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (0) branch6949 .nil) (Tr.node (0) branch5775 .nil)) (Tr.node (0)
    (Tr.node (0) branch5958 .nil) (Tr.node (0) branch4803 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8344 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-706845238095238095238095239) (Tr.node (434027777777777777777777778)
    (Tr.node (0) branch7335 .nil) (Tr.node (0) branch5375 .nil)) (Tr.node (0) (Tr.node
    (-282167042889390519187358916) branch7184 .nil) (Tr.node (0) branch5195 .nil))) (Tr.node (0)
    (Tr.node (381944444444444444444444446) (Tr.node (-315457413249211356466876971) branch7565
    .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node (248015873015873015873015873) .nil
    .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `92592592592592592592592592`. -/
def branch8345 : Tr ℤ :=
  (Tr.node (92592592592592592592592592) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `800028344671201814058956919`. -/
def branch8346 : Tr ℤ :=
  (Tr.node (800028344671201814058956919) (Tr.node (-492831541218637992831541219) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) branch8345 .nil) (Tr.node (0) branch5130 .nil))
    (Tr.node (0) (Tr.node (310559006211180124223602484) branch6190 .nil) .nil)) (Tr.node (0)
    (Tr.node (368265993265993265993265994) (Tr.node (214776632302405498281786941) branch7768
    .nil) .nil) (Tr.node (0) (Tr.node (-231481481481481481481481482) .nil .nil) (Tr.node (0)
    branch5000 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `116333178222429036761284318`. -/
def branch8347 : Tr ℤ :=
  (Tr.node (116333178222429036761284318) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8348 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) branch8347 .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-274122807017543859649122807)
    branch7367 .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node
    (408496732026143790849673204) (Tr.node (-297441998810232004759071980) branch7785 .nil) .nil)
    (Tr.node (0) (Tr.node (-297619047619047619047619047) branch6784 .nil) (Tr.node (0) branch4806
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8349 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-525210084033613445378151262) (Tr.node (-364128173116937161880982106)
    (Tr.node (264550264550264550264550264) branch8151 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch5436 .nil) (Tr.node (0) branch5003 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-318674314850223072020395156) branch7571 .nil) (Tr.node (0) branch5598 .nil)) (Tr.node (0)
    (Tr.node (-354777672658467360454115421) branch6580 .nil) (Tr.node (0) branch4616 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `103263114415530772408095828`. -/
def branch8350 : Tr ℤ :=
  (Tr.node (103263114415530772408095828) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-994819223985890652557319226`. -/
def branch8351 : Tr ℤ :=
  (Tr.node (-994819223985890652557319226) (Tr.node (-527033730158730158730158731) (Tr.node
    (365497076023391812865497076) (Tr.node (0) branch8350 .nil) (Tr.node (0) branch6075 .nil))
    (Tr.node (0) (Tr.node (-260416666666666666666666666) branch7372 .nil) (Tr.node (0) branch5399
    .nil))) (Tr.node (0) (Tr.node (-413711583924349881796690308) (Tr.node
    (-289184499710815500289184499) branch6563 .nil) (Tr.node (0) branch5990 .nil)) (Tr.node (0)
    (Tr.node (307881773399014778325123152) branch6995 .nil) (Tr.node (0) branch4810 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8352 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-584112149532710280373831779) (Tr.node (0) (Tr.node
    (260416666666666666666666666) branch7925 .nil) (Tr.node (0) branch6194 .nil)) (Tr.node (0)
    (Tr.node (-278810408921933085501858736) branch5760 .nil) (Tr.node (0) branch5202 .nil)))
    (Tr.node (0) (Tr.node (-397169266320046216060080878) (Tr.node (-212585034013605442176870748)
    branch7573 .nil) (Tr.node (0) branch5395 .nil)) (Tr.node (0) (Tr.node
    (300480769230769230769230769) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-125976316452506928697404887`. -/
def branch8353 : Tr ℤ :=
  (Tr.node (-125976316452506928697404887) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-638304417374184816045281165`. -/
def branch8354 : Tr ℤ :=
  (Tr.node (-638304417374184816045281165) (Tr.node (-595238095238095238095238096) (Tr.node
    (381097560975609756097560975) (Tr.node (248015873015873015873015873) branch8353 .nil)
    (Tr.node (0) branch6196 .nil)) (Tr.node (0) (Tr.node (0) branch7375 .nil) (Tr.node (0)
    branch4878 .nil))) (Tr.node (0) (Tr.node (-420026881720430107526881720) (Tr.node
    (-300300300300300300300300300) .nil .nil) (Tr.node (0) branch5297 .nil)) (Tr.node (0)
    (Tr.node (270562770562770562770562770) branch6791 .nil) (Tr.node (0) branch4813 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8355 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2909479167530270667384067334) (Tr.node (-874582028316866904254321026)
    (Tr.node (0) branch7969 branch8341) (Tr.node (0) branch8343 branch8344)) (Tr.node (0)
    (Tr.node (1276582099978481557428925854) branch8346 branch8147) (Tr.node (0) branch8348
    branch8148))) (Tr.node (0) (Tr.node (2207363002566323708023172196) (Tr.node
    (-897324927438872094325159981) branch7973 branch8150) (Tr.node (0) branch7790 branch8349))
    (Tr.node (0) (Tr.node (1444404722604001042031602308) branch8351 branch8352) (Tr.node (0)
    branch8354 branch7977))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4372327529579298343041969464`. -/
def branch8356 : Tr ℤ :=
  (Tr.node (4372327529579298343041969464) (Tr.node (-4374288409341035082272180843) (Tr.node
    (-3521984641281926419236592013) (Tr.node (4398797479279334565297816050) branch8169
    branch8183) (Tr.node (0) branch8197 branch8206)) (Tr.node (0) (Tr.node
    (-2994610083598238614065929134) branch8218 branch8229) (Tr.node (0) branch8239 branch8252)))
    (Tr.node (0) (Tr.node (-3324585642716578039384686795) (Tr.node
    (-2582891474382502385139346685) branch8266 branch8280) (Tr.node (0) branch8293 branch8305))
    (Tr.node (0) (Tr.node (0) branch8314 branch8325) (Tr.node (0) branch8340 branch8355))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-122070312500000000000000000`. -/
def branch8357 : Tr ℤ :=
  (Tr.node (-122070312500000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `794321106821106821106821108`. -/
def branch8358 : Tr ℤ :=
  (Tr.node (794321106821106821106821108) (Tr.node (-461154513888888888888888889) (Tr.node
    (347222222222222222222222222) (Tr.node (0) branch8357 .nil) (Tr.node (0) branch4413 .nil))
    (Tr.node (0) (Tr.node (313283208020050125313283208) branch7379 .nil) (Tr.node (0) branch4474
    .nil))) (Tr.node (0) (Tr.node (405844155844155844155844156) (Tr.node
    (-279017857142857142857142857) branch7795 .nil) (Tr.node (0) branch5784 .nil)) (Tr.node (0)
    (Tr.node (292740046838407494145199063) .nil .nil) (Tr.node (0) branch4817 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8359 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-93005952380952380952380952) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8360 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-354308390022675736961451247) (Tr.node
    (239463601532567049808429118) branch7018 .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0)
    (Tr.node (274926686217008797653958944) branch4878 .nil) .nil)) (Tr.node (0) (Tr.node
    (-421262254901960784313725491) (Tr.node (173611111111111111111111111) branch7385 .nil)
    (Tr.node (0) branch4703 .nil)) (Tr.node (0) (Tr.node (-355113636363636363636363636)
    branch6396 .nil) (Tr.node (0) branch4411 branch8359))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-603505291005291005291005293`. -/
def branch8361 : Tr ℤ :=
  (Tr.node (-603505291005291005291005293) (Tr.node (-462029569892473118279569893) (Tr.node
    (-279017857142857142857142857) (Tr.node (231481481481481481481481481) branch6547 .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) branch6622 .nil) (Tr.node (0) branch5214
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) branch7800 .nil)
    (Tr.node (0) branch5244 .nil)) (Tr.node (0) (Tr.node (0) branch5449 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8362 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-120656370656370656370656370) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8363 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-499295112781954887218045114) (Tr.node (311609686609686609686609687)
    (Tr.node (251509054325955734406438631) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (0) branch7008 .nil) (Tr.node (0) branch5018 .nil))) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0)
    branch5338 .nil)) (Tr.node (0) (Tr.node (-349813432835820895522388060) branch5856 .nil)
    (Tr.node (0) branch4413 branch8362))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8364 : Tr ℤ :=
  (Tr.node (0) (Tr.node (616039426523297491039426524) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6003 .nil)) (Tr.node (0)
    (Tr.node (-275735294117647058823529412) branch5760 .nil) (Tr.node (0) branch5020 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7122 .nil) (Tr.node (0) branch5409 .nil))
    (Tr.node (0) (Tr.node (-339673913043478260869565217) branch6176 .nil) (Tr.node (0) branch4415
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8365 : Tr ℤ :=
  (Tr.node (0) (Tr.node (91174325309992706053975200) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8366 : Tr ℤ :=
  (Tr.node (0) (Tr.node (760400313971742543171114602) (Tr.node (-372023809523809523809523809)
    (Tr.node (-172176308539944903581267217) branch7986 .nil) (Tr.node (0) branch5157 .nil))
    (Tr.node (0) (Tr.node (-289351851851851851851851852) .nil .nil) (Tr.node (0) branch4823
    .nil))) (Tr.node (0) (Tr.node (491352201257861635220125786) (Tr.node
    (308641975308641975308641975) branch6848 .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4417 branch8365))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2035160516686261817353675177`. -/
def branch8367 : Tr ℤ :=
  (Tr.node (-2035160516686261817353675177) (Tr.node (0) (Tr.node (-1026474625795508647800668177)
    (Tr.node (-1305527998236331569664903002) branch8358 branch7579) (Tr.node (0) branch8157
    branch8158)) (Tr.node (0) (Tr.node (-788300849978481557428925854) branch7798 branch7982)
    (Tr.node (0) branch8160 branch8360))) (Tr.node (0) (Tr.node (1749294899845018024717748417)
    (Tr.node (-803720611051438119107292042) branch8361 branch8163) (Tr.node (0) branch8165
    branch8363)) (Tr.node (0) (Tr.node (1244968921321260502547052261) branch8167 branch8364)
    (Tr.node (0) branch8168 branch8366))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8368 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-498670212765957446808510640) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) branch5813 .nil) (Tr.node (0) branch6006 .nil)) (Tr.node (0)
    (Tr.node (0) branch6934 .nil) (Tr.node (0) branch5025 .nil))) (Tr.node (0) (Tr.node
    (493680884676145339652448657) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0)
    branch5275 .nil)) (Tr.node (0) (Tr.node (-327797202797202797202797203) branch5464 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-554820693709582598471487363`. -/
def branch8369 : Tr ℤ :=
  (Tr.node (-554820693709582598471487363) (Tr.node (454695767195767195767195768) (Tr.node
    (332446808510638297872340425) (Tr.node (-187687687687687687687687687) branch5209 .nil)
    (Tr.node (0) branch5869 .nil)) (Tr.node (0) (Tr.node (250501002004008016032064128) branch7204
    .nil) (Tr.node (0) branch4448 .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496)
    (Tr.node (274122807017543859649122807) branch7018 .nil) (Tr.node (0) branch5799 .nil))
    (Tr.node (0) (Tr.node (290247678018575851393188855) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8370 : Tr ℤ :=
  (Tr.node (0) (Tr.node (679347826086956521739130437) (Tr.node (416666666666666666666666667)
    (Tr.node (-173611111111111111111111111) branch7196 .nil) (Tr.node (0) branch6011 .nil))
    (Tr.node (0) (Tr.node (228102189781021897810218978) .nil .nil) (Tr.node (0) branch5029
    .nil))) (Tr.node (0) (Tr.node (441919191919191919191919192) (Tr.node
    (289351851851851851851851851) branch6547 .nil) (Tr.node (0) branch5417 .nil)) (Tr.node (0)
    (Tr.node (0) branch5157 .nil) (Tr.node (0) branch4423 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8371 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-96450617283950617283950617) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8372 : Tr ℤ :=
  (Tr.node (0) (Tr.node (608766233766233766233766236) (Tr.node (-368265993265993265993265994)
    (Tr.node (-275330396475770925110132158) branch5607 .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7014 .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-320512820512820512820512820) branch7395 .nil) (Tr.node (0) branch5420 .nil)) (Tr.node (0)
    (Tr.node (297619047619047619047619047) branch5682 .nil) (Tr.node (0) branch4425
    branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-624315818281335522714833060`. -/
def branch8373 : Tr ℤ :=
  (Tr.node (-624315818281335522714833060) (Tr.node (0) (Tr.node (-375000000000000000000000000)
    (Tr.node (-173611111111111111111111111) branch5120 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch5223
    .nil))) (Tr.node (0) (Tr.node (-392025089605734767025089606) (Tr.node
    (-204248366013071895424836601) branch7811 .nil) (Tr.node (0) branch5801 .nil)) (Tr.node (0)
    (Tr.node (0) branch6810 .nil) (Tr.node (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8374 : Tr ℤ :=
  (Tr.node (0) (Tr.node (683922558922558922558922560) (Tr.node (422297297297297297297297298)
    (Tr.node (-268240343347639484978540772) branch7997 .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) branch7021 .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (454059829059829059829059830) (Tr.node (258799171842650103519668737) branch7595
    .nil) (Tr.node (0) branch5425 .nil)) (Tr.node (0) (Tr.node (298566878980891719745222930)
    branch6407 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8375 : Tr ℤ :=
  (Tr.node (0) (Tr.node (117370892018779342723004694) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8376 : Tr ℤ :=
  (Tr.node (0) (Tr.node (599371693121693121693121696) (Tr.node (-361689814814814814814814815)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5808 .nil)) (Tr.node (0)
    (Tr.node (0) branch6156 .nil) (Tr.node (0) branch4834 .nil))) (Tr.node (0) (Tr.node
    (-440705128205128205128205129) (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4878 .nil))
    (Tr.node (0) (Tr.node (-363372093023255813953488372) branch6410 .nil) (Tr.node (0) branch4429
    branch8375))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8377 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1467274940550924688956425895) (Tr.node (1497369901803513108816214783)
    (Tr.node (-772982804232804232804232807) branch7807 branch8368) (Tr.node (0) branch8172
    branch8173)) (Tr.node (0) (Tr.node (0) branch8369 branch8370) (Tr.node (0) branch7592
    branch8372))) (Tr.node (0) (Tr.node (-1186665048355509238504202200) (Tr.node (0) branch8373
    branch8175) (Tr.node (0) branch8176 branch8177)) (Tr.node (0) (Tr.node
    (1514656123835321830309298983) branch8179 branch8374) (Tr.node (0) branch8181 branch8376))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8378 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-480334538878842676311030743) (Tr.node (376506024096385542168674699)
    (Tr.node (0) branch6660 .nil) .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil
    .nil) (Tr.node (0) branch4705 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-313283208020050125313283208) branch7367 .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) branch6416 .nil) (Tr.node (0) branch4433 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-658369408369408369408369409`. -/
def branch8379 : Tr ℤ :=
  (Tr.node (-658369408369408369408369409) (Tr.node (556865828092243186582809224) (Tr.node (0)
    (Tr.node (0) branch7679 .nil) (Tr.node (0) branch5221 .nil)) (Tr.node (0) (Tr.node
    (-333333333333333333333333333) branch7217 .nil) .nil)) (Tr.node (0) (Tr.node
    (-303819444444444444444444445) (Tr.node (-284738041002277904328018223) branch7821 .nil)
    (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (301204819277108433734939759) branch5449
    .nil) (Tr.node (0) branch4837 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8380 : Tr ℤ :=
  (Tr.node (0) (Tr.node (644841269841269841269841271) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) branch8003 .nil) (Tr.node (0) branch6023 .nil)) (Tr.node (0)
    (Tr.node (252695417789757412398921833) branch6871 .nil) (Tr.node (0) branch5041 .nil)))
    (Tr.node (0) (Tr.node (450102880658436213991769548) (Tr.node (162760416666666666666666666)
    branch7602 .nil) (Tr.node (0) branch5624 .nil)) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8381 : Tr ℤ :=
  (Tr.node (0) (Tr.node (90909090909090909090909090) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8382 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (348883572567783094098883573) (Tr.node
    (205930807248764415156507413) branch7110 .nil) .nil) (Tr.node (0) (Tr.node
    (238549618320610687022900763) branch7026 .nil) (Tr.node (0) branch4840 .nil))) (Tr.node (0)
    (Tr.node (389739229024943310657596373) (Tr.node (308641975308641975308641975) branch5903
    .nil) .nil) (Tr.node (0) (Tr.node (356125356125356125356125356) branch6418 .nil) (Tr.node (0)
    branch4438 branch8381))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `787999799075748442837050434`. -/
def branch8383 : Tr ℤ :=
  (Tr.node (787999799075748442837050434) (Tr.node (-465785907859078590785907860) (Tr.node (0)
    (Tr.node (205254515599343185550082101) branch8267 .nil) (Tr.node (0) branch5157 .nil))
    (Tr.node (0) (Tr.node (288018433179723502304147465) branch7410 .nil) (Tr.node (0) branch5236
    .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) (Tr.node
    (211505922165820642978003384) branch7825 .nil) (Tr.node (0) branch5816 .nil)) (Tr.node (0)
    (Tr.node (271739130434782608695652174) .nil .nil) (Tr.node (0) branch4842 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8384 : Tr ℤ :=
  (Tr.node (0) (Tr.node (113843351548269581056466302) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8385 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-505952380952380952380952383) (Tr.node (384378843788437884378843789)
    (Tr.node (-272331154684095860566448801) .nil .nil) (Tr.node (0) branch6028 .nil)) (Tr.node
    (0) (Tr.node (-283232628398791540785498489) branch7032 .nil) (Tr.node (0) branch4844 .nil)))
    (Tr.node (0) (Tr.node (374455337690631808278867104) (Tr.node (0) branch7412 .nil) (Tr.node
    (0) branch5285 .nil)) (Tr.node (0) (Tr.node (-252016129032258064516129032) branch5839 .nil)
    (Tr.node (0) branch4441 branch8384))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8386 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539684) (Tr.node (387396694214876033057851239)
    (Tr.node (0) branch4764 .nil) (Tr.node (0) branch6031 .nil)) (Tr.node (0) (Tr.node
    (-276548672566371681415929204) branch7034 .nil) (Tr.node (0) branch5045 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (283446712018140589569160997) branch6209 .nil) (Tr.node (0) branch5436
    .nil)) (Tr.node (0) (Tr.node (340599455040871934604904632) branch5880 .nil) (Tr.node (0)
    branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8387 : Tr ℤ :=
  (Tr.node (0) (Tr.node (725676072898295120517342741) (Tr.node (-373931623931623931623931625)
    (Tr.node (-277161862527716186252771618) branch8011 .nil) (Tr.node (0) branch5822 .nil))
    (Tr.node (0) (Tr.node (0) branch6827 .nil) (Tr.node (0) branch4848 .nil))) (Tr.node (0)
    (Tr.node (505952380952380952380952381) (Tr.node (268817204301075268817204301) .nil .nil)
    (Tr.node (0) branch5212 .nil)) (Tr.node (0) (Tr.node (340909090909090909090909091) branch6425
    .nil) (Tr.node (0) branch4445 branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2076818114879828902346127785`. -/
def branch8388 : Tr ℤ :=
  (Tr.node (-2076818114879828902346127785) (Tr.node (2410485579504490401690501196) (Tr.node
    (1678353262145027294777064524) (Tr.node (1096230158730158730158730160) branch7818 branch8185)
    (Tr.node (0) branch7820 branch8378)) (Tr.node (0) (Tr.node (1168333146527119362433454120)
    branch8379 branch8380) (Tr.node (0) branch8187 branch8382))) (Tr.node (0) (Tr.node
    (1966997721714506560872951240) (Tr.node (1076515467962836383889015472) branch8383 branch8190)
    (Tr.node (0) branch8191 branch8385)) (Tr.node (0) (Tr.node (-828228948900694053048623687)
    branch8194 branch8386) (Tr.node (0) branch8196 branch8387))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-122428991185112634671890303`. -/
def branch8389 : Tr ℤ :=
  (Tr.node (-122428991185112634671890303) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-593611761644548529794431435`. -/
def branch8390 : Tr ℤ :=
  (Tr.node (-593611761644548529794431435) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) branch8389 .nil) (Tr.node (0) branch6243 .nil)) (Tr.node (0)
    (Tr.node (299760191846522781774580335) branch7416 .nil) (Tr.node (0) branch5244 .nil)))
    (Tr.node (0) (Tr.node (-385802469135802469135802470) (Tr.node (-280898876404494382022471910)
    branch7061 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6618 .nil) (Tr.node (0) branch4851
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8391 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-504032258064516129032258066) (Tr.node (-390625000000000000000000000)
    (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node
    (0) (Tr.node (-358166189111747851002865329) branch6425 .nil) (Tr.node (0) branch5048 .nil)))
    (Tr.node (0) (Tr.node (496031746031746031746031746) .nil (Tr.node (0) branch5634 .nil))
    (Tr.node (0) (Tr.node (315656565656565656565656565) .nil .nil) (Tr.node (0) branch4657
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-636849647266313932980599650`. -/
def branch8392 : Tr ℤ :=
  (Tr.node (-636849647266313932980599650) (Tr.node (481442577030812324929971990) (Tr.node
    (328947368421052631578947369) (Tr.node (-253549695740365111561866125) branch8198 .nil)
    (Tr.node (0) branch6233 .nil)) (Tr.node (0) (Tr.node (-223214285714285714285714285)
    branch7228 .nil) (Tr.node (0) branch5246 .nil))) (Tr.node (0) (Tr.node
    (450937950937950937950937951) (Tr.node (281531531531531531531531531) branch7830 .nil)
    (Tr.node (0) branch5636 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6831
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8393 : Tr ℤ :=
  (Tr.node (0) (Tr.node (65104166666666666666666666) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8394 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-714521919879062736205593350) (Tr.node (324074074074074074074074075)
    (Tr.node (203252032520325203252032520) branch7578 .nil) (Tr.node (0) branch5020 .nil))
    (Tr.node (0) (Tr.node (-281531531531531531531531532) .nil .nil) (Tr.node (0) branch5050
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7419 .nil) (Tr.node (0) branch5441
    .nil)) (Tr.node (0) (Tr.node (0) branch6430 .nil) (Tr.node (0) branch4448 branch8393))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-88904694167852062588904694`. -/
def branch8395 : Tr ℤ :=
  (Tr.node (-88904694167852062588904694) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8396 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-482253086419753086419753087) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) branch8395 .nil) (Tr.node (0) branch5536 .nil))
    (Tr.node (0) (Tr.node (316455696202531645569620253) branch7230 .nil) .nil)) (Tr.node (0)
    (Tr.node (-402854511970534069981583794) (Tr.node (-178062678062678062678062678) branch7832
    .nil) (Tr.node (0) branch4813 .nil)) (Tr.node (0) (Tr.node (264830508474576271186440678)
    branch6833 .nil) (Tr.node (0) branch4854 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8397 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-121477162293488824101068999) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8398 : Tr ℤ :=
  (Tr.node (0) (Tr.node (575396825396825396825396827) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) branch7581 .nil) (Tr.node (0) branch5037 .nil)) (Tr.node (0)
    (Tr.node (274122807017543859649122807) branch6325 .nil) (Tr.node (0) branch4856 .nil)))
    (Tr.node (0) (Tr.node (-430764411027568922305764411) (Tr.node (-224014336917562724014336917)
    branch7422 .nil) (Tr.node (0) branch4834 .nil)) (Tr.node (0) (Tr.node
    (-359195402298850574712643678) .nil .nil) (Tr.node (0) branch4450 branch8397))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-909391534391534391534391536`. -/
def branch8399 : Tr ℤ :=
  (Tr.node (-909391534391534391534391536) (Tr.node (-473484848484848484848484849) (Tr.node
    (343406593406593406593406593) (Tr.node (216262975778546712802768166) branch7635 .nil)
    (Tr.node (0) branch6240 .nil)) (Tr.node (0) (Tr.node (0) branch7424 .nil) (Tr.node (0)
    branch5066 .nil))) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-283446712018140589569160997) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-299520766773162939297124601) branch6838 .nil) (Tr.node (0) branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8400 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (359195402298850574712643678) (Tr.node
    (-182215743440233236151603498) branch8018 .nil) .nil) (Tr.node (0) (Tr.node
    (260416666666666666666666667) branch7044 .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0)
    (Tr.node (-476579520697167755991285404) (Tr.node (-305623471882640586797066014) branch5880
    .nil) .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch6629 .nil) (Tr.node
    (0) branch4452 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8401 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-121006776379477250726040658) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8402 : Tr ℤ :=
  (Tr.node (0) (Tr.node (597075249853027630805408585) (Tr.node (-362769485903814262023217248)
    (Tr.node (-210437710437710437710437710) branch6383 .nil) (Tr.node (0) branch6040 .nil))
    (Tr.node (0) (Tr.node (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859
    .nil))) (Tr.node (0) (Tr.node (-492680180180180180180180181) (Tr.node
    (277777777777777777777777777) branch7426 .nil) (Tr.node (0) branch5278 .nil)) (Tr.node (0)
    (Tr.node (326655052264808362369337979) branch6046 .nil) (Tr.node (0) .nil branch8401))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `755759479717813051146384481`. -/
def branch8403 : Tr ℤ :=
  (Tr.node (755759479717813051146384481) (Tr.node (-591856060606060606060606060) (Tr.node
    (372023809523809523809523810) (Tr.node (0) branch8204 .nil) (Tr.node (0) branch6243 .nil))
    (Tr.node (0) (Tr.node (313283208020050125313283208) .nil .nil) (Tr.node (0) branch5254
    .nil))) (Tr.node (0) (Tr.node (440140845070422535211267606) (Tr.node
    (-288683602771362586605080831) branch6159 .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4666 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8404 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-578703703703703703703703705) (Tr.node (448028673835125448028673835)
    (Tr.node (-268817204301075268817204301) branch8021 .nil) (Tr.node (0) branch5532 .nil))
    (Tr.node (0) (Tr.node (0) branch7047 .nil) .nil)) (Tr.node (0) (Tr.node
    (369623655913978494623655916) (Tr.node (233644859813084112149532710) branch7204 .nil)
    (Tr.node (0) branch5447 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947369) branch6300
    .nil) (Tr.node (0) branch4456 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-623797498797498797498797502`. -/
def branch8405 : Tr ℤ :=
  (Tr.node (-623797498797498797498797502) (Tr.node (0) (Tr.node (363372093023255813953488372)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) branch6046 .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7622 .nil) (Tr.node (0) branch5642
    .nil)) (Tr.node (0) (Tr.node (-324394463667820069204152249) branch6597 .nil) (Tr.node (0)
    branch4668 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8406 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2690261263134056840574855412) (Tr.node (-938594237305912128642579062)
    (Tr.node (-1432550016534391534391534395) branch8390 branch8391) (Tr.node (0) branch8392
    branch8394)) (Tr.node (0) (Tr.node (-776907320610328129125121609) branch8396 branch8015)
    (Tr.node (0) branch7614 branch8398))) (Tr.node (0) (Tr.node (-1148935922159241269001754978)
    (Tr.node (-870405179615705931495405181) branch8399 branch8400) (Tr.node (0) branch8202
    branch8402)) (Tr.node (0) (Tr.node (0) branch8403 branch8404) (Tr.node (0) branch8405
    branch8023))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `91575091575091575091575091`. -/
def branch8407 : Tr ℤ :=
  (Tr.node (91575091575091575091575091) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8408 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-449346405228758169934640524) (Tr.node (0) (Tr.node
    (-244379276637341153470185728) branch8407 .nil) (Tr.node (0) branch6441 .nil)) (Tr.node (0)
    (Tr.node (-325945241199478487614080834) branch5477 .nil) (Tr.node (0) branch5252 .nil)))
    (Tr.node (0) (Tr.node (-380765883376849434290687555) (Tr.node (209380234505862646566164154)
    .nil .nil) (Tr.node (0) branch4623 .nil)) (Tr.node (0) (Tr.node
    (-211148648648648648648648649) .nil .nil) (Tr.node (0) branch4865 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8409 : Tr ℤ :=
  (Tr.node (0) (Tr.node (612289186507936507936507938) (Tr.node (-325520833333333333333333334)
    (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch6049 .nil)) (Tr.node (0)
    (Tr.node (-279433681073025335320417287) branch7051 .nil) (Tr.node (0) branch4878 .nil)))
    (Tr.node (0) (Tr.node (376918859649122807017543861) (Tr.node (0) branch6156 .nil) .nil)
    (Tr.node (0) (Tr.node (318877551020408163265306122) branch6443 .nil) (Tr.node (0) branch4462
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-123092072870507139340226489`. -/
def branch8410 : Tr ℤ :=
  (Tr.node (-123092072870507139340226489) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-652438152438152438152438154`. -/
def branch8411 : Tr ℤ :=
  (Tr.node (-652438152438152438152438154) (Tr.node (542534722222222222222222223) (Tr.node
    (-378787878787878787878787879) (Tr.node (-248262164846077457795431976) branch8410 .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) branch6784 .nil) (Tr.node (0) branch5261
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) branch6949 .nil)
    (Tr.node (0) branch5837 .nil)) (Tr.node (0) (Tr.node (289351851851851851851851852) branch6848
    .nil) (Tr.node (0) branch4867 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8412 : Tr ℤ :=
  (Tr.node (0) (Tr.node (667735042735042735042735043) (Tr.node (-435034802784222737819025522)
    (Tr.node (0) branch8025 .nil) .nil) (Tr.node (0) (Tr.node (262605042016806722689075630)
    branch7053 .nil) (Tr.node (0) branch4977 .nil))) (Tr.node (0) (Tr.node
    (419061302681992337164750958) (Tr.node (-306748466257668711656441717) branch6900 .nil)
    (Tr.node (0) branch5646 .nil)) (Tr.node (0) (Tr.node (-277777777777777777777777777)
    branch6273 .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8413 : Tr ℤ :=
  (Tr.node (0) (Tr.node (117481203007518796992481203) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8414 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-530719280719280719280719283) (Tr.node (-347222222222222222222222222)
    (Tr.node (-274423710208562019758507135) branch6367 .nil) (Tr.node (0) branch5839 .nil))
    (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (306372549019607843137254901) .nil .nil) (Tr.node (0) branch5454 .nil))
    (Tr.node (0) (Tr.node (0) branch6445 .nil) (Tr.node (0) branch4467 branch8413))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8415 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-542534722222222222222222222) (Tr.node (-372763419483101391650099403)
    (Tr.node (0) branch7283 .nil) (Tr.node (0) branch5130 .nil)) (Tr.node (0) (Tr.node
    (274122807017543859649122807) branch7434 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-388888888888888888888888889) (Tr.node (-281848928974069898534385569) branch7847
    .nil) (Tr.node (0) branch5841 .nil)) (Tr.node (0) (Tr.node (0) branch6851 .nil) (Tr.node (0)
    branch4870 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8416 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-82671957671957671957671957) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8417 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-358312858312858312858312859) (Tr.node (0) branch8030 .nil)
    (Tr.node (0) branch5640 .nil)) (Tr.node (0) (Tr.node (258264462809917355371900827) branch7058
    .nil) (Tr.node (0) branch4573 .nil))) (Tr.node (0) (Tr.node (465029761904761904761904763)
    (Tr.node (-316055625790139064475347661) branch7228 .nil) .nil) (Tr.node (0) (Tr.node
    (-325520833333333333333333333) branch5813 .nil) (Tr.node (0) branch4441 branch8416))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-689903308741336910350994861`. -/
def branch8418 : Tr ℤ :=
  (Tr.node (-689903308741336910350994861) (Tr.node (-675154320987654320987654321) (Tr.node
    (385802469135802469135802469) (Tr.node (193798449612403100775193798) branch8216 .nil) .nil)
    (Tr.node (0) (Tr.node (-351617440225035161744022503) .nil .nil) (Tr.node (0) branch5068
    .nil))) (Tr.node (0) (Tr.node (-445973496432212028542303772) (Tr.node
    (-224014336917562724014336917) branch7637 .nil) (Tr.node (0) branch5653 .nil)) (Tr.node (0)
    (Tr.node (0) branch6642 .nil) (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8419 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-121654501216545012165450121) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8420 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (399106002554278416347381865) (Tr.node
    (263713080168776371308016877) branch8034 .nil) (Tr.node (0) branch5847 .nil)) (Tr.node (0)
    (Tr.node (267857142857142857142857143) branch5464 .nil) .nil)) (Tr.node (0) (Tr.node
    (-435678073510773130544993663) (Tr.node (241779497098646034816247582) branch5120 .nil)
    (Tr.node (0) branch5458 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4474 branch8419))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8421 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1342538603694630104603557337) (Tr.node (1502954534597476154404528475)
    (Tr.node (-736174099269337364575459816) branch8408 branch8207) (Tr.node (0) branch8209
    branch8409)) (Tr.node (0) (Tr.node (1247265364589925993434765368) branch8411 branch8412)
    (Tr.node (0) branch8212 branch8414))) (Tr.node (0) (Tr.node (1753189168957152721116710790)
    (Tr.node (1136092624579466684729842628) branch8415 branch8213) (Tr.node (0) branch8214
    branch8417)) (Tr.node (0) (Tr.node (1360976390101938347552382644) branch8032 branch8033)
    (Tr.node (0) branch8418 branch8420))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-122369065100342633382280959`. -/
def branch8422 : Tr ℤ :=
  (Tr.node (-122369065100342633382280959) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-701703445605884630274874180`. -/
def branch8423 : Tr ℤ :=
  (Tr.node (-701703445605884630274874180) (Tr.node (424382716049382716049382717) (Tr.node
    (-369822485207100591715976331) (Tr.node (0) branch8422 .nil) (Tr.node (0) branch6453 .nil))
    (Tr.node (0) (Tr.node (0) branch7440 .nil) (Tr.node (0) branch5269 .nil))) (Tr.node (0)
    (Tr.node (-408496732026143790849673202) (Tr.node (245098039215686274509803921) .nil .nil)
    (Tr.node (0) branch5392 .nil)) (Tr.node (0) (Tr.node (-295275590551181102362204725)
    branch6859 .nil) (Tr.node (0) branch4878 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8424 : Tr ℤ :=
  (Tr.node (0) (Tr.node (117150890346766635426429240) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8425 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-489631336405529953917050693) (Tr.node (337577160493827160493827161)
    (Tr.node (-270855904658721560130010834) branch6547 .nil) (Tr.node (0) branch6060 .nil))
    (Tr.node (0) (Tr.node (-244140625000000000000000000) branch7063 .nil) (Tr.node (0) branch4528
    .nil))) (Tr.node (0) (Tr.node (-421626984126984126984126985) .nil (Tr.node (0) branch5461
    .nil)) (Tr.node (0) (Tr.node (289351851851851851851851852) branch5265 .nil) (Tr.node (0) .nil
    branch8424))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `735247055811571940604198672`. -/
def branch8426 : Tr ℤ :=
  (Tr.node (735247055811571940604198672) (Tr.node (563959660297239915074309979) (Tr.node
    (352443609022556390977443609) (Tr.node (-162760416666666666666666666) .nil .nil) (Tr.node (0)
    branch4895 .nil)) (Tr.node (0) (Tr.node (320512820512820512820512820) .nil .nil) (Tr.node (0)
    branch4867 .nil))) (Tr.node (0) (Tr.node (-401744719926538108356290175) (Tr.node
    (-285714285714285714285714285) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch6861 .nil)
    (Tr.node (0) branch4880 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8427 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-548245614035087719298245615) (Tr.node (438596491228070175438596491)
    (Tr.node (221631205673758865248226950) branch8038 .nil) (Tr.node (0) branch6063 .nil))
    (Tr.node (0) (Tr.node (-274524158125915080527086383) branch7065 .nil) .nil)) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (-217013888888888888888888888) branch5880
    .nil) (Tr.node (0) branch4651 .nil)) (Tr.node (0) (Tr.node (294811320754716981132075471)
    branch6650 .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `92114959469417833456153279`. -/
def branch8428 : Tr ℤ :=
  (Tr.node (92114959469417833456153279) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8429 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-471536351165980795610425242) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) branch8428 .nil) (Tr.node (0) branch6263 .nil))
    (Tr.node (0) (Tr.node (-331125827814569536423841059) branch7446 .nil) .nil)) (Tr.node (0)
    (Tr.node (-393081761006289308176100630) (Tr.node (-192901234567901234567901234) branch6367
    .nil) (Tr.node (0) branch5682 .nil)) (Tr.node (0) (Tr.node (284090909090909090909090909)
    branch6176 .nil) (Tr.node (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8430 : Tr ℤ :=
  (Tr.node (0) (Tr.node (105752961082910321489001692) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8431 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-516277939747327502429543248) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) branch7586 .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (-217013888888888888888888889) branch6049 .nil) (Tr.node (0) branch4885 .nil)))
    (Tr.node (0) (Tr.node (461497890295358649789029536) (Tr.node (238095238095238095238095238)
    branch7448 .nil) (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node
    (322164948453608247422680413) .nil .nil) (Tr.node (0) branch4485 branch8430))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `824859457671957671957671960`. -/
def branch8432 : Tr ℤ :=
  (Tr.node (824859457671957671957671960) (Tr.node (-504772393538913362701908958) (Tr.node
    (-388198757763975155279503106) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) branch6610 .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-394570707070707070707070707) (Tr.node
    (-288350634371395617070357554) branch7857 .nil) (Tr.node (0) branch5856 .nil)) (Tr.node (0)
    (Tr.node (267857142857142857142857143) branch6425 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8433 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-732421875000000000000000001) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) branch8045 .nil) (Tr.node (0) branch4796 .nil)) (Tr.node (0)
    (Tr.node (-277777777777777777777777778) .nil .nil) (Tr.node (0) branch4817 .nil))) (Tr.node
    (0) (Tr.node (-393757159221076746849942728) (Tr.node (0) branch7651 .nil) (Tr.node (0)
    branch5469 .nil)) (Tr.node (0) (Tr.node (0) branch6461 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `949349647266313932980599652`. -/
def branch8434 : Tr ℤ :=
  (Tr.node (949349647266313932980599652) (Tr.node (545634920634920634920634922) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch6070 .nil)) (Tr.node (0) (Tr.node (322997416020671834625322997) branch5869 .nil) .nil))
    (Tr.node (0) (Tr.node (-451496388028895768833849330) (Tr.node (0) branch7653 .nil) (Tr.node
    (0) branch5667 .nil)) (Tr.node (0) (Tr.node (269396551724137931034482759) branch6656 .nil)
    (Tr.node (0) branch4691 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8435 : Tr ℤ :=
  (Tr.node (0) (Tr.node (113019891500904159132007233) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8436 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-658851326790258087968011633) (Tr.node (-289351851851851851851851853)
    (Tr.node (231481481481481481481481481) branch7859 .nil) .nil) (Tr.node (0) (Tr.node
    (291375291375291375291375291) branch5449 .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-324254215304798962386511024) branch7451 .nil) (Tr.node (0) branch5471
    .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch5930 .nil) (Tr.node (0) .nil
    branch8435))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8437 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1537525850144089596687453236) (Tr.node (-1019572228516804272026187245)
    (Tr.node (1078180114638447971781305118) branch8423 branch8220) (Tr.node (0) branch8222
    branch8425)) (Tr.node (0) (Tr.node (0) branch8426 branch8427) (Tr.node (0) branch8224
    branch8041))) (Tr.node (0) (Tr.node (0) (Tr.node (1267252332219437482595377334) branch8429
    branch8043) (Tr.node (0) branch8226 branch8431)) (Tr.node (0) (Tr.node
    (-968664446108055130611521592) branch8432 branch8433) (Tr.node (0) branch8434 branch8436))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-122249388753056234718826405`. -/
def branch8438 : Tr ℤ :=
  (Tr.node (-122249388753056234718826405) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-690476190476190476190476192`. -/
def branch8439 : Tr ℤ :=
  (Tr.node (-690476190476190476190476192) (Tr.node (523915187376725838264299803) (Tr.node
    (-274122807017543859649122807) (Tr.node (183553597650513950073421439) branch8438 .nil)
    (Tr.node (0) branch6466 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil
    .nil) (Tr.node (0) branch5474 .nil))) (Tr.node (0) (Tr.node (-382764654418197725284339458)
    (Tr.node (-279955207166853303471444568) branch6817 .nil) (Tr.node (0) branch5859 .nil))
    (Tr.node (0) (Tr.node (0) branch6869 .nil) (Tr.node (0) branch4891 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8440 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-663442460317460317460317461) (Tr.node (325520833333333333333333334)
    (Tr.node (0) branch7345 .nil) (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node (0)
    branch7075 .nil) (Tr.node (0) branch5081 .nil))) (Tr.node (0) (Tr.node
    (374455337690631808278867104) (Tr.node (-313676286072772898368883312) branch7455 .nil)
    (Tr.node (0) branch5477 .nil)) (Tr.node (0) (Tr.node (-300480769230769230769230769)
    branch5449 .nil) (Tr.node (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76875768757687576875768757`. -/
def branch8441 : Tr ℤ :=
  (Tr.node (-76875768757687576875768757) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-853725749559082892416225751`. -/
def branch8442 : Tr ℤ :=
  (Tr.node (-853725749559082892416225751) (Tr.node (-483473980309423347398030944) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) branch8441 .nil) (Tr.node (0) branch6267 .nil))
    (Tr.node (0) (Tr.node (277777777777777777777777777) branch6383 .nil) .nil)) (Tr.node (0)
    (Tr.node (-399543378995433789954337899) (Tr.node (-186011904761904761904761904) branch7864
    .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) (Tr.node (279017857142857142857142857) .nil
    .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8443 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-121300339640950994662785055) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8444 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-538247213779128672745694025) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5865 .nil)) (Tr.node (0) (Tr.node
    (250668449197860962566844920) branch7079 .nil) (Tr.node (0) branch4895 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (0) branch7458 .nil) (Tr.node (0) branch5482 .nil)) (Tr.node (0)
    (Tr.node (-357142857142857142857142857) branch6470 .nil) (Tr.node (0) branch4448
    branch8443))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-122729504172803141875306823`. -/
def branch8445 : Tr ℤ :=
  (Tr.node (-122729504172803141875306823) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-618979785646452313118979786`. -/
def branch8446 : Tr ℤ :=
  (Tr.node (-618979785646452313118979786) (Tr.node (424382716049382716049382717) (Tr.node
    (-374251497005988023952095808) (Tr.node (-246791707798617966436327739) branch8445 .nil)
    (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (247524752475247524752475247) branch5880
    .nil) .nil)) (Tr.node (0) (Tr.node (-361689814814814814814814815) (Tr.node
    (-282485875706214689265536723) branch7867 .nil) (Tr.node (0) branch5867 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch6875 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8447 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-568181818181818181818181820) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) branch8057 .nil) (Tr.node (0) branch6083 .nil)) (Tr.node (0)
    (Tr.node (-276957163958641063515509601) branch7085 .nil) (Tr.node (0) branch5089 .nil)))
    (Tr.node (0) (Tr.node (-391069397042093287827076224) (Tr.node (-219298245614035087719298245)
    branch6470 .nil) (Tr.node (0) branch4891 .nil)) (Tr.node (0) (Tr.node
    (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4495 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8448 : Tr ℤ :=
  (Tr.node (0) (Tr.node (72337962962962962962962962) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8449 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (400641025641025641025641026) (Tr.node
    (207986688851913477537437603) branch7872 .nil) (Tr.node (0) branch5872 .nil)) (Tr.node (0)
    (Tr.node (-290697674418604651162790697) .nil .nil) (Tr.node (0) branch4900 .nil))) (Tr.node
    (0) (Tr.node (486111111111111111111111112) (Tr.node (295508274231678486997635933) branch7466
    .nil) .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) branch6473 .nil) (Tr.node
    (0) branch4497 branch8448))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2231461621749981557584574224`. -/
def branch8450 : Tr ℤ :=
  (Tr.node (-2231461621749981557584574224) (Tr.node (2472555995930683532302907847) (Tr.node
    (1547455995831094314177417259) (Tr.node (0) branch8439 branch8230) (Tr.node (0) branch8231
    branch8440)) (Tr.node (0) (Tr.node (-840854239977046994590854244) branch8442 branch8051)
    (Tr.node (0) branch7262 branch8444))) (Tr.node (0) (Tr.node (-1416257205839857661197402529)
    (Tr.node (-933446036474834885957030946) branch8446 branch8234) (Tr.node (0) branch8054
    branch8235)) (Tr.node (0) (Tr.node (0) branch8236 branch8447) (Tr.node (0) branch8238
    branch8449))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-811218584656084656084656087`. -/
def branch8451 : Tr ℤ :=
  (Tr.node (-811218584656084656084656087) (Tr.node (520833333333333333333333334) (Tr.node
    (370919881305637982195845697) .nil (Tr.node (0) branch6476 .nil)) (Tr.node (0) (Tr.node
    (308641975308641975308641975) .nil .nil) (Tr.node (0) branch5295 .nil))) (Tr.node (0)
    (Tr.node (352254428341384863123993559) (Tr.node (0) branch7875 .nil) (Tr.node (0) branch4938
    .nil)) (Tr.node (0) (Tr.node (-296208530805687203791469194) .nil .nil) (Tr.node (0)
    branch4829 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8452 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-506756756756756756756756759) (Tr.node (405844155844155844155844156)
    (Tr.node (253036437246963562753036437) branch8240 .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) branch7088 .nil) (Tr.node (0) branch4813 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-303030303030303030303030303) branch7666 .nil) (Tr.node (0) branch5678
    .nil)) (Tr.node (0) (Tr.node (0) branch5380 .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `820059891240446796002351560`. -/
def branch8453 : Tr ℤ :=
  (Tr.node (820059891240446796002351560) (Tr.node (0) (Tr.node (378024193548387096774193548)
    (Tr.node (-175070028011204481792717086) branch7571 .nil) (Tr.node (0) branch6278 .nil))
    (Tr.node (0) (Tr.node (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5297
    .nil))) (Tr.node (0) (Tr.node (368265993265993265993265994) (Tr.node
    (277777777777777777777777777) branch7877 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6675
    .nil) (Tr.node (0) branch4710 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8454 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-120598166907863000482392667) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8455 : Tr ℤ :=
  (Tr.node (0) (Tr.node (558035714285714285714285716) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) branch8061 .nil) (Tr.node (0) branch6070 .nil))
    (Tr.node (0) (Tr.node (-281954887218045112781954887) branch6779 .nil) .nil)) (Tr.node (0)
    (Tr.node (-407769869513641755634638199) (Tr.node (-205592105263157894736842105) .nil .nil)
    (Tr.node (0) branch5223 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947369) branch6478
    .nil) (Tr.node (0) branch4501 branch8454))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8456 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-441176470588235294117647059) (Tr.node
    (200000000000000000000000000) branch6176 .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0)
    (Tr.node (240384615384615384615384615) branch7092 .nil) (Tr.node (0) branch4942 .nil)))
    (Tr.node (0) (Tr.node (-491021324354657687991021325) (Tr.node (257201646090534979423868312)
    branch7670 .nil) .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch5768 .nil)
    (Tr.node (0) branch4503 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8457 : Tr ℤ :=
  (Tr.node (0) (Tr.node (115207373271889400921658986) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8458 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-629996524157108098713938130) (Tr.node (-371077184054283290924512298)
    (Tr.node (-217013888888888888888888888) branch8064 .nil) (Tr.node (0) branch5880 .nil))
    (Tr.node (0) (Tr.node (-239463601532567049808429118) branch6885 .nil) (Tr.node (0) branch4907
    .nil))) (Tr.node (0) (Tr.node (500235404896421845574387948) (Tr.node
    (297619047619047619047619047) .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-359884836852207293666026872) branch5682 .nil) (Tr.node (0) .nil branch8457))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `740110859158478206097253718`. -/
def branch8459 : Tr ℤ :=
  (Tr.node (740110859158478206097253718) (Tr.node (0) (Tr.node (-377263581488933601609657948)
    (Tr.node (-154320987654320987654320987) branch6512 .nil) (Tr.node (0) branch5265 .nil))
    (Tr.node (0) (Tr.node (-332005312084993359893758300) branch6888 .nil) (Tr.node (0) branch5302
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (262605042016806722689075630) branch7879 .nil)
    .nil) (Tr.node (0) (Tr.node (0) branch6367 .nil) (Tr.node (0) branch4909 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8460 : Tr ℤ :=
  (Tr.node (0) (Tr.node (612745098039215686274509805) (Tr.node (432525951557093425605536332)
    (Tr.node (-264550264550264550264550264) .nil .nil) (Tr.node (0) branch6090 .nil)) (Tr.node
    (0) (Tr.node (-208333333333333333333333333) branch5436 .nil) (Tr.node (0) branch5098 .nil)))
    (Tr.node (0) (Tr.node (450102880658436213991769548) (Tr.node (0) branch7568 .nil) (Tr.node
    (0) branch5682 .nil)) (Tr.node (0) (Tr.node (-334224598930481283422459893) branch6679 .nil)
    (Tr.node (0) branch4505 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8461 : Tr ℤ :=
  (Tr.node (0) (Tr.node (90777051561365286855482933) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8462 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713365243004418262150220915) (Tr.node (317028985507246376811594204)
    (Tr.node (205254515599343185550082101) branch7341 .nil) (Tr.node (0) branch5640 .nil))
    (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-419719169719169719169719171) (Tr.node (307125307125307125307125307) branch7473 .nil)
    (Tr.node (0) branch5493 .nil)) (Tr.node (0) (Tr.node (0) branch6482 .nil) (Tr.node (0)
    branch4406 branch8461))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8463 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-92592592592592592592592592) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8464 : Tr ℤ :=
  (Tr.node (0) (Tr.node (753586691086691086691086693) (Tr.node (0) (Tr.node
    (262054507337526205450733752) branch7277 .nil) .nil) (Tr.node (0) (Tr.node
    (267094017094017094017094017) branch6891 .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (409226190476190476190476192) (Tr.node (0) branch6476 .nil) (Tr.node (0) branch4959
    .nil)) (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4335
    branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8465 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2990047338174648350565850636) (Tr.node (0) (Tr.node
    (-905040378724589250905040380) branch8451 branch8452) (Tr.node (0) branch8453 branch8455))
    (Tr.node (0) (Tr.node (-795856279649604424957441650) branch8244 branch8456) (Tr.node (0)
    branch8246 branch8458))) (Tr.node (0) (Tr.node (-1418194194946221408459154853) (Tr.node
    (-1576594636392568723395791068) branch8459 branch8460) (Tr.node (0) branch8247 branch8462))
    (Tr.node (0) (Tr.node (-905181743917145470883187614) branch8250 branch8068) (Tr.node (0)
    branch8251 branch8464))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-676937441643323996265172736`. -/
def branch8466 : Tr ℤ :=
  (Tr.node (-676937441643323996265172736) (Tr.node (-448467058056099151989562949) (Tr.node
    (304878048780487804878048780) (Tr.node (-244259892525647288715192965) branch5120 .nil)
    (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch7477 .nil) (Tr.node (0)
    branch4584 .nil))) (Tr.node (0) (Tr.node (-351914414414414414414414415) (Tr.node
    (-279173646007816862088218872) .nil .nil) (Tr.node (0) branch5887 .nil)) (Tr.node (0)
    (Tr.node (-293197810789679437060203284) branch6894 .nil) (Tr.node (0) branch4914 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8467 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-534188034188034188034188034) (Tr.node (0) (Tr.node (0) branch8071 .nil)
    (Tr.node (0) branch6101 .nil)) (Tr.node (0) (Tr.node (-272727272727272727272727273) .nil
    .nil) .nil)) (Tr.node (0) (Tr.node (-480505216913783635365183966) (Tr.node
    (229779411764705882352941176) branch7685 .nil) (Tr.node (0) branch5691 .nil)) (Tr.node (0)
    (Tr.node (-335120643431635388739946380) branch4905 .nil) (Tr.node (0) branch4514 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `91911764705882352941176470`. -/
def branch8468 : Tr ℤ :=
  (Tr.node (91911764705882352941176470) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8469 : Tr ℤ :=
  (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node (-336021505376344086021505376)
    (Tr.node (236742424242424242424242424) branch8468 .nil) (Tr.node (0) branch5499 .nil))
    (Tr.node (0) (Tr.node (-329163923633969716919025674) branch6524 .nil) .nil)) (Tr.node (0)
    (Tr.node (364583333333333333333333334) (Tr.node (0) branch6504 .nil) (Tr.node (0) branch5896
    .nil)) (Tr.node (0) (Tr.node (0) branch6900 .nil) (Tr.node (0) branch4918 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8470 : Tr ℤ :=
  (Tr.node (0) (Tr.node (100522718134298351427422597) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8471 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) branch5891 .nil)
    .nil) (Tr.node (0) (Tr.node (246710526315789473684210526) branch6312 .nil) (Tr.node (0)
    branch5114 .nil))) (Tr.node (0) (Tr.node (-409958258795468097793679190) (Tr.node
    (-196540880503144654088050314) branch7485 .nil) (Tr.node (0) branch4929 .nil)) (Tr.node (0)
    (Tr.node (-350140056022408963585434174) .nil .nil) (Tr.node (0) branch4441 branch8470))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8472 : Tr ℤ :=
  (Tr.node (0) (Tr.node (697544642857142857142857144) (Tr.node (-442739079102715466351829988)
    (Tr.node (-189393939393939393939393939) branch8077 .nil) (Tr.node (0) branch5856 .nil))
    (Tr.node (0) (Tr.node (-223214285714285714285714286) .nil .nil) (Tr.node (0) branch5116
    .nil))) (Tr.node (0) (Tr.node (-387760857304004512126339538) (Tr.node
    (-309597523219814241486068111) .nil .nil) (Tr.node (0) branch5506 .nil)) (Tr.node (0)
    (Tr.node (0) branch6696 .nil) (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1228505291005291005291005294`. -/
def branch8473 : Tr ℤ :=
  (Tr.node (-1228505291005291005291005294) (Tr.node (-574352548036758563074352548) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) (Tr.node (0)
    branch5887 .nil)) (Tr.node (0) (Tr.node (292397660818713450292397660) branch6932 .nil)
    (Tr.node (0) branch4966 .nil))) (Tr.node (0) (Tr.node (-337577160493827160493827161) (Tr.node
    (0) branch6705 .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node
    (-321336760925449871465295630) branch6698 .nil) (Tr.node (0) branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8474 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-121624908781318414011189491) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8475 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-636970655420839922684941136) (Tr.node (398089171974522292993630573)
    (Tr.node (-276701715550636413945766463) branch8077 .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) branch6176 .nil) (Tr.node (0) branch4923 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (281531531531531531531531531) branch7488 .nil) (Tr.node (0) branch5508
    .nil)) (Tr.node (0) (Tr.node (344669117647058823529411764) branch6495 .nil) (Tr.node (0) .nil
    branch8474))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1457333293638483515397691404`. -/
def branch8476 : Tr ℤ :=
  (Tr.node (-1457333293638483515397691404) (Tr.node (-1522643802702048411197945374) (Tr.node (0)
    (Tr.node (1005842151675485008818342154) branch8466 branch8254) (Tr.node (0) branch8255
    branch8256)) (Tr.node (0) (Tr.node (0) branch7889 branch8467) (Tr.node (0) branch8257
    branch8258))) (Tr.node (0) (Tr.node (1692925691488302281770772738) (Tr.node
    (1218323586744639376218323587) branch8469 branch8260) (Tr.node (0) branch8262 branch8471))
    (Tr.node (0) (Tr.node (-913983030072303889758919741) branch8265 branch8472) (Tr.node (0)
    branch8473 branch8475))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `639329805996472663139329807`. -/
def branch8477 : Tr ℤ :=
  (Tr.node (639329805996472663139329807) (Tr.node (-536151960784313725490196078) (Tr.node
    (-369458128078817733990147783) (Tr.node (0) branch7653 .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) branch7491 .nil) (Tr.node (0) branch5511 .nil))) (Tr.node (0)
    (Tr.node (365497076023391812865497076) (Tr.node (-217013888888888888888888888) branch7181
    .nil) (Tr.node (0) branch5903 .nil)) (Tr.node (0) (Tr.node (0) branch6907 .nil) (Tr.node (0)
    branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8478 : Tr ℤ :=
  (Tr.node (0) (Tr.node (578703703703703703703703705) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) branch8267 .nil) (Tr.node (0) branch6109 .nil)) (Tr.node (0)
    (Tr.node (-357398141529664045746962115) branch7108 .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node (226449275362318840579710144)
    branch7696 .nil) (Tr.node (0) branch5701 .nil)) (Tr.node (0) (Tr.node
    (272925764192139737991266376) .nil .nil) (Tr.node (0) branch4730 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-896990740740740740740740743`. -/
def branch8479 : Tr ℤ :=
  (Tr.node (-896990740740740740740740743) (Tr.node (-486553432413305024769992924) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) (Tr.node
    (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch7292 .nil) (Tr.node (0) branch5325
    .nil))) (Tr.node (0) (Tr.node (-401192113709307657038055938) (Tr.node (0) branch7122 .nil)
    (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (-302663438256658595641646489)
    branch6911 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8480 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-121388686574411264870114105) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8481 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-544034818228366615463389659) (Tr.node (-361689814814814814814814815)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0)
    (Tr.node (239463601532567049808429119) branch7114 .nil) .nil)) (Tr.node (0) (Tr.node
    (-428348909657320872274143303) (Tr.node (240384615384615384615384615) branch7496 .nil)
    (Tr.node (0) branch5515 .nil)) (Tr.node (0) (Tr.node (-279017857142857142857142857)
    branch6499 .nil) (Tr.node (0) branch4526 branch8480))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `107388316151202749140893470`. -/
def branch8482 : Tr ℤ :=
  (Tr.node (107388316151202749140893470) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-627018484161341304198447057`. -/
def branch8483 : Tr ℤ :=
  (Tr.node (-627018484161341304198447057) (Tr.node (520833333333333333333333334) (Tr.node
    (-375375375375375375375375375) (Tr.node (205761316872427983539094650) branch8482 .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7122 .nil) (Tr.node (0) branch5329
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) branch7898 .nil)
    (Tr.node (0) branch5910 .nil)) (Tr.node (0) (Tr.node (276141384388807069219440354) branch6914
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8484 : Tr ℤ :=
  (Tr.node (0) (Tr.node (651041666666666666666666667) (Tr.node (-430539609644087256027554535)
    (Tr.node (0) branch6504 .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node
    (-195312500000000000000000000) branch7116 .nil) (Tr.node (0) branch5127 .nil))) (Tr.node (0)
    (Tr.node (-474254742547425474254742548) (Tr.node (292397660818713450292397660) branch7703
    .nil) .nil) (Tr.node (0) (Tr.node (332446808510638297872340425) branch6707 .nil) (Tr.node (0)
    branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8485 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-120918984280532043530834340) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8486 : Tr ℤ :=
  (Tr.node (0) (Tr.node (474330357142857142857142859) (Tr.node (-361420900454357703428335399)
    (Tr.node (238549618320610687022900763) branch8088 .nil) (Tr.node (0) branch5536 .nil))
    (Tr.node (0) (Tr.node (0) branch7119 .nil) (Tr.node (0) branch4929 .nil))) (Tr.node (0)
    (Tr.node (481204710144927536231884058) (Tr.node (306372549019607843137254901) .nil .nil)
    (Tr.node (0) branch5518 .nil)) (Tr.node (0) (Tr.node (0) branch6502 .nil) (Tr.node (0)
    branch4528 branch8485))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8487 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-573394495412844036697247708) (Tr.node (-405844155844155844155844155)
    .nil (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (266714082503556187766714082)
    branch7122 .nil) (Tr.node (0) branch5130 .nil))) (Tr.node (0) (Tr.node
    (445156695156695156695156695) (Tr.node (0) branch7705 .nil) (Tr.node (0) branch5521 .nil))
    (Tr.node (0) (Tr.node (312500000000000000000000000) branch6504 .nil) (Tr.node (0) branch4530
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8488 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-76034063260340632603406326) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8489 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-376344086021505376344086022) (Tr.node
    (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch5914 .nil)) (Tr.node (0)
    (Tr.node (279017857142857142857142857) .nil .nil) (Tr.node (0) branch4933 .nil))) (Tr.node
    (0) (Tr.node (410692951015531660692951017) (Tr.node (269687162891046386192017259) branch5930
    .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch5130 .nil) (Tr.node (0)
    branch4532 branch8488))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8490 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-906337581937710861019650506) (Tr.node
    (1133122519841269841269841272) branch8477 branch8478) (Tr.node (0) branch8270 branch8271))
    (Tr.node (0) (Tr.node (-750117413003075435017358796) branch8479 branch8084) (Tr.node (0)
    branch8272 branch8481))) (Tr.node (0) (Tr.node (1880883516927650996813466560) (Tr.node
    (1198639787298935168609354075) branch8483 branch8484) (Tr.node (0) branch8275 branch8486))
    (Tr.node (0) (Tr.node (1484984326609874855488890582) branch8277 branch8487) (Tr.node (0)
    branch8279 branch8489))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8491 : Tr ℤ :=
  (Tr.node (0) (Tr.node (443817878028404344193817879) (Tr.node (-347222222222222222222222222)
    (Tr.node (-270124257158292814694759589) branch7676 .nil) (Tr.node (0) branch6121 .nil))
    (Tr.node (0) (Tr.node (-280059746079163554891710232) branch6337 .nil) .nil)) (Tr.node (0)
    (Tr.node (444613821138211382113821139) (Tr.node (234962406015037593984962406) branch6176
    .nil) (Tr.node (0) branch5528 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466)
    branch6512 .nil) (Tr.node (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-123183050012318305001231830`. -/
def branch8492 : Tr ℤ :=
  (Tr.node (-123183050012318305001231830) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `603505291005291005291005293`. -/
def branch8493 : Tr ℤ :=
  (Tr.node (603505291005291005291005293) (Tr.node (442406692406692406692406694) (Tr.node
    (-379939209726443768996960487) (Tr.node (-248632521133764296369965191) branch8492 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch6337 .nil) (Tr.node (0) branch5336 .nil))) (Tr.node (0)
    (Tr.node (426912568306010928961748634) .nil (Tr.node (0) branch5919 .nil)) (Tr.node (0)
    (Tr.node (-217013888888888888888888889) branch6922 .nil) (Tr.node (0) branch4938 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8494 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (408496732026143790849673203) (Tr.node
    (-165343915343915343915343915) branch8095 .nil) (Tr.node (0) branch6123 .nil)) (Tr.node (0)
    (Tr.node (-273522975929978118161925602) branch6934 .nil) (Tr.node (0) branch5139 .nil)))
    (Tr.node (0) (Tr.node (516528925619834710743801653) (Tr.node (-307314074984634296250768285)
    branch7713 .nil) .nil) (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil)
    (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8495 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-94482237339380196523053665) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8496 : Tr ℤ :=
  (Tr.node (0) (Tr.node (687482595377332219437482596) (Tr.node (319809941520467836257309942)
    (Tr.node (-274876305662451896646509070) branch5921 .nil) (Tr.node (0) branch5921 .nil))
    (Tr.node (0) (Tr.node (-262605042016806722689075630) branch7128 .nil) (Tr.node (0) branch4609
    .nil))) (Tr.node (0) (Tr.node (491898148148148148148148149) (Tr.node (0) branch6504 .nil)
    (Tr.node (0) branch5532 .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) branch6514
    .nil) (Tr.node (0) .nil branch8495))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762284080298786181139122318`. -/
def branch8497 : Tr ℤ :=
  (Tr.node (762284080298786181139122318) (Tr.node (0) (Tr.node (310945273631840796019900497)
    (Tr.node (-161082474226804123711340206) branch7323 .nil) (Tr.node (0) branch6516 .nil))
    (Tr.node (0) (Tr.node (305250305250305250305250305) .nil .nil) (Tr.node (0) branch5340
    .nil))) (Tr.node (0) (Tr.node (-390450691655510932619366354) (Tr.node
    (-282326369282891022021456804) branch7911 .nil) .nil) (Tr.node (0) (Tr.node
    (297619047619047619047619047) branch6925 .nil) (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8498 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-86805555555555555555555555) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8499 : Tr ℤ :=
  (Tr.node (0) (Tr.node (691964285714285714285714287) (Tr.node (-359638306617344841759145088)
    (Tr.node (204248366013071895424836601) branch8099 .nil) (Tr.node (0) branch6128 .nil)) .nil)
    (Tr.node (0) (Tr.node (-412912912912912912912912913) (Tr.node (-248015873015873015873015873)
    branch7509 .nil) (Tr.node (0) branch5536 .nil)) (Tr.node (0) (Tr.node (0) branch6519 .nil)
    (Tr.node (0) branch4542 branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8500 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-566465256797583081570996980) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) branch8101 .nil) (Tr.node (0) branch5436 .nil))
    (Tr.node (0) (Tr.node (0) branch7132 .nil) (Tr.node (0) branch4817 .nil))) (Tr.node (0)
    (Tr.node (-409915123456790123456790124) (Tr.node (-310366232153941651148355058) .nil .nil)
    (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (0) branch5265 .nil) (Tr.node (0)
    branch4545 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8501 : Tr ℤ :=
  (Tr.node (0) (Tr.node (118371212121212121212121212) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8502 : Tr ℤ :=
  (Tr.node (0) (Tr.node (708616780045351473922902496) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) branch7676 .nil) (Tr.node (0) branch5926 .nil)) (Tr.node (0)
    (Tr.node (277777777777777777777777778) branch5695 .nil) (Tr.node (0) branch4945 .nil)))
    (Tr.node (0) (Tr.node (-434027777777777777777777778) (Tr.node (242248062015503875968992248)
    branch7513 .nil) (Tr.node (0) branch4749 .nil)) (Tr.node (0) (Tr.node
    (-362318840579710144927536232) .nil .nil) (Tr.node (0) branch4441 branch8501))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3684264808784420131649414415`. -/
def branch8503 : Tr ℤ :=
  (Tr.node (3684264808784420131649414415) (Tr.node (-1686725133574909508018412617) (Tr.node (0)
    (Tr.node (0) branch7907 branch7711) (Tr.node (0) branch8282 branch8491)) (Tr.node (0)
    (Tr.node (-831614083493782741903042659) branch8493 branch8494) (Tr.node (0) branch8285
    branch8496))) (Tr.node (0) (Tr.node (1939888271600704498783556861) (Tr.node
    (1167650753040007425972338257) branch8497 branch7131) (Tr.node (0) branch8289 branch8499))
    (Tr.node (0) (Tr.node (-931864594145295899681864596) branch7916 branch8500) (Tr.node (0)
    branch8291 branch8502))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `705242414426087895475650580`. -/
def branch8504 : Tr ℤ :=
  (Tr.node (705242414426087895475650580) (Tr.node (-459251837007348029392117569) (Tr.node
    (355113636363636363636363636) (Tr.node (227479526842584167424931756) branch6788 .nil)
    (Tr.node (0) branch6524 .nil)) (Tr.node (0) (Tr.node (173611111111111111111111111) branch7516
    .nil) (Tr.node (0) branch5344 .nil))) (Tr.node (0) (Tr.node (413359788359788359788359789)
    (Tr.node (-281056773468240584598088813) branch7918 .nil) (Tr.node (0) branch5338 .nil))
    (Tr.node (0) (Tr.node (277777777777777777777777778) branch6932 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8505 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-558035714285714285714285716) (Tr.node (353107344632768361581920904)
    (Tr.node (-186011904761904761904761904) branch5120 .nil) (Tr.node (0) branch6134 .nil))
    (Tr.node (0) (Tr.node (-358422939068100358422939068) .nil .nil) (Tr.node (0) branch5149
    .nil))) (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node
    (-302846759539672925499697153) branch7724 .nil) (Tr.node (0) branch5725 .nil)) (Tr.node (0)
    (Tr.node (0) branch6726 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1018931878306878306878306882`. -/
def branch8506 : Tr ℤ :=
  (Tr.node (-1018931878306878306878306882) (Tr.node (477430555555555555555555556) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0)
    branch6332 .nil)) (Tr.node (0) (Tr.node (-342700479780671692940370116) branch7316 .nil)
    (Tr.node (0) branch5346 .nil))) (Tr.node (0) (Tr.node (-422093584177520501688374337) .nil
    (Tr.node (0) branch5727 .nil)) (Tr.node (0) (Tr.node (-234962406015037593984962406)
    branch6934 .nil) (Tr.node (0) branch4757 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8507 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-120569086086327465637810465) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8508 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-494416007445323406235458353) (Tr.node (-356125356125356125356125357)
    (Tr.node (-204248366013071895424836601) branch4764 .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) branch6925 .nil) (Tr.node (0) branch5151 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (297619047619047619047619047) branch7519 .nil) (Tr.node (0) branch4560
    .nil)) (Tr.node (0) (Tr.node (304383116883116883116883117) branch6527 .nil) (Tr.node (0)
    branch4551 branch8507))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-123426314490249321155270303`. -/
def branch8509 : Tr ℤ :=
  (Tr.node (-123426314490249321155270303) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-567968103513127209809674268`. -/
def branch8510 : Tr ℤ :=
  (Tr.node (-567968103513127209809674268) (Tr.node (567574786324786324786324787) (Tr.node
    (360576923076923076923076923) (Tr.node (0) branch8509 .nil) (Tr.node (0) branch6334 .nil))
    (Tr.node (0) (Tr.node (306372549019607843137254901) branch7318 .nil) (Tr.node (0) branch4675
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (250000000000000000000000000) branch7920 .nil)
    (Tr.node (0) branch5930 .nil)) (Tr.node (0) (Tr.node (303398058252427184466019417) branch6936
    .nil) (Tr.node (0) branch4949 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8511 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-84231805929919137466307277) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8512 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) branch8108 .nil)
    (Tr.node (0) branch5933 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0)
    branch4951 .nil))) (Tr.node (0) (Tr.node (-431575643440050219711236662) (Tr.node
    (-321543408360128617363344051) branch6934 .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) branch6530 .nil) (Tr.node (0) branch4555 branch8511))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `92182890855457227138643067`. -/
def branch8513 : Tr ℤ :=
  (Tr.node (92182890855457227138643067) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `819105054302422723475355055`. -/
def branch8514 : Tr ℤ :=
  (Tr.node (819105054302422723475355055) (Tr.node (536941580756013745704467355) (Tr.node (0)
    (Tr.node (226449275362318840579710144) branch8513 .nil) (Tr.node (0) branch6337 .nil))
    (Tr.node (0) (Tr.node (315656565656565656565656565) branch7523 .nil) (Tr.node (0) branch5351
    .nil))) (Tr.node (0) (Tr.node (343946540880503144654088051) (Tr.node (0) branch7922 .nil)
    (Tr.node (0) branch5935 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466) .nil .nil)
    (Tr.node (0) branch4953 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8515 : Tr ℤ :=
  (Tr.node (0) (Tr.node (110815602836879432624113475) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8516 : Tr ℤ :=
  (Tr.node (0) (Tr.node (637755102040816326530612246) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) (Tr.node (0) branch6140 .nil)) (Tr.node (0)
    (Tr.node (260416666666666666666666667) .nil .nil) (Tr.node (0) branch4955 .nil))) (Tr.node
    (0) (Tr.node (-418951858622790981109079830) (Tr.node (0) branch7525 .nil) (Tr.node (0)
    branch5546 .nil)) (Tr.node (0) (Tr.node (337837837837837837837837838) branch6533 .nil)
    (Tr.node (0) .nil branch8515))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-694698819698819698819698821`. -/
def branch8517 : Tr ℤ :=
  (Tr.node (-694698819698819698819698821) (Tr.node (471536351165980795610425242) (Tr.node (0)
    (Tr.node (241545893719806763285024154) branch8300 .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch7323 .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288850375505488157134604274) branch7925 .nil) (Tr.node (0) branch5938
    .nil)) (Tr.node (0) (Tr.node (-307629204265791632485643970) branch6174 .nil) (Tr.node (0)
    branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8518 : Tr ℤ :=
  (Tr.node (0) (Tr.node (106655290102389078498293515) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8519 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047621) (Tr.node (357434640522875816993464053)
    (Tr.node (268528464017185821697099892) branch7903 .nil) (Tr.node (0) branch5940 .nil))
    (Tr.node (0) (Tr.node (0) branch6942 .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (305250305250305250305250305) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-365141187925998052580331061) branch4914 .nil) (Tr.node (0) branch4560 branch8518))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8520 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2058937866509660334184330412) (Tr.node (-956998045880537856655178649)
    (Tr.node (-897170462387853692201518291) branch8504 branch8505) (Tr.node (0) branch8506
    branch8508)) (Tr.node (0) (Tr.node (-1729444283583537969502881789) branch8510 branch8107)
    (Tr.node (0) branch8297 branch8512))) (Tr.node (0) (Tr.node (2026791858251288373082421777)
    (Tr.node (-879197151126975688379197156) branch8514 branch8112) (Tr.node (0) branch8299
    branch8516)) (Tr.node (0) (Tr.node (1436879105398311680145296448) branch8517 branch8302)
    (Tr.node (0) branch8304 branch8519))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `101750101750101750101750101`. -/
def branch8521 : Tr ℤ :=
  (Tr.node (101750101750101750101750101) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `768362900715841892312480550`. -/
def branch8522 : Tr ℤ :=
  (Tr.node (768362900715841892312480550) (Tr.node (0) (Tr.node (339059674502712477396021700)
    (Tr.node (-173611111111111111111111111) branch8521 .nil) .nil) (Tr.node (0) (Tr.node
    (271444082519001085776330076) branch7528 .nil) (Tr.node (0) branch5550 .nil))) (Tr.node (0)
    (Tr.node (347222222222222222222222223) (Tr.node (0) branch7929 .nil) .nil) (Tr.node (0)
    (Tr.node (-274122807017543859649122807) branch6945 .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8523 : Tr ℤ :=
  (Tr.node (0) (Tr.node (652796495956873315363881403) (Tr.node (-351829513470044229995979092)
    (Tr.node (148809523809523809523809523) branch7962 .nil) (Tr.node (0) branch5169 .nil))
    (Tr.node (0) (Tr.node (244140625000000000000000000) .nil .nil) (Tr.node (0) branch5159
    .nil))) (Tr.node (0) (Tr.node (452898550724637681159420291) (Tr.node
    (300480769230769230769230769) branch7531 .nil) (Tr.node (0) branch5552 .nil)) (Tr.node (0)
    (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4564 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `92319054652880354505169867`. -/
def branch8524 : Tr ℤ :=
  (Tr.node (92319054652880354505169867) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8525 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-480433263452131376659678547) (Tr.node (378787878787878787878787878)
    (Tr.node (0) branch8524 .nil) (Tr.node (0) branch6343 .nil)) (Tr.node (0) (Tr.node
    (-333111259160559626915389740) branch5695 .nil) .nil)) (Tr.node (0) (Tr.node
    (425170068027210884353741497) (Tr.node (213310580204778156996587030) branch7933 .nil)
    (Tr.node (0) branch4566 .nil)) (Tr.node (0) (Tr.node (284090909090909090909090909) branch6949
    .nil) (Tr.node (0) branch4963 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8526 : Tr ℤ :=
  (Tr.node (0) (Tr.node (118539592223802750118539592) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8527 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-532581453634085213032581455) (Tr.node (0) (Tr.node
    (251004016064257028112449799) branch8119 .nil) (Tr.node (0) branch5946 .nil)) (Tr.node (0)
    (Tr.node (-286478227654698242933537051) .nil .nil) (Tr.node (0) branch4966 .nil))) (Tr.node
    (0) (Tr.node (397858796296296296296296298) (Tr.node (-208333333333333333333333333) .nil .nil)
    (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil)
    (Tr.node (0) branch4568 branch8526))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706469456469456469456469457`. -/
def branch8528 : Tr ℤ :=
  (Tr.node (706469456469456469456469457) (Tr.node (526094276094276094276094276) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) branch4905 .nil) (Tr.node (0) branch6542 .nil))
    (Tr.node (0) (Tr.node (0) branch7534 .nil) (Tr.node (0) branch5364 .nil))) (Tr.node (0)
    (Tr.node (416666666666666666666666667) (Tr.node (234741784037558685446009389) .nil .nil)
    (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node (-297383029341792228390166534)
    branch6953 .nil) (Tr.node (0) branch4968 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8529 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-694444444444444444444444445) (Tr.node (443262411347517730496453900)
    (Tr.node (257997936016511867905056759) branch8124 .nil) (Tr.node (0) branch6159 .nil))
    (Tr.node (0) (Tr.node (-276344878408253500368459838) branch6831 .nil) .nil)) (Tr.node (0)
    (Tr.node (353652263374485596707818931) (Tr.node (0) branch7744 .nil) (Tr.node (0) branch5559
    .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) branch6547 .nil) (Tr.node (0)
    branch4573 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-694796240009005966452774967`. -/
def branch8530 : Tr ℤ :=
  (Tr.node (-694796240009005966452774967) (Tr.node (528033794162826420890937021) (Tr.node
    (390625000000000000000000000) (Tr.node (215331610680447889750215331) branch6547 .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) branch7341 .nil) (Tr.node (0) branch5164
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) branch7581 .nil)
    (Tr.node (0) branch5288 .nil)) (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil)
    (Tr.node (0) branch4779 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8531 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2290586347678696433544944156) (Tr.node (0) (Tr.node
    (1017160336356764928193499625) branch8522 branch7737) (Tr.node (0) branch8306 branch8523))
    (Tr.node (0) (Tr.node (1236123769018505860611123771) branch8525 branch7935) (Tr.node (0)
    branch8309 branch8527))) (Tr.node (0) (Tr.node (-1333807808846855308677162493) (Tr.node
    (1110156576336675020885547204) branch8528 branch8121) (Tr.node (0) branch7938 branch8122))
    (Tr.node (0) (Tr.node (0) branch8312 branch8529) (Tr.node (0) branch8530 branch8126))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-80128205128205128205128205`. -/
def branch8532 : Tr ℤ :=
  (Tr.node (-80128205128205128205128205) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `843858885017421602787456447`. -/
def branch8533 : Tr ℤ :=
  (Tr.node (843858885017421602787456447) (Tr.node (-434027777777777777777777779) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) branch8532 .nil) (Tr.node (0) branch6552 .nil))
    (Tr.node (0) (Tr.node (-327868852459016393442622950) branch7542 .nil) (Tr.node (0) branch5370
    .nil))) (Tr.node (0) (Tr.node (360082304526748971193415638) (Tr.node
    (210437710437710437710437710) branch7513 .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0)
    (Tr.node (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8534 : Tr ℤ :=
  (Tr.node (0) (Tr.node (601851851851851851851851854) (Tr.node (403225806451612903225806452)
    (Tr.node (239463601532567049808429118) branch8315 .nil) (Tr.node (0) branch5891 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch5167 .nil))) (Tr.node (0) (Tr.node
    (496031746031746031746031746) (Tr.node (251762336354481369587109768) branch7749 .nil)
    (Tr.node (0) branch5752 .nil)) (Tr.node (0) (Tr.node (-328659070990359333917616126)
    branch5695 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8535 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-120510966497951313569534827) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8536 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-491215903837263060564031441) (Tr.node (380170316301703163017031630)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch6163 .nil)) (Tr.node
    (0) (Tr.node (-212585034013605442176870748) branch7155 .nil) (Tr.node (0) branch5169 .nil)))
    (Tr.node (0) (Tr.node (-405604719764011799410029500) (Tr.node (0) branch7544 .nil) .nil)
    (Tr.node (0) (Tr.node (-348189415041782729805013928) branch6555 .nil) (Tr.node (0) branch4580
    branch8535))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `102753801890669954788327168`. -/
def branch8537 : Tr ℤ :=
  (Tr.node (102753801890669954788327168) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8538 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-488628287135749822316986498) (Tr.node (365497076023391812865497076)
    (Tr.node (235849056603773584905660377) branch8537 .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) branch7347 .nil) (Tr.node (0) branch4724 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (264550264550264550264550264) branch7945 .nil) (Tr.node (0) branch5958
    .nil)) (Tr.node (0) (Tr.node (-303152789005658852061438965) branch6964 .nil) (Tr.node (0)
    branch4977 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8539 : Tr ℤ :=
  (Tr.node (0) (Tr.node (685307017543859649122807018) (Tr.node (-325520833333333333333333333)
    (Tr.node (0) branch4764 .nil) (Tr.node (0) branch6166 .nil)) (Tr.node (0) (Tr.node
    (-274725274725274725274725275) .nil .nil) (Tr.node (0) branch5171 .nil))) (Tr.node (0)
    (Tr.node (-488553880513679508654383026) (Tr.node (269396551724137931034482758) branch5760
    .nil) (Tr.node (0) branch4914 .nil)) (Tr.node (0) (Tr.node (337837837837837837837837837)
    branch5157 .nil) (Tr.node (0) branch4582 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8540 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-121447656060238037405878066) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8541 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734747023809523809523809525) (Tr.node (347222222222222222222222223)
    (Tr.node (0) branch6900 .nil) (Tr.node (0) branch5961 .nil)) (Tr.node (0) (Tr.node (0)
    branch6967 .nil) (Tr.node (0) branch4979 .nil))) (Tr.node (0) (Tr.node
    (-506365740740740740740740741) (Tr.node (293427230046948356807511737) .nil .nil) (Tr.node (0)
    branch5565 .nil)) (Tr.node (0) (Tr.node (-358851674641148325358851675) branch6557 .nil)
    (Tr.node (0) branch4584 branch8540))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-632494628127815900741664936`. -/
def branch8542 : Tr ℤ :=
  (Tr.node (-632494628127815900741664936) (Tr.node (-491898148148148148148148149) (Tr.node
    (-376128385155466399197592779) (Tr.node (0) branch7544 .nil) (Tr.node (0) branch6356 .nil))
    (Tr.node (0) (Tr.node (289351851851851851851851851) branch7547 .nil) (Tr.node (0) branch5375
    .nil))) (Tr.node (0) (Tr.node (-393612235717498875393612236) (Tr.node
    (-283286118980169971671388101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch5436 .nil) (Tr.node (0) branch4981 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8543 : Tr ℤ :=
  (Tr.node (0) (Tr.node (488281250000000000000000002) (Tr.node (0) (Tr.node
    (219876868953386103781882145) branch7676 .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch7158 .nil) (Tr.node (0) branch5175 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (228937728937728937728937728) branch7757 .nil) (Tr.node
    (0) branch5195 .nil)) (Tr.node (0) (Tr.node (307881773399014778325123153) .nil .nil) (Tr.node
    (0) branch4586 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8544 : Tr ℤ :=
  (Tr.node (0) (Tr.node (69444444444444444444444444) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8545 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-362318840579710144927536232) (Tr.node
    (-192901234567901234567901234) branch8132 .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (-284738041002277904328018223) branch7161 .nil) (Tr.node (0) branch4573 .nil)))
    (Tr.node (0) (Tr.node (-417425622343655130540376443) (Tr.node (-243664717348927875243664717)
    branch6962 .nil) .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch6560 .nil)
    (Tr.node (0) branch4589 branch8544))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `894081912600431118949637472`. -/
def branch8546 : Tr ℤ :=
  (Tr.node (894081912600431118949637472) (Tr.node (-685307017543859649122807018) (Tr.node
    (-416204217536071032186459489) (Tr.node (194704049844236760124610591) branch7676 .nil)
    (Tr.node (0) branch6170 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0)
    (Tr.node (-452196382428940568475452197) (Tr.node (289351851851851851851851851) branch7762
    .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch6159 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8547 : Tr ℤ :=
  (Tr.node (0) (Tr.node (119047619047619047619047619) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8548 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-661375661375661375661375664) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) branch7283 .nil) (Tr.node (0) branch5967 .nil))
    (Tr.node (0) (Tr.node (254755434782608695652173913) branch5869 .nil) .nil)) (Tr.node (0)
    (Tr.node (-443262411347517730496453901) (Tr.node (-223214285714285714285714285) branch7551
    .nil) (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0)
    branch4593 branch8547))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8549 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1407442875704000508682857000) (Tr.node (-2259500615313189175501502819)
    (Tr.node (-881834215167548500881834217) branch8533 branch8534) (Tr.node (0) branch8317
    branch8536)) (Tr.node (0) (Tr.node (0) branch8538 branch8539) (Tr.node (0) branch8320
    branch8541))) (Tr.node (0) (Tr.node (-1018967115887102047950088359) (Tr.node
    (1148801077448523268956705495) branch8542 branch8543) (Tr.node (0) branch8322 branch8545))
    (Tr.node (0) (Tr.node (-982703061269041436852268282) branch7950 branch8135) (Tr.node (0)
    branch8546 branch8548))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `816385582010582010582010584`. -/
def branch8550 : Tr ℤ :=
  (Tr.node (816385582010582010582010584) (Tr.node (-453795379537953795379537955) (Tr.node
    (347222222222222222222222222) (Tr.node (-192901234567901234567901234) branch7768 .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) branch5903 .nil) (Tr.node (0) branch5572
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) branch7954 .nil)
    (Tr.node (0) branch5970 .nil)) (Tr.node (0) (Tr.node (245098039215686274509803922) branch6975
    .nil) (Tr.node (0) branch4987 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8551 : Tr ℤ :=
  (Tr.node (0) (Tr.node (620039682539682539682539684) (Tr.node (-421822272215973003374578178)
    .nil (Tr.node (0) branch6174 .nil)) (Tr.node (0) (Tr.node (-356887937187723054960742326) .nil
    .nil) (Tr.node (0) branch5182 .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778)
    (Tr.node (-301750150875075437537718768) branch4759 .nil) (Tr.node (0) branch5764 .nil))
    (Tr.node (0) (Tr.node (-284090909090909090909090909) branch6765 .nil) (Tr.node (0) branch4789
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8552 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (330687830687830687830687832) (Tr.node
    (-270416441319632233639805300) branch8138 .nil) (Tr.node (0) branch6176 .nil)) (Tr.node (0)
    (Tr.node (0) branch7167 .nil) (Tr.node (0) branch5184 .nil))) (Tr.node (0) (Tr.node
    (466008771929824561403508772) .nil (Tr.node (0) branch5575 .nil)) (Tr.node (0) (Tr.node
    (-346901017576318223866790010) branch6567 .nil) (Tr.node (0) branch4597 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-100806451612903225806451612`. -/
def branch8553 : Tr ℤ :=
  (Tr.node (-100806451612903225806451612) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-552263916319215858386365301`. -/
def branch8554 : Tr ℤ :=
  (Tr.node (-552263916319215858386365301) (Tr.node (0) (Tr.node (347222222222222222222222222)
    (Tr.node (-171703296703296703296703296) branch8553 .nil) (Tr.node (0) branch6364 .nil))
    (Tr.node (0) (Tr.node (321750321750321750321750321) branch6504 .nil) .nil)) (Tr.node (0)
    (Tr.node (379774305555555555555555556) (Tr.node (237416904083570750237416904) branch7958
    .nil) .nil) (Tr.node (0) (Tr.node (301932367149758454106280193) branch6978 .nil) (Tr.node (0)
    branch4675 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8555 : Tr ℤ :=
  (Tr.node (0) (Tr.node (496031746031746031746031748) (Tr.node (437062937062937062937062937)
    (Tr.node (-265816055289739500265816055) .nil .nil) (Tr.node (0) branch6178 .nil)) (Tr.node
    (0) (Tr.node (-217013888888888888888888889) branch7169 .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (-485302273987798114254021077) (Tr.node (0) branch7768 .nil) (Tr.node
    (0) branch5577 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4599 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8556 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-87535014005602240896358543) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8557 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737158289241622574955908291) (Tr.node (393081761006289308176100629)
    (Tr.node (-179597701149425287356321839) branch6367 .nil) (Tr.node (0) branch4878 .nil))
    (Tr.node (0) (Tr.node (-287356321839080459770114943) .nil .nil) (Tr.node (0) branch4990
    .nil))) (Tr.node (0) (Tr.node (402046783625730994152046785) (Tr.node
    (-320307495195387572069186418) branch6499 .nil) (Tr.node (0) branch5580 .nil)) (Tr.node (0)
    (Tr.node (0) branch6569 .nil) (Tr.node (0) branch4601 branch8556))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8558 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-120860526951897510273144790) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8559 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-511063011063011063011063014) (Tr.node (0) (Tr.node
    (227066303360581289736603088) branch7783 .nil) (Tr.node (0) branch6182 .nil)) (Tr.node (0)
    (Tr.node (267857142857142857142857143) branch7175 .nil) .nil)) (Tr.node (0) (Tr.node
    (-413359788359788359788359789) (Tr.node (237642585551330798479087452) branch6367 .nil)
    (Tr.node (0) branch4732 .nil)) (Tr.node (0) (Tr.node (-352112676056338028169014085) .nil
    .nil) (Tr.node (0) branch4604 branch8558))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8560 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-182748538011695906432748538) .nil .nil)
    (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node (230627306273062730627306273) branch7178
    .nil) .nil)) (Tr.node (0) (Tr.node (434027777777777777777777779) (Tr.node
    (-310752019888129272840273461) branch5903 .nil) .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) branch6063 .nil) (Tr.node (0) branch4606 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8561 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-121802679658952496954933008) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8562 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-375375375375375375375375376) (Tr.node
    (256937307297019527235354573) branch6367 .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0)
    (Tr.node (290697674418604651162790697) branch6985 .nil) .nil)) (Tr.node (0) (Tr.node
    (508860153256704980842911878) (Tr.node (-323624595469255663430420711) branch7561 .nil)
    (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667)
    branch6573 .nil) (Tr.node (0) .nil branch8561))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2162208687495440429277099080`. -/
def branch8563 : Tr ℤ :=
  (Tr.node (-2162208687495440429277099080) (Tr.node (0) (Tr.node (-874536263273229778176855752)
    (Tr.node (-766594516594516594516594520) branch8550 branch8551) (Tr.node (0) branch8327
    branch8552)) (Tr.node (0) (Tr.node (1207277584744690007847902589) branch8554 branch8555)
    (Tr.node (0) branch8330 branch8557))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1293293998886104149262044001) branch8331 branch8332) (Tr.node (0) branch8334 branch8559))
    (Tr.node (0) (Tr.node (1532726667960586089241060005) branch8337 branch8560) (Tr.node (0)
    branch8339 branch8562))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-122518990443518745405537858`. -/
def branch8564 : Tr ℤ :=
  (Tr.node (-122518990443518745405537858) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `678780284043441938178780284`. -/
def branch8565 : Tr ℤ :=
  (Tr.node (678780284043441938178780284) (Tr.node (533383534136546184738955824) (Tr.node
    (-371655104063429137760158573) (Tr.node (-153186274509803921568627450) branch8564 .nil)
    (Tr.node (0) branch6576 .nil)) (Tr.node (0) (Tr.node (-328731097961867192636423405) .nil
    .nil) (Tr.node (0) branch5392 .nil))) (Tr.node (0) (Tr.node (-355113636363636363636363636)
    (Tr.node (-231481481481481481481481481) branch7968 .nil) (Tr.node (0) branch5983 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-647643709084387050488745407`. -/
def branch8566 : Tr ℤ :=
  (Tr.node (-647643709084387050488745407) (Tr.node (598659003831417624521072798) (Tr.node
    (-396825396825396825396825397) (Tr.node (244140625000000000000000000) branch8342 .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) branch7364 .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (0) branch6949 .nil) (Tr.node (0) branch5775 .nil)) (Tr.node (0)
    (Tr.node (0) branch5958 .nil) (Tr.node (0) branch4803 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8567 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-706845238095238095238095239) (Tr.node (337577160493827160493827161)
    (Tr.node (0) branch7335 .nil) (Tr.node (0) branch5375 .nil)) (Tr.node (0) (Tr.node
    (-282167042889390519187358916) branch7184 .nil) (Tr.node (0) branch5195 .nil))) (Tr.node (0)
    (Tr.node (381944444444444444444444446) (Tr.node (-315457413249211356466876971) branch7565
    .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node (248015873015873015873015873) .nil
    .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8568 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-556379821958456973293768548) (Tr.node (-441696113074204946996466431)
    (Tr.node (-192901234567901234567901234) branch8146 .nil) (Tr.node (0) branch6190 .nil))
    (Tr.node (0) (Tr.node (275330396475770925110132158) branch7186 .nil) (Tr.node (0) branch4501
    .nil))) (Tr.node (0) (Tr.node (-455729166666666666666666667) (Tr.node
    (298685782556750298685782556) branch7783 .nil) (Tr.node (0) branch5593 .nil)) (Tr.node (0)
    (Tr.node (0) branch6782 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-643738977072310405643738979`. -/
def branch8569 : Tr ℤ :=
  (Tr.node (-643738977072310405643738979) (Tr.node (0) (Tr.node (314070351758793969849246231)
    (Tr.node (239234449760765550239234449) branch8055 .nil) (Tr.node (0) branch6383 .nil))
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5395
    .nil))) (Tr.node (0) (Tr.node (423441734417344173441734417) (Tr.node
    (248015873015873015873015873) branch7972 .nil) (Tr.node (0) branch5988 .nil)) (Tr.node (0)
    (Tr.node (274122807017543859649122807) branch6993 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8570 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-687210648148148148148148149) (Tr.node (-334821428571428571428571429)
    (Tr.node (198412698412698412698412698) branch8149 .nil) .nil) (Tr.node (0) (Tr.node
    (-272331154684095860566448802) .nil .nil) (Tr.node (0) branch5199 .nil))) (Tr.node (0)
    (Tr.node (-478927203065134099616858239) (Tr.node (254841997961264016309887869) branch6962
    .nil) (Tr.node (0) branch5252 .nil)) (Tr.node (0) (Tr.node (0) branch6786 .nil) (Tr.node (0)
    branch4613 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8571 : Tr ℤ :=
  (Tr.node (0) (Tr.node (115740740740740740740740740) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8572 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-525210084033613445378151262) (Tr.node (-364128173116937161880982106)
    (Tr.node (264550264550264550264550264) branch8151 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch5436 .nil) (Tr.node (0) branch5003 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-318674314850223072020395156) branch7571 .nil) (Tr.node (0) branch5598 .nil)) (Tr.node (0)
    (Tr.node (-354777672658467360454115421) branch6580 .nil) (Tr.node (0) branch4616
    branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8573 : Tr ℤ :=
  (Tr.node (0) (Tr.node (91508052708638360175695461) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8574 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (360082304526748971193415638) (Tr.node
    (-173611111111111111111111111) branch7976 .nil) (Tr.node (0) branch4813 .nil)) (Tr.node (0)
    (Tr.node (270562770562770562770562770) branch6998 .nil) (Tr.node (0) branch4501 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (284090909090909090909090909) branch6476 .nil) .nil)
    (Tr.node (0) (Tr.node (365497076023391812865497076) branch6583 .nil) (Tr.node (0) branch4401
    branch8573))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8575 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2901211971763074900188300138) (Tr.node (-969064265656247100777374691)
    (Tr.node (0) branch8565 branch8341) (Tr.node (0) branch8566 branch8567)) (Tr.node (0)
    (Tr.node (1348920062941444520391888816) branch8346 branch8568) (Tr.node (0) branch8348
    branch8148))) (Tr.node (0) (Tr.node (2114357050185371327070791244) (Tr.node
    (-780174037092105458898730741) branch8569 branch8570) (Tr.node (0) branch7790 branch8572))
    (Tr.node (0) (Tr.node (1444404722604001042031602308) branch8351 branch8352) (Tr.node (0)
    branch8354 branch8574))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4201183878998144242568815180`. -/
def branch8576 : Tr ℤ :=
  (Tr.node (4201183878998144242568815180) (Tr.node (-3931711856091502504276522866) (Tr.node
    (-3431162557372192643113335481) (Tr.node (4380436258372417466929752077) branch8367
    branch8377) (Tr.node (0) branch8388 branch8406)) (Tr.node (0) (Tr.node
    (-2856485105333704183894344994) branch8421 branch8437) (Tr.node (0) branch8450 branch8465)))
    (Tr.node (0) (Tr.node (-3497558495385488142307835582) (Tr.node
    (-2677132315294391214768550656) branch8476 branch8490) (Tr.node (0) branch8503 branch8520))
    (Tr.node (0) (Tr.node (0) branch8531 branch8549) (Tr.node (0) branch8563 branch8575))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8577 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-118371212121212121212121212) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8578 : Tr ℤ :=
  (Tr.node (0) (Tr.node (446428571428571428571428573) (Tr.node (0) (Tr.node
    (238095238095238095238095238) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (221631205673758865248226950) branch5095 .nil) (Tr.node (0) branch5008 .nil))) (Tr.node (0)
    (Tr.node (-455729166666666666666666667) (Tr.node (225225225225225225225225225) branch7578
    .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4621 branch8577))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8579 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-350560897435897435897435898) (Tr.node
    (201938610662358642972536348) branch7980 .nil) (Tr.node (0) branch4895 .nil)) (Tr.node (0)
    (Tr.node (-279017857142857142857142857) branch6470 .nil) (Tr.node (0) branch5010 .nil)))
    (Tr.node (0) (Tr.node (-397858796296296296296296298) (Tr.node (272925764192139737991266375)
    branch7382 .nil) .nil) (Tr.node (0) (Tr.node (0) branch6394 .nil) (Tr.node (0) branch4406
    branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `746693121693121693121693124`. -/
def branch8580 : Tr ℤ :=
  (Tr.node (746693121693121693121693124) (Tr.node (528381642512077294685990339) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) (Tr.node (0)
    branch5362 .nil)) (Tr.node (0) (Tr.node (318877551020408163265306122) branch5325 .nil)
    (Tr.node (0) branch5209 .nil))) (Tr.node (0) (Tr.node (-396286231884057971014492754) (Tr.node
    (0) branch7797 .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0) (Tr.node
    (250000000000000000000000000) .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8581 : Tr ℤ :=
  (Tr.node (0) (Tr.node (116713352007469654528478057) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8582 : Tr ℤ :=
  (Tr.node (0) (Tr.node (493421052631578947368421054) (Tr.node (395569620253164556962025317)
    (Tr.node (0) branch6512 .nil) .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424)
    branch6425 .nil) (Tr.node (0) branch5013 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch7581 .nil) (Tr.node (0) branch4560 .nil)) (Tr.node (0)
    (Tr.node (-334821428571428571428571429) branch6325 .nil) (Tr.node (0) branch4408
    branch8581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8583 : Tr ℤ :=
  (Tr.node (0) (Tr.node (104690117252931323283082077) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8584 : Tr ℤ :=
  (Tr.node (0) (Tr.node (616039426523297491039426524) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6003 .nil)) (Tr.node (0)
    (Tr.node (-275735294117647058823529412) branch5760 .nil) (Tr.node (0) branch5020 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7122 .nil) (Tr.node (0) branch5409 .nil))
    (Tr.node (0) (Tr.node (-339673913043478260869565217) branch6176 .nil) (Tr.node (0) branch4415
    branch8583))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `862150415721844293272864703`. -/
def branch8585 : Tr ℤ :=
  (Tr.node (862150415721844293272864703) (Tr.node (530478395061728395061728397) (Tr.node
    (-411184210526315789473684211) (Tr.node (0) branch6499 .nil) (Tr.node (0) branch6209 .nil))
    (Tr.node (0) (Tr.node (-241312741312741312741312741) branch6217 .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778) (Tr.node
    (-297619047619047619047619047) branch7586 .nil) (Tr.node (0) branch5611 .nil)) (Tr.node (0)
    (Tr.node (267094017094017094017094017) branch6597 .nil) (Tr.node (0) .nil branch8457))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1734775605777453849722178135`. -/
def branch8586 : Tr ℤ :=
  (Tr.node (-1734775605777453849722178135) (Tr.node (0) (Tr.node (-1026474625795508647800668177)
    (Tr.node (-1305527998236331569664903002) branch8358 branch8578) (Tr.node (0) branch8157
    branch8579)) (Tr.node (0) (Tr.node (-788300849978481557428925854) branch8580 branch8582)
    (Tr.node (0) branch8160 branch8360))) (Tr.node (0) (Tr.node (1656702307252425432125155825)
    (Tr.node (-803720611051438119107292042) branch8361 branch8163) (Tr.node (0) branch8165
    branch8363)) (Tr.node (0) (Tr.node (1244968921321260502547052261) branch8167 branch8584)
    (Tr.node (0) branch8585 branch8366))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8587 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-118595825426944971537001897) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8588 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-498670212765957446808510640) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) branch5813 .nil) (Tr.node (0) branch6006 .nil)) (Tr.node (0)
    (Tr.node (0) branch6934 .nil) (Tr.node (0) branch5025 .nil))) (Tr.node (0) (Tr.node
    (493680884676145339652448657) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0)
    branch5275 .nil)) (Tr.node (0) (Tr.node (-327797202797202797202797203) branch5464 .nil)
    (Tr.node (0) .nil branch8587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-623005089717046238785369225`. -/
def branch8589 : Tr ℤ :=
  (Tr.node (-623005089717046238785369225) (Tr.node (602324263038548752834467121) (Tr.node
    (359195402298850574712643678) (Tr.node (0) branch8171 .nil) (Tr.node (0) branch6213 .nil))
    (Tr.node (0) (Tr.node (-341530054644808743169398907) branch7202 .nil) .nil)) (Tr.node (0)
    (Tr.node (385802469135802469135802470) (Tr.node (274725274725274725274725274) branch7253
    .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node (217013888888888888888888888)
    branch6049 .nil) (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8590 : Tr ℤ :=
  (Tr.node (0) (Tr.node (89605734767025089605734767) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8591 : Tr ℤ :=
  (Tr.node (0) (Tr.node (679347826086956521739130437) (Tr.node (416666666666666666666666667)
    (Tr.node (-173611111111111111111111111) branch7196 .nil) (Tr.node (0) branch6011 .nil))
    (Tr.node (0) (Tr.node (228102189781021897810218978) .nil .nil) (Tr.node (0) branch5029
    .nil))) (Tr.node (0) (Tr.node (347222222222222222222222223) (Tr.node
    (289351851851851851851851851) branch6547 .nil) (Tr.node (0) branch5417 .nil)) (Tr.node (0)
    (Tr.node (0) branch5157 .nil) (Tr.node (0) branch4423 branch8590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8592 : Tr ℤ :=
  (Tr.node (0) (Tr.node (98039215686274509803921568) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `995953937130407718643012765`. -/
def branch8593 : Tr ℤ :=
  (Tr.node (995953937130407718643012765) (Tr.node (635162601626016260162601626) (Tr.node
    (407166123778501628664495114) .nil (Tr.node (0) branch6217 .nil)) (Tr.node (0) (Tr.node
    (304878048780487804878048780) branch7206 .nil) (Tr.node (0) branch5221 .nil))) (Tr.node (0)
    (Tr.node (-439257028112449799196787149) (Tr.node (0) branch7167 .nil) (Tr.node (0) branch4867
    .nil)) (Tr.node (0) (Tr.node (-318877551020408163265306122) branch6604 .nil) (Tr.node (0)
    branch4478 branch8592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8594 : Tr ℤ :=
  (Tr.node (0) (Tr.node (676406926406926406926406928) (Tr.node (-368265993265993265993265994)
    (Tr.node (-275330396475770925110132158) branch5607 .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7014 .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-320512820512820512820512820) branch7395 .nil) (Tr.node (0) branch5420 .nil)) (Tr.node (0)
    (Tr.node (297619047619047619047619047) branch5682 .nil) (Tr.node (0) branch4425
    branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8595 : Tr ℤ :=
  (Tr.node (0) (Tr.node (115420129270544783010156971) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8596 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-520833333333333333333333334) (Tr.node (-372023809523809523809523809)
    (Tr.node (248015873015873015873015873) branch7561 .nil) (Tr.node (0) branch6014 .nil))
    (Tr.node (0) (Tr.node (-270953757225433526011560693) branch7016 .nil) .nil)) (Tr.node (0)
    (Tr.node (-473484848484848484848484849) (Tr.node (228519195612431444241316270) .nil .nil)
    (Tr.node (0) branch4968 .nil)) (Tr.node (0) (Tr.node (-248015873015873015873015873)
    branch6606 .nil) (Tr.node (0) branch4638 branch8595))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8597 : Tr ℤ :=
  (Tr.node (0) (Tr.node (99920063948840927258193445) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8598 : Tr ℤ :=
  (Tr.node (0) (Tr.node (683922558922558922558922560) (Tr.node (328453453453453453453453455)
    (Tr.node (-268240343347639484978540772) branch7997 .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) branch7021 .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (454059829059829059829059830) (Tr.node (258799171842650103519668737) branch7595
    .nil) (Tr.node (0) branch5425 .nil)) (Tr.node (0) (Tr.node (298566878980891719745222930)
    branch6407 .nil) (Tr.node (0) .nil branch8597))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8599 : Tr ℤ :=
  (Tr.node (0) (Tr.node (69754464285714285714285714) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-605450513538748832866479930`. -/
def branch8600 : Tr ℤ :=
  (Tr.node (-605450513538748832866479930) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (-161498708010335917312661498) branch8180 .nil) (Tr.node (0) branch6222 .nil))
    (Tr.node (0) (Tr.node (250000000000000000000000000) branch7212 .nil) (Tr.node (0) branch4528
    .nil))) (Tr.node (0) (Tr.node (-411184210526315789473684211) (Tr.node
    (-299043062200956937799043062) branch6060 .nil) .nil) (Tr.node (0) (Tr.node
    (322997416020671834625322997) branch6610 .nil) (Tr.node (0) branch4644 branch8599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8601 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1438339755365739503771240710) (Tr.node (1497369901803513108816214783)
    (Tr.node (-859788359788359788359788362) branch7807 branch8588) (Tr.node (0) branch8589
    branch8173)) (Tr.node (0) (Tr.node (0) branch8369 branch8591) (Tr.node (0) branch8593
    branch8594))) (Tr.node (0) (Tr.node (-1070924307614768497763461460) (Tr.node (0) branch8373
    branch8596) (Tr.node (0) branch8176 branch8177)) (Tr.node (0) (Tr.node
    (1415449774628972623960092634) branch8179 branch8598) (Tr.node (0) branch8600 branch8376))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8602 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-85034013605442176870748299) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8603 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-614872685185185185185185186) (Tr.node (-420403587443946188340807175)
    (Tr.node (195618153364632237871674491) branch8184 .nil) (Tr.node (0) branch6020 .nil))
    (Tr.node (0) (Tr.node (233208955223880597014925373) .nil .nil) (Tr.node (0) branch5037
    .nil))) (Tr.node (0) (Tr.node (434027777777777777777777779) (Tr.node
    (-301204819277108433734939759) branch7599 .nil) (Tr.node (0) branch5621 .nil)) (Tr.node (0)
    (Tr.node (0) branch5436 .nil) (Tr.node (0) branch4458 branch8602))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8604 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-120307988450433108758421559) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8605 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-480334538878842676311030743) (Tr.node (376506024096385542168674699)
    (Tr.node (0) branch6660 .nil) .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil
    .nil) (Tr.node (0) branch4705 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-313283208020050125313283208) branch7367 .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) branch6416 .nil) (Tr.node (0) branch4433 branch8604))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-544733044733044733044733046`. -/
def branch8606 : Tr ℤ :=
  (Tr.node (-544733044733044733044733046) (Tr.node (556865828092243186582809224) (Tr.node (0)
    (Tr.node (0) branch7679 .nil) (Tr.node (0) branch5221 .nil)) (Tr.node (0) (Tr.node
    (-333333333333333333333333333) branch7217 .nil) .nil)) (Tr.node (0) (Tr.node
    (-303819444444444444444444445) (Tr.node (-284738041002277904328018223) branch7821 .nil)
    (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (301204819277108433734939759) branch5449
    .nil) (Tr.node (0) branch4837 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8607 : Tr ℤ :=
  (Tr.node (0) (Tr.node (644841269841269841269841271) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) branch8003 .nil) (Tr.node (0) branch6023 .nil)) (Tr.node (0)
    (Tr.node (252695417789757412398921833) branch6871 .nil) (Tr.node (0) branch5041 .nil)))
    (Tr.node (0) (Tr.node (353652263374485596707818931) (Tr.node (162760416666666666666666666)
    branch7602 .nil) (Tr.node (0) branch5624 .nil)) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8608 : Tr ℤ :=
  (Tr.node (0) (Tr.node (103993344425956738768718801) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8609 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-515109890109890109890109892) (Tr.node (400641025641025641025641026)
    (Tr.node (252525252525252525252525252) branch8006 .nil) (Tr.node (0) branch6026 .nil))
    (Tr.node (0) (Tr.node (0) branch7029 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-434027777777777777777777778) (Tr.node (287356321839080459770114942) branch6788
    .nil) (Tr.node (0) branch4686 .nil)) (Tr.node (0) (Tr.node (316722972972972972972972973)
    branch6616 .nil) (Tr.node (0) .nil branch8608))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8610 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539684) (Tr.node (301308539944903581267217631)
    (Tr.node (0) branch4764 .nil) (Tr.node (0) branch6031 .nil)) (Tr.node (0) (Tr.node
    (-276548672566371681415929204) branch7034 .nil) (Tr.node (0) branch5045 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (283446712018140589569160997) branch6209 .nil) (Tr.node (0) branch5436
    .nil)) (Tr.node (0) (Tr.node (340599455040871934604904632) branch5880 .nil) (Tr.node (0)
    branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8611 : Tr ℤ :=
  (Tr.node (0) (Tr.node (114784205693296602387511478) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8612 : Tr ℤ :=
  (Tr.node (0) (Tr.node (639619883040935672514619883) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) branch8195 .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) branch6606 .nil) .nil)) (Tr.node (0) (Tr.node
    (-447341513292433537832310839) (Tr.node (223613595706618962432915921) branch7607 .nil)
    (Tr.node (0) branch5630 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6622
    .nil) (Tr.node (0) .nil branch8611))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2057437321042513325900116556`. -/
def branch8613 : Tr ℤ :=
  (Tr.node (-2057437321042513325900116556) (Tr.node (2319111310498642448474126927) (Tr.node
    (1581902644861076677493113907) (Tr.node (1096230158730158730158730160) branch7818 branch8603)
    (Tr.node (0) branch7820 branch8605)) (Tr.node (0) (Tr.node (1168333146527119362433454120)
    branch8606 branch8607) (Tr.node (0) branch8187 branch8382))) (Tr.node (0) (Tr.node
    (1881963708109064384002202941) (Tr.node (1144156160603529024581656164) branch8383 branch8609)
    (Tr.node (0) branch8191 branch8385)) (Tr.node (0) (Tr.node (-919603217906542006264997956)
    branch8194 branch8610) (Tr.node (0) branch8612 branch8387))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8614 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-118708452041785375118708452) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8615 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-504032258064516129032258066) (Tr.node (-390625000000000000000000000)
    (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node
    (0) (Tr.node (-268624641833810888252148997) branch6425 .nil) (Tr.node (0) branch5048 .nil)))
    (Tr.node (0) (Tr.node (496031746031746031746031746) .nil (Tr.node (0) branch5634 .nil))
    (Tr.node (0) (Tr.node (315656565656565656565656565) .nil .nil) (Tr.node (0) branch4657
    branch8614))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8616 : Tr ℤ :=
  (Tr.node (0) (Tr.node (110913930789707187222715173) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8617 : Tr ℤ :=
  (Tr.node (0) (Tr.node (637755102040816326530612245) (Tr.node (405844155844155844155844156)
    (Tr.node (0) branch6833 .nil) (Tr.node (0) branch6037 .nil)) (Tr.node (0) (Tr.node (0)
    branch7040 .nil) .nil)) (Tr.node (0) (Tr.node (444932998324958123953098828) (Tr.node
    (297619047619047619047619047) .nil .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node
    (281531531531531531531531532) branch6626 .nil) (Tr.node (0) .nil branch8616))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8618 : Tr ℤ :=
  (Tr.node (0) (Tr.node (89349535382416011436740528) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8619 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (359195402298850574712643678) (Tr.node
    (-182215743440233236151603498) branch8018 .nil) .nil) (Tr.node (0) (Tr.node
    (260416666666666666666666667) branch7044 .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0)
    (Tr.node (-476579520697167755991285404) (Tr.node (-305623471882640586797066014) branch5880
    .nil) .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch6629 .nil) (Tr.node
    (0) branch4452 branch8618))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8620 : Tr ℤ :=
  (Tr.node (0) (Tr.node (109938434476693051890941072) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8621 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-468474426807760141093474429) (Tr.node (373357228195937873357228196)
    (Tr.node (-268817204301075268817204301) branch8021 .nil) (Tr.node (0) branch5532 .nil))
    (Tr.node (0) (Tr.node (0) branch7047 .nil) .nil)) (Tr.node (0) (Tr.node
    (369623655913978494623655916) (Tr.node (233644859813084112149532710) branch7204 .nil)
    (Tr.node (0) branch5447 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947369) branch6300
    .nil) (Tr.node (0) branch4456 branch8620))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-623797498797498797498797502`. -/
def branch8622 : Tr ℤ :=
  (Tr.node (-623797498797498797498797502) (Tr.node (0) (Tr.node (363372093023255813953488372)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) branch6046 .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7622 .nil) (Tr.node (0) branch5642
    .nil)) (Tr.node (0) (Tr.node (-324394463667820069204152249) branch6597 .nil) (Tr.node (0)
    branch4668 branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8623 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2827656420060463766981781818) (Tr.node (-938594237305912128642579062)
    (Tr.node (-1432550016534391534391534395) branch8390 branch8615) (Tr.node (0) branch8392
    branch8394)) (Tr.node (0) (Tr.node (-776907320610328129125121609) branch8396 branch8617)
    (Tr.node (0) branch7614 branch8398))) (Tr.node (0) (Tr.node (-1245386539443191886285705595)
    (Tr.node (-870405179615705931495405181) branch8399 branch8619) (Tr.node (0) branch8202
    branch8402)) (Tr.node (0) (Tr.node (0) branch8403 branch8621) (Tr.node (0) branch8622
    branch8023))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8624 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-118427285646612979630506868) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8625 : Tr ℤ :=
  (Tr.node (0) (Tr.node (568181818181818181818181819) (Tr.node (-419463087248322147651006711)
    (Tr.node (-198412698412698412698412698) branch6888 .nil) (Tr.node (0) branch6046 .nil))
    (Tr.node (0) (Tr.node (266524520255863539445628997) branch7238 .nil) (Tr.node (0) branch5025
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-300842358604091456077015643) branch7625 .nil)
    (Tr.node (0) branch5223 .nil)) (Tr.node (0) (Tr.node (0) branch4759 .nil) (Tr.node (0) .nil
    branch8624))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8626 : Tr ℤ :=
  (Tr.node (0) (Tr.node (100160256410256410256410256) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8627 : Tr ℤ :=
  (Tr.node (0) (Tr.node (612289186507936507936507938) (Tr.node (-325520833333333333333333334)
    (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch6049 .nil)) (Tr.node (0)
    (Tr.node (-279433681073025335320417287) branch7051 .nil) (Tr.node (0) branch4878 .nil)))
    (Tr.node (0) (Tr.node (376918859649122807017543861) (Tr.node (0) branch6156 .nil) .nil)
    (Tr.node (0) (Tr.node (318877551020408163265306122) branch6443 .nil) (Tr.node (0) branch4462
    branch8626))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-539825539825539825539825542`. -/
def branch8628 : Tr ℤ :=
  (Tr.node (-539825539825539825539825542) (Tr.node (542534722222222222222222223) (Tr.node
    (-378787878787878787878787879) (Tr.node (-248262164846077457795431976) branch8410 .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) branch6784 .nil) (Tr.node (0) branch5261
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) branch6949 .nil)
    (Tr.node (0) branch5837 .nil)) (Tr.node (0) (Tr.node (289351851851851851851851852) branch6848
    .nil) (Tr.node (0) branch4867 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8629 : Tr ℤ :=
  (Tr.node (0) (Tr.node (110229276895943562610229276) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8630 : Tr ℤ :=
  (Tr.node (0) (Tr.node (473484848484848484848484850) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) branch8028 .nil) (Tr.node (0) branch6053 .nil)) (Tr.node (0)
    (Tr.node (235552763819095477386934674) .nil .nil) (Tr.node (0) branch5063 .nil))) (Tr.node
    (0) (Tr.node (426413255360623781676413256) (Tr.node (227686703096539162112932604) branch5880
    .nil) (Tr.node (0) branch4510 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687831)
    .nil .nil) (Tr.node (0) branch4675 branch8629))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8631 : Tr ℤ :=
  (Tr.node (0) (Tr.node (112917795844625112917795844) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8632 : Tr ℤ :=
  (Tr.node (0) (Tr.node (520833333333333333333333334) (Tr.node (324074074074074074074074075)
    (Tr.node (-267379679144385026737967914) branch7298 .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) (Tr.node (0) branch5066 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (270562770562770562770562770) branch7635 .nil) .nil) (Tr.node (0)
    (Tr.node (-340290381125226860254083485) branch6450 .nil) (Tr.node (0) branch4471
    branch8631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8633 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1528550508456534866508319241) (Tr.node (1502954534597476154404528475)
    (Tr.node (-736174099269337364575459816) branch8408 branch8625) (Tr.node (0) branch8209
    branch8627)) (Tr.node (0) (Tr.node (1247265364589925993434765368) branch8628 branch8412)
    (Tr.node (0) branch8212 branch8414))) (Tr.node (0) (Tr.node (1822943633242867006830996504)
    (Tr.node (1136092624579466684729842628) branch8415 branch8630) (Tr.node (0) branch8214
    branch8417)) (Tr.node (0) (Tr.node (1360976390101938347552382644) branch8032 branch8632)
    (Tr.node (0) branch8418 branch8420))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-588785649761259517357078336`. -/
def branch8634 : Tr ℤ :=
  (Tr.node (-588785649761259517357078336) (Tr.node (424382716049382716049382717) (Tr.node
    (-369822485207100591715976331) (Tr.node (0) branch8422 .nil) (Tr.node (0) branch6453 .nil))
    (Tr.node (0) (Tr.node (0) branch7440 .nil) (Tr.node (0) branch5269 .nil))) (Tr.node (0)
    (Tr.node (-408496732026143790849673202) (Tr.node (245098039215686274509803921) .nil .nil)
    (Tr.node (0) branch5392 .nil)) (Tr.node (0) (Tr.node (-295275590551181102362204725)
    branch6859 .nil) (Tr.node (0) branch4878 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8635 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (-183823529411764705882352941) branch8219 .nil) (Tr.node (0) branch6058 .nil)) (Tr.node (0)
    (Tr.node (-202922077922077922077922078) branch7061 .nil) (Tr.node (0) branch4501 .nil)))
    (Tr.node (0) (Tr.node (-462962962962962962962962963) (Tr.node (-302297460701330108827085852)
    branch7642 .nil) .nil) (Tr.node (0) (Tr.node (328083989501312335958005249) branch6646 .nil)
    (Tr.node (0) branch4682 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8636 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-119560019129603060736489717) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8637 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-548245614035087719298245615) (Tr.node (438596491228070175438596491)
    (Tr.node (221631205673758865248226950) branch8038 .nil) (Tr.node (0) branch6063 .nil))
    (Tr.node (0) (Tr.node (-274524158125915080527086383) branch7065 .nil) .nil)) (Tr.node (0)
    (Tr.node (434027777777777777777777778) (Tr.node (-217013888888888888888888888) branch5880
    .nil) (Tr.node (0) branch4651 .nil)) (Tr.node (0) (Tr.node (294811320754716981132075471)
    branch6650 .nil) (Tr.node (0) branch4478 branch8636))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch8638 : Tr ℤ :=
  (Tr.node (0) (Tr.node (102965403624382207578253706) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1018931878306878306878306879`. -/
def branch8639 : Tr ℤ :=
  (Tr.node (1018931878306878306878306879) (Tr.node (-564449917898193760262725781) (Tr.node
    (339673913043478260869565217) (Tr.node (235404896421845574387947269) branch6524 .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) branch6817 .nil) (Tr.node (0) branch5275
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) branch6949 .nil)
    (Tr.node (0) branch5660 .nil)) (Tr.node (0) (Tr.node (-319420783645655877342419080)
    branch5449 .nil) (Tr.node (0) branch4686 branch8638))))

end TernaryGoldbach.MinorArcs.SmallG2
