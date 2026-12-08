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
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup017
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9720 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-107043459644615713979875829) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9721 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (319809941520467836257309942) (Tr.node
    (-269541778975741239892183288) branch7581 .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) branch7100 .nil) (Tr.node (0) branch5108 .nil)))
    (Tr.node (0) (Tr.node (461154513888888888888888889) (Tr.node (297619047619047619047619047)
    branch7110 .nil) (Tr.node (0) branch5499 branch9720)) (Tr.node (0) (Tr.node
    (330687830687830687830687831) branch6489 .nil) (Tr.node (0) .nil branch8676))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `733208406819517930629041742`. -/
def branch9722 : Tr ℤ :=
  (Tr.node (733208406819517930629041742) (Tr.node (-491898148148148148148148149) (Tr.node
    (330105633802816901408450704) (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4955 .nil)) (Tr.node (0) (Tr.node (207641196013289036544850498) .nil .nil) (Tr.node (0)
    branch5312 branch9512))) (Tr.node (0) (Tr.node (365497076023391812865497076) (Tr.node
    (-284252416145537237066515065) branch6859 .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0)
    (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4609 branch8881))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9723 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720796130952380952380952383) (Tr.node (-365039632874426366291197330)
    (Tr.node (0) branch8073 .nil) (Tr.node (0) branch5894 .nil)) (Tr.node (0) (Tr.node
    (-286041189931350114416475972) branch5493 .nil) (Tr.node (0) branch4642 branch9108)))
    (Tr.node (0) (Tr.node (-488281250000000000000000000) (Tr.node (221369539551357733175914994)
    branch7482 .nil) (Tr.node (0) branch5501 branch9516)) (Tr.node (0) (Tr.node
    (-328947368421052631578947368) branch6491 .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9724 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-105954651409196863742318287) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9725 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-510899182561307901907356948) (Tr.node (289351851851851851851851853)
    (Tr.node (218722659667541557305336832) branch8259 .nil) (Tr.node (0) branch6104 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node
    (-434027777777777777777777778) (Tr.node (292397660818713450292397660) .nil .nil) (Tr.node (0)
    .nil branch9724)) (Tr.node (0) (Tr.node (-330396475770925110132158590) branch6098 .nil)
    (Tr.node (0) branch4724 branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-655045351473922902494331068`. -/
def branch9726 : Tr ℤ :=
  (Tr.node (-655045351473922902494331068) (Tr.node (-558035714285714285714285715) (Tr.node
    (-297619047619047619047619047) (Tr.node (0) branch8261 .nil) (Tr.node (0) branch6298 .nil))
    (Tr.node (0) (Tr.node (-257731958762886597938144330) branch7283 .nil) (Tr.node (0) branch5316
    branch9322))) (Tr.node (0) (Tr.node (-424551188743328481319747696) (Tr.node
    (267094017094017094017094017) branch7891 .nil) (Tr.node (0) branch5695 .nil)) (Tr.node (0)
    (Tr.node (-289351851851851851851851851) branch6693 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9727 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) branch5891 .nil)
    .nil) (Tr.node (0) (Tr.node (246710526315789473684210526) branch6312 .nil) (Tr.node (0)
    branch5114 branch9112))) (Tr.node (0) (Tr.node (-409958258795468097793679190) (Tr.node
    (-196540880503144654088050314) branch7485 .nil) (Tr.node (0) branch4929 branch9122)) (Tr.node
    (0) (Tr.node (-350140056022408963585434174) .nil .nil) (Tr.node (0) branch4441 branch8470))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `672949735449735449735449738`. -/
def branch9728 : Tr ℤ :=
  (Tr.node (672949735449735449735449738) (Tr.node (0) (Tr.node (-384615384615384615384615384)
    (Tr.node (218531468531468531468531468) branch8264 .nil) (Tr.node (0) branch6300 .nil))
    (Tr.node (0) (Tr.node (252016129032258064516129032) branch7285 .nil) (Tr.node (0) branch5318
    .nil))) (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node
    (-220458553791887125220458553) .nil .nil) (Tr.node (0) branch4938 .nil)) (Tr.node (0)
    (Tr.node (289351851851851851851851852) branch6174 .nil) (Tr.node (0) .nil branch8886))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9729 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-85851648351648351648351648) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9730 : Tr ℤ :=
  (Tr.node (0) (Tr.node (617825255102040816326530614) (Tr.node (-344352617079889807162534436)
    (Tr.node (-189393939393939393939393939) branch8077 .nil) (Tr.node (0) branch5856 .nil))
    (Tr.node (0) (Tr.node (-223214285714285714285714286) .nil .nil) (Tr.node (0) branch5116
    branch9114))) (Tr.node (0) (Tr.node (-387760857304004512126339538) (Tr.node
    (-309597523219814241486068111) .nil .nil) (Tr.node (0) branch5506 branch9729)) (Tr.node (0)
    (Tr.node (0) branch6696 .nil) (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9731 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-534469630410589820183916126) (Tr.node (398089171974522292993630573)
    (Tr.node (-276701715550636413945766463) branch8077 .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) branch6176 .nil) (Tr.node (0) branch4923 branch8416))) (Tr.node
    (0) (Tr.node (0) (Tr.node (211148648648648648648648649) branch7488 .nil) (Tr.node (0)
    branch5508 .nil)) (Tr.node (0) (Tr.node (344669117647058823529411764) branch6495 .nil)
    (Tr.node (0) .nil branch8474))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1885593201092453155650794801`. -/
def branch9732 : Tr ℤ :=
  (Tr.node (-1885593201092453155650794801) (Tr.node (-1430543079880501791024322913) (Tr.node (0)
    (Tr.node (986805845632600018564930847) branch9511 branch9719) (Tr.node (0) branch9319
    branch9721)) (Tr.node (0) (Tr.node (0) branch9722 branch9514) (Tr.node (0) branch9515
    branch9723))) (Tr.node (0) (Tr.node (1671471797430679232551084863) (Tr.node
    (1123841349405259179695269922) branch9519 branch9725) (Tr.node (0) branch9726 branch9727))
    (Tr.node (0) (Tr.node (-858310268703339989149449511) branch9728 branch9730) (Tr.node (0)
    branch9520 branch9731))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `546737213403880070546737215`. -/
def branch9733 : Tr ℤ :=
  (Tr.node (546737213403880070546737215) (Tr.node (-536151960784313725490196078) (Tr.node
    (-369458128078817733990147783) (Tr.node (0) branch7653 .nil) .nil) (Tr.node (0) (Tr.node
    (236742424242424242424242424) branch7491 .nil) (Tr.node (0) branch5511 branch9523))) (Tr.node
    (0) (Tr.node (365497076023391812865497076) (Tr.node (-217013888888888888888888888) branch7181
    .nil) (Tr.node (0) branch5903 .nil)) (Tr.node (0) (Tr.node (0) branch6907 .nil) (Tr.node (0)
    branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9734 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-75483091787439613526570048) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9735 : Tr ℤ :=
  (Tr.node (0) (Tr.node (578703703703703703703703705) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) branch8267 .nil) (Tr.node (0) branch6109 .nil)) (Tr.node (0)
    (Tr.node (-268048606147248034310221587) branch7108 .nil) (Tr.node (0) branch5120
    branch9326))) (Tr.node (0) (Tr.node (334062196307094266277939748) (Tr.node
    (226449275362318840579710144) branch7696 .nil) (Tr.node (0) branch5701 branch9734)) (Tr.node
    (0) (Tr.node (272925764192139737991266376) .nil .nil) (Tr.node (0) branch4730 branch8683))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9736 : Tr ℤ :=
  (Tr.node (0) (Tr.node (103519668737060041407867494) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9737 : Tr ℤ :=
  (Tr.node (0) (Tr.node (567920404876926616057050840) (Tr.node (-341130604288499025341130605)
    (Tr.node (0) branch8083 .nil) .nil) (Tr.node (0) (Tr.node (274122807017543859649122807)
    branch7112 .nil) (Tr.node (0) branch4560 branch9122))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) branch7699 .nil) (Tr.node (0) branch5508 branch9736)) (Tr.node
    (0) (Tr.node (-337533753375337533753375338) branch6703 .nil) (Tr.node (0) branch4524
    branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `734183351370851370851370855`. -/
def branch9738 : Tr ℤ :=
  (Tr.node (734183351370851370851370855) (Tr.node (574448529411764705882352942) (Tr.node
    (289351851851851851851851853) (Tr.node (137061403508771929824561403) branch6512 .nil)
    (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-262054507337526205450733753) .nil
    .nil) (Tr.node (0) branch5327 branch9331))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-296384113811499703615886188) branch6563 .nil) (Tr.node (0) branch5705 .nil)) (Tr.node (0)
    (Tr.node (0) branch6705 .nil) (Tr.node (0) branch4735 branch8689))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9739 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-519144336348637423906241113) (Tr.node (-361689814814814814814814815)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0)
    (Tr.node (239463601532567049808429119) branch7114 .nil) (Tr.node (0) .nil branch9125)))
    (Tr.node (0) (Tr.node (-428348909657320872274143303) (Tr.node (240384615384615384615384615)
    branch7496 .nil) (Tr.node (0) branch5515 .nil)) (Tr.node (0) (Tr.node
    (-279017857142857142857142857) branch6499 .nil) (Tr.node (0) branch4526 branch8480))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9740 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-106134578645722776480577372) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9741 : Tr ℤ :=
  (Tr.node (0) (Tr.node (576636904761904761904761906) (Tr.node (-334864140834290088021431305)
    (Tr.node (0) branch6504 .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node
    (-195312500000000000000000000) branch7116 .nil) (Tr.node (0) branch5127 branch9071)))
    (Tr.node (0) (Tr.node (-372628726287262872628726288) (Tr.node (292397660818713450292397660)
    branch7703 .nil) (Tr.node (0) .nil branch9740)) (Tr.node (0) (Tr.node
    (332446808510638297872340425) branch6707 .nil) (Tr.node (0) branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9742 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-289351851851851851851851852) (Tr.node
    (-255232261357835630423685553) branch8274 .nil) (Tr.node (0) branch6312 .nil)) (Tr.node (0)
    (Tr.node (236742424242424242424242424) branch7296 .nil) (Tr.node (0) .nil branch9334)))
    (Tr.node (0) (Tr.node (318287037037037037037037038) (Tr.node (-182748538011695906432748538)
    branch7900 .nil) (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node
    (-314861460957178841309823678) branch6176 .nil) (Tr.node (0) branch4739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9743 : Tr ℤ :=
  (Tr.node (0) (Tr.node (539434523809523809523809525) (Tr.node (-361420900454357703428335399)
    (Tr.node (238549618320610687022900763) branch8088 .nil) (Tr.node (0) branch5536 .nil))
    (Tr.node (0) (Tr.node (0) branch7119 .nil) (Tr.node (0) branch4929 branch9129))) (Tr.node (0)
    (Tr.node (481204710144927536231884058) (Tr.node (229779411764705882352941176) .nil .nil)
    (Tr.node (0) branch5518 branch9529)) (Tr.node (0) (Tr.node (0) branch6502 .nil) (Tr.node (0)
    branch4528 branch8485))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9744 : Tr ℤ :=
  (Tr.node (0) (Tr.node (80128205128205128205128205) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9745 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-464176496286588029707295764) (Tr.node (-338203463203463203463203463)
    .nil (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (266714082503556187766714082)
    branch7122 .nil) (Tr.node (0) branch5130 branch9132))) (Tr.node (0) (Tr.node
    (445156695156695156695156695) (Tr.node (0) branch7705 .nil) (Tr.node (0) branch5521
    branch9744)) (Tr.node (0) (Tr.node (312500000000000000000000000) branch6504 .nil) (Tr.node
    (0) branch4530 branch8693))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-764256319811875367430922988`. -/
def branch9746 : Tr ℤ :=
  (Tr.node (-764256319811875367430922988) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) branch8278 .nil) (Tr.node (0) branch6316 .nil))
    (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132
    .nil))) (Tr.node (0) (Tr.node (409915123456790123456790124) (Tr.node
    (276854928017718715393133997) branch7707 .nil) (Tr.node (0) branch5116 branch9227)) (Tr.node
    (0) (Tr.node (282379518072289156626506024) .nil .nil) (Tr.node (0) .nil branch8695))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9747 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-939105739705868629177418663) (Tr.node
    (1050885677736006683375104430) branch9733 branch9735) (Tr.node (0) branch9329 branch9121))
    (Tr.node (0) (Tr.node (-723510346166123540594200005) branch9526 branch9737) (Tr.node (0)
    branch9738 branch9739))) (Tr.node (0) (Tr.node (1897684911196150528470892953) (Tr.node
    (1108452197111344981019166485) branch9528 branch9741) (Tr.node (0) branch9742 branch9743))
    (Tr.node (0) (Tr.node (1299584225709299571611898926) branch9532 branch9745) (Tr.node (0)
    branch9746 branch9533))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9748 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-105685901500739801310505178) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9749 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-494722955145118733509234831) (Tr.node (301932367149758454106280194)
    (Tr.node (228102189781021897810218978) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (192901234567901234567901234) branch6530 .nil) (Tr.node (0) branch5135 branch9338))) (Tr.node
    (0) (Tr.node (0) (Tr.node (289351851851851851851851851) branch7710 .nil) (Tr.node (0)
    branch5711 branch9748)) (Tr.node (0) (Tr.node (-326939843068875326939843069) branch6713 .nil)
    (Tr.node (0) branch4744 branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9750 : Tr ℤ :=
  (Tr.node (0) (Tr.node (504734057365636313004734058) (Tr.node (-347222222222222222222222222)
    (Tr.node (-270124257158292814694759589) branch7676 .nil) (Tr.node (0) branch6121 .nil))
    (Tr.node (0) (Tr.node (-280059746079163554891710232) branch6337 .nil) (Tr.node (0) .nil
    branch9138))) (Tr.node (0) (Tr.node (444613821138211382113821139) (Tr.node
    (234962406015037593984962406) branch6176 .nil) (Tr.node (0) branch5528 .nil)) (Tr.node (0)
    (Tr.node (288018433179723502304147466) branch6512 .nil) (Tr.node (0) branch4536
    branch8699))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9751 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-106405618216641838689082783) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9752 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (317719680464778503994190270) (Tr.node
    (-165343915343915343915343915) branch8095 .nil) (Tr.node (0) branch6123 .nil)) (Tr.node (0)
    (Tr.node (-273522975929978118161925602) branch6934 .nil) (Tr.node (0) branch5139
    branch9140))) (Tr.node (0) (Tr.node (430440771349862258953168045) (Tr.node
    (-307314074984634296250768285) branch7713 .nil) (Tr.node (0) .nil branch9751)) (Tr.node (0)
    (Tr.node (336021505376344086021505376) .nil .nil) (Tr.node (0) branch4538 branch8701))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `896672771672771672771672775`. -/
def branch9753 : Tr ℤ :=
  (Tr.node (896672771672771672771672775) (Tr.node (-456204379562043795620437957) (Tr.node (0)
    (Tr.node (241545893719806763285024154) branch8284 .nil) (Tr.node (0) branch6322 .nil))
    (Tr.node (0) (Tr.node (246710526315789473684210526) branch6833 .nil) (Tr.node (0) branch5338
    branch9342))) (Tr.node (0) (Tr.node (325520833333333333333333333) (Tr.node (0) branch7715
    .nil) (Tr.node (0) branch4951 .nil)) (Tr.node (0) (Tr.node (-318066157760814249363867684)
    .nil .nil) (Tr.node (0) branch4749 branch8910))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9754 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-321502057613168724279835391) (Tr.node
    (-263296471827277514481305950) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (260416666666666666666666667) branch7130 .nil) (Tr.node (0) branch5142 branch9345)))
    (Tr.node (0) (Tr.node (-370220786214324178782983308) .nil (Tr.node (0) branch5717
    branch9375)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6718 .nil) (Tr.node
    (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `814060433201058201058201061`. -/
def branch9755 : Tr ℤ :=
  (Tr.node (814060433201058201058201061) (Tr.node (-439110070257611241217798596) (Tr.node
    (-310614128505502307419240327) (Tr.node (0) branch8288 .nil) (Tr.node (0) branch6325 .nil))
    (Tr.node (0) (Tr.node (258264462809917355371900826) branch7309 .nil) .nil)) (Tr.node (0)
    (Tr.node (372023809523809523809523809) (Tr.node (-292911540714704159343878148) branch7913
    .nil) (Tr.node (0) branch5719 .nil)) (Tr.node (0) (Tr.node (-313807531380753138075313808)
    branch6720 .nil) (Tr.node (0) .nil branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9756 : Tr ℤ :=
  (Tr.node (0) (Tr.node (691964285714285714285714287) (Tr.node (-359638306617344841759145088)
    (Tr.node (204248366013071895424836601) branch8099 .nil) (Tr.node (0) branch6128 .nil))
    (Tr.node (0) .nil (Tr.node (0) .nil branch8371))) (Tr.node (0) (Tr.node
    (-412912912912912912912912913) (Tr.node (-186011904761904761904761905) branch7509 .nil)
    (Tr.node (0) branch5536 branch8699)) (Tr.node (0) (Tr.node (0) branch6519 .nil) (Tr.node (0)
    branch4542 branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9757 : Tr ℤ :=
  (Tr.node (0) (Tr.node (88936321593738882959800782) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9758 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-458567112645662494605092794) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) branch8101 .nil) (Tr.node (0) branch5436 .nil))
    (Tr.node (0) (Tr.node (0) branch7132 .nil) (Tr.node (0) branch4817 branch9145))) (Tr.node (0)
    (Tr.node (-409915123456790123456790124) (Tr.node (-310366232153941651148355058) .nil .nil)
    (Tr.node (0) branch4724 branch9757)) (Tr.node (0) (Tr.node (0) branch5265 .nil) (Tr.node (0)
    branch4545 branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9759 : Tr ℤ :=
  (Tr.node (0) (Tr.node (96450617283950617283950617) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-667323284229759049902934797`. -/
def branch9760 : Tr ℤ :=
  (Tr.node (-667323284229759049902934797) (Tr.node (591856060606060606060606061) (Tr.node (0)
    (Tr.node (0) branch8290 .nil) (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node
    (-264270613107822410147991543) branch7312 .nil) (Tr.node (0) branch5146 branch9347)))
    (Tr.node (0) (Tr.node (-352022529441884280593958015) (Tr.node (280583613916947250280583613)
    branch7720 .nil) (Tr.node (0) branch5721 branch9759)) (Tr.node (0) (Tr.node (0) branch6722
    .nil) (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3333409509362581140259354986`. -/
def branch9761 : Tr ℤ :=
  (Tr.node (3333409509362581140259354986) (Tr.node (-1246374021230451575368674874) (Tr.node (0)
    (Tr.node (0) branch9535 branch9749) (Tr.node (0) branch9341 branch9750)) (Tr.node (0)
    (Tr.node (-793457795337494585614886371) branch9537 branch9752) (Tr.node (0) branch9753
    branch9538))) (Tr.node (0) (Tr.node (1651087094139969647841160914) (Tr.node
    (1006064653953908339873252159) branch9540 branch9754) (Tr.node (0) branch9755 branch9756))
    (Tr.node (0) (Tr.node (-796559934647088014377205098) branch9542 branch9758) (Tr.node (0)
    branch9760 branch9545))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9762 : Tr ℤ :=
  (Tr.node (0) (Tr.node (88183421516754850088183421) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9763 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-558035714285714285714285716) (Tr.node (353107344632768361581920904)
    (Tr.node (-186011904761904761904761904) branch5120 .nil) (Tr.node (0) branch6134 .nil))
    (Tr.node (0) (Tr.node (-268817204301075268817204301) .nil .nil) (Tr.node (0) branch5149
    branch9351))) (Tr.node (0) (Tr.node (405092592592592592592592593) (Tr.node
    (-302846759539672925499697153) branch7724 .nil) (Tr.node (0) branch5725 branch9762)) (Tr.node
    (0) (Tr.node (0) branch6726 .nil) (Tr.node (0) .nil branch8707))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1018931878306878306878306882`. -/
def branch9764 : Tr ℤ :=
  (Tr.node (-1018931878306878306878306882) (Tr.node (477430555555555555555555556) (Tr.node
    (329641350210970464135021097) (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0)
    branch6332 .nil)) (Tr.node (0) (Tr.node (-257025359835503769705277587) branch7316 .nil)
    (Tr.node (0) branch5346 branch8495))) (Tr.node (0) (Tr.node (-422093584177520501688374337)
    .nil (Tr.node (0) branch5727 .nil)) (Tr.node (0) (Tr.node (-234962406015037593984962406)
    branch6934 .nil) (Tr.node (0) branch4757 branch8829))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9765 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-447745469869363674673409189) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch8106 .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0)
    (Tr.node (0) branch6897 .nil) (Tr.node (0) branch5153 .nil))) (Tr.node (0) (Tr.node
    (363756613756613756613756614) (Tr.node (-212585034013605442176870748) branch7726 .nil)
    (Tr.node (0) branch5020 branch9122)) (Tr.node (0) (Tr.node (-338753387533875338753387534)
    .nil .nil) (Tr.node (0) branch4553 branch8709))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9766 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) branch8108 .nil)
    (Tr.node (0) branch5933 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0)
    branch4951 branch9154))) (Tr.node (0) (Tr.node (-431575643440050219711236662) (Tr.node
    (-241157556270096463022508039) branch6934 .nil) (Tr.node (0) .nil branch9550)) (Tr.node (0)
    (Tr.node (-297619047619047619047619047) branch6530 .nil) (Tr.node (0) branch4555
    branch8511))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9767 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-106224771616741024006798385) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9768 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-427565392354124748490945677) (Tr.node (-336409073433294886582083814)
    (Tr.node (250000000000000000000000000) branch8111 .nil) (Tr.node (0) branch6098 .nil))
    (Tr.node (0) (Tr.node (271739130434782608695652173) branch5760 .nil) .nil)) (Tr.node (0)
    (Tr.node (-388340643274853801169590644) (Tr.node (267094017094017094017094017) branch7730
    .nil) (Tr.node (0) branch5733 branch9767)) (Tr.node (0) (Tr.node
    (277777777777777777777777778) branch6732 .nil) (Tr.node (0) .nil branch8713))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9769 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-313283208020050125313283209) (Tr.node
    (191717791411042944785276073) branch8298 .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (216262975778546712802768166) branch6504 .nil) (Tr.node (0) branch5354 branch9358)))
    (Tr.node (0) (Tr.node (318287037037037037037037038) (Tr.node (284090909090909090909090909)
    branch4759 .nil) .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6734 .nil)
    (Tr.node (0) branch4762 branch8416))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9770 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-106951871657754010695187165) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9771 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-682043650793650793650793651) (Tr.node (-349301397205588822355289422)
    (Tr.node (0) branch8114 .nil) (Tr.node (0) branch6143 .nil)) (Tr.node (0) (Tr.node
    (-278396436525612472160356347) branch7142 .nil) (Tr.node (0) branch4675 branch9158)))
    (Tr.node (0) (Tr.node (363756613756613756613756614) (Tr.node (259605399792315680166147455)
    .nil .nil) (Tr.node (0) branch4966 branch9770)) (Tr.node (0) (Tr.node
    (343406593406593406593406593) branch6535 .nil) (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9772 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1701665095403376149385260525) (Tr.node (-1067956781226528104606210913)
    (Tr.node (-756874069231048636082961029) branch9547 branch9763) (Tr.node (0) branch9764
    branch9548)) (Tr.node (0) (Tr.node (-1665143872060904224646914711) branch9354 branch9765)
    (Tr.node (0) branch9549 branch9766))) (Tr.node (0) (Tr.node (1856118583383040678747770921)
    (Tr.node (-659194090214823867136466823) branch9553 branch9768) (Tr.node (0) branch9769
    branch9556)) (Tr.node (0) (Tr.node (1397670713708302343077135850) branch9361 branch9771)
    (Tr.node (0) branch9362 branch9558))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9773 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-65928270042194092827004219) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9774 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-492125984251968503937007876) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) (Tr.node (0) branch6147 .nil)) (Tr.node
    (0) (Tr.node (0) branch7329 .nil) (Tr.node (0) branch5157 branch9364))) (Tr.node (0) (Tr.node
    (337009803921568627450980393) (Tr.node (0) branch7736 .nil) (Tr.node (0) branch4878
    branch9773)) (Tr.node (0) (Tr.node (-326370757180156657963446475) branch6741 .nil) (Tr.node
    (0) branch4642 branch8718))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9775 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-107089312486613835939173270) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9776 : Tr ℤ :=
  (Tr.node (0) (Tr.node (652796495956873315363881403) (Tr.node (-351829513470044229995979092)
    (Tr.node (148809523809523809523809523) branch7962 .nil) (Tr.node (0) branch5169 .nil))
    (Tr.node (0) (Tr.node (244140625000000000000000000) .nil .nil) (Tr.node (0) branch5159
    .nil))) (Tr.node (0) (Tr.node (452898550724637681159420291) (Tr.node
    (300480769230769230769230769) branch7531 .nil) (Tr.node (0) branch5552 branch9775)) (Tr.node
    (0) (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4564 branch8720))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9777 : Tr ℤ :=
  (Tr.node (0) (Tr.node (401549508692365835222978083) (Tr.node (-338753387533875338753387534)
    (Tr.node (-265251989389920424403183023) .nil .nil) (Tr.node (0) branch6151 .nil)) (Tr.node
    (0) (Tr.node (0) branch7147 .nil) (Tr.node (0) branch5162 branch9163))) (Tr.node (0) (Tr.node
    (-395275297619047619047619048) (Tr.node (-306936771025168815224063842) .nil .nil) (Tr.node
    (0) branch5741 branch8498)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6744
    .nil) (Tr.node (0) branch4566 branch8722))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9778 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-105999576001695993216027135) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9779 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-332573166096541239072595971) (Tr.node
    (-171703296703296703296703296) branch7962 .nil) (Tr.node (0) branch6153 .nil)) (Tr.node (0)
    (Tr.node (-269978401727861771058315335) branch6833 .nil) (Tr.node (0) .nil branch8816)))
    (Tr.node (0) (Tr.node (344094094094094094094094095) (Tr.node (-248015873015873015873015873)
    branch6998 .nil) (Tr.node (0) .nil branch9778)) (Tr.node (0) (Tr.node
    (-274122807017543859649122807) branch6748 .nil) (Tr.node (0) branch4589 branch8724))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1067157186948853615520282190`. -/
def branch9780 : Tr ℤ :=
  (Tr.node (-1067157186948853615520282190) (Tr.node (-437062937062937062937062938) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node
    (0) (Tr.node (-186011904761904761904761905) branch7338 .nil) (Tr.node (0) branch4885
    branch9371))) (Tr.node (0) (Tr.node (0) (Tr.node (-204248366013071895424836601) branch7077
    .nil) (Tr.node (0) branch5746 .nil)) (Tr.node (0) (Tr.node (-313283208020050125313283208)
    .nil .nil) (Tr.node (0) branch4776 branch8941))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9781 : Tr ℤ :=
  (Tr.node (0) (Tr.node (89509488005728607232366630) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9782 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-573485208036703053314348997) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) branch7172 .nil) (Tr.node (0) branch6156 .nil)) (Tr.node (0)
    (Tr.node (282805429864253393665158371) branch5760 .nil) (Tr.node (0) branch4597 .nil)))
    (Tr.node (0) (Tr.node (-482253086419753086419753086) (Tr.node (227272727272727272727272728)
    branch6504 .nil) (Tr.node (0) branch5557 branch9781)) (Tr.node (0) (Tr.node
    (-350795135640785781103835360) branch5648 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-559185056136275648470770425`. -/
def branch9783 : Tr ℤ :=
  (Tr.node (-559185056136275648470770425) (Tr.node (574945887445887445887445888) (Tr.node
    (320512820512820512820512821) (Tr.node (0) branch8311 .nil) (Tr.node (0) branch6049 .nil))
    (Tr.node (0) (Tr.node (-252525252525252525252525252) .nil .nil) (Tr.node (0) branch5367
    branch9565))) (Tr.node (0) (Tr.node (-406787540678754067875406788) (Tr.node (0) branch7939
    .nil) (Tr.node (0) branch5705 .nil)) (Tr.node (0) (Tr.node (0) branch6957 .nil) (Tr.node (0)
    branch4971 branch8943))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9784 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-105285323225942303642872183) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-657857705730046155578070475`. -/
def branch9785 : Tr ℤ :=
  (Tr.node (-657857705730046155578070475) (Tr.node (432027649769585253456221200) (Tr.node
    (303819444444444444444444445) (Tr.node (215331610680447889750215331) branch6547 .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) branch7341 .nil) (Tr.node (0) branch5164
    branch9375))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) branch7581
    .nil) (Tr.node (0) branch5288 branch9784)) (Tr.node (0) (Tr.node
    (301932367149758454106280193) .nil .nil) (Tr.node (0) branch4779 branch8728))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9786 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2099891069327678413038290055) (Tr.node (0) (Tr.node
    (1000843502605720650833432791) branch9561 branch9774) (Tr.node (0) branch8934 branch9776))
    (Tr.node (0) (Tr.node (1205665679349889876205665681) branch9562 branch9777) (Tr.node (0)
    branch9368 branch9563))) (Tr.node (0) (Tr.node (-1039381277550576113238303190) (Tr.node
    (998126679150527834738361057) branch9564 branch9779) (Tr.node (0) branch9780 branch9782))
    (Tr.node (0) (Tr.node (0) branch9783 branch9170) (Tr.node (0) branch9785 branch9569))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9787 : Tr ℤ :=
  (Tr.node (0) (Tr.node (601851851851851851851851854) (Tr.node (313620071684587813620071685)
    (Tr.node (239463601532567049808429118) branch8315 .nil) (Tr.node (0) branch5891 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch5167 .nil))) (Tr.node (0) (Tr.node
    (421626984126984126984126985) (Tr.node (251762336354481369587109768) branch7749 .nil)
    (Tr.node (0) branch5752 branch9221)) (Tr.node (0) (Tr.node (-328659070990359333917616126)
    branch5695 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9788 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (268075980392156862745098039) (Tr.node
    (-157828282828282828282828282) branch6934 .nil) (Tr.node (0) branch6352 .nil)) (Tr.node (0)
    (Tr.node (244140625000000000000000000) branch7345 .nil) (Tr.node (0) branch5372 .nil)))
    (Tr.node (0) (Tr.node (449640287769784172661870504) (Tr.node (-291205591147350029120559114)
    branch7943 .nil) .nil) (Tr.node (0) (Tr.node (-281531531531531531531531531) branch6962 .nil)
    (Tr.node (0) branch4782 branch8949))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9789 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-558637694560024657112035755) (Tr.node (380170316301703163017031630)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch6163 .nil)) (Tr.node
    (0) (Tr.node (-212585034013605442176870748) branch7155 .nil) (Tr.node (0) branch5169
    branch9176))) (Tr.node (0) (Tr.node (-405604719764011799410029500) (Tr.node (0) branch7544
    .nil) (Tr.node (0) .nil branch8995)) (Tr.node (0) (Tr.node (-348189415041782729805013928)
    branch6555 .nil) (Tr.node (0) branch4580 branch8535))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9790 : Tr ℤ :=
  (Tr.node (0) (Tr.node (88746893858714944976925807) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9791 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606986215538847117794486216) (Tr.node (-325520833333333333333333333)
    (Tr.node (0) branch4764 .nil) (Tr.node (0) branch6166 .nil)) (Tr.node (0) (Tr.node
    (-274725274725274725274725275) .nil .nil) (Tr.node (0) branch5171 branch9178))) (Tr.node (0)
    (Tr.node (-383863763260748185371300949) (Tr.node (269396551724137931034482758) branch5760
    .nil) (Tr.node (0) branch4914 branch9790)) (Tr.node (0) (Tr.node
    (337837837837837837837837837) branch5157 .nil) (Tr.node (0) branch4582 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9792 : Tr ℤ :=
  (Tr.node (0) (Tr.node (647941468253968253968253970) (Tr.node (347222222222222222222222223)
    (Tr.node (0) branch6900 .nil) (Tr.node (0) branch5961 .nil)) (Tr.node (0) (Tr.node (0)
    branch6967 .nil) (Tr.node (0) branch4979 branch9181))) (Tr.node (0) (Tr.node
    (-506365740740740740740740741) (Tr.node (220070422535211267605633803) .nil .nil) (Tr.node (0)
    branch5565 branch9576)) (Tr.node (0) (Tr.node (-358851674641148325358851675) branch6557 .nil)
    (Tr.node (0) branch4584 branch8540))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9793 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-76781326781326781326781326) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9794 : Tr ℤ :=
  (Tr.node (0) (Tr.node (395275297619047619047619050) (Tr.node (0) (Tr.node
    (219876868953386103781882145) branch7676 .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) branch7158 .nil) (Tr.node (0) branch5175 branch9381)))
    (Tr.node (0) (Tr.node (0) (Tr.node (228937728937728937728937728) branch7757 .nil) (Tr.node
    (0) branch5195 branch9793)) (Tr.node (0) (Tr.node (307881773399014778325123153) .nil .nil)
    (Tr.node (0) branch4586 branch8735))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `841187169312169312169312173`. -/
def branch9795 : Tr ℤ :=
  (Tr.node (841187169312169312169312173) (Tr.node (0) (Tr.node (334224598930481283422459893)
    (Tr.node (-202922077922077922077922077) branch8321 .nil) (Tr.node (0) branch6358 .nil))
    (Tr.node (0) (Tr.node (0) branch6176 .nil) (Tr.node (0) branch5378 branch9383))) (Tr.node (0)
    (Tr.node (-351355820105820105820105821) (Tr.node (277777777777777777777777777) .nil .nil)
    (Tr.node (0) branch5757 .nil)) (Tr.node (0) (Tr.node (-315391084945332211942809084)
    branch6759 .nil) (Tr.node (0) .nil branch8955))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9796 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-362318840579710144927536232) (Tr.node
    (-192901234567901234567901234) branch8132 .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (-284738041002277904328018223) branch7161 .nil) (Tr.node (0) branch4573
    branch8874))) (Tr.node (0) (Tr.node (-417425622343655130540376443) (Tr.node
    (-182748538011695906432748538) branch6962 .nil) (Tr.node (0) .nil branch9581)) (Tr.node (0)
    (Tr.node (-306372549019607843137254901) branch6560 .nil) (Tr.node (0) branch4589
    branch8544))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9797 : Tr ℤ :=
  (Tr.node (0) (Tr.node (537367724867724867724867725) (Tr.node (303819444444444444444444445)
    (Tr.node (0) branch8134 .nil) .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    branch7163 .nil) (Tr.node (0) branch5178 branch9185))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-311526479750778816199376947) branch7760 .nil) (Tr.node (0) branch5568 branch9531)) (Tr.node
    (0) (Tr.node (-260416666666666666666666667) branch6213 .nil) (Tr.node (0) branch4528
    branch8737))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `958382324123064863805604550`. -/
def branch9798 : Tr ℤ :=
  (Tr.node (958382324123064863805604550) (Tr.node (-616776315789473684210526317) (Tr.node
    (-323714391416944136145024047) (Tr.node (194704049844236760124610591) branch7676 .nil)
    (Tr.node (0) branch6170 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4703 branch9387)))
    (Tr.node (0) (Tr.node (-355297157622739018087855298) (Tr.node (289351851851851851851851851)
    branch7762 .nil) (Tr.node (0) branch5760 branch9040)) (Tr.node (0) (Tr.node (0) branch6159
    .nil) (Tr.node (0) .nil branch8739))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9799 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1558087927556419887794273834) (Tr.node (-2139626276688850551162878481)
    (Tr.node (-845686152703696563345686155) branch9572 branch9787) (Tr.node (0) branch9788
    branch9789)) (Tr.node (0) (Tr.node (0) branch9574 branch9791) (Tr.node (0) branch9575
    branch9792))) (Tr.node (0) (Tr.node (-1258299386469372630220670627) (Tr.node
    (988651790461000987316776797) branch9579 branch9794) (Tr.node (0) branch9795 branch9796))
    (Tr.node (0) (Tr.node (-921011133446018819670753320) branch9386 branch9797) (Tr.node (0)
    branch9798 branch9189))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `633129409171075837742504412`. -/
def branch9800 : Tr ℤ :=
  (Tr.node (633129409171075837742504412) (Tr.node (-453795379537953795379537955) (Tr.node
    (347222222222222222222222222) (Tr.node (-192901234567901234567901234) branch7768 .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) branch5903 .nil) (Tr.node (0) branch5572
    branch9584))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) branch7954
    .nil) (Tr.node (0) branch5970 .nil)) (Tr.node (0) (Tr.node (245098039215686274509803922)
    branch6975 .nil) (Tr.node (0) branch4987 branch8961))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9801 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (330687830687830687830687832) (Tr.node
    (-270416441319632233639805300) branch8138 .nil) (Tr.node (0) branch6176 .nil)) (Tr.node (0)
    (Tr.node (0) branch7167 .nil) (Tr.node (0) branch5184 branch9193))) (Tr.node (0) (Tr.node
    (466008771929824561403508772) .nil (Tr.node (0) branch5575 branch8834)) (Tr.node (0) (Tr.node
    (-346901017576318223866790010) branch6567 .nil) (Tr.node (0) branch4597 branch8744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9802 : Tr ℤ :=
  (Tr.node (0) (Tr.node (496031746031746031746031748) (Tr.node (364219114219114219114219115)
    (Tr.node (-265816055289739500265816055) .nil .nil) (Tr.node (0) branch6178 .nil)) (Tr.node
    (0) (Tr.node (-217013888888888888888888889) branch7169 .nil) (Tr.node (0) branch5120
    branch8629))) (Tr.node (0) (Tr.node (-381308929561841375485302276) (Tr.node (0) branch7768
    .nil) (Tr.node (0) branch5577 branch9227)) (Tr.node (0) .nil (Tr.node (0) branch4599
    branch8746))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `778716504522956135859361669`. -/
def branch9803 : Tr ℤ :=
  (Tr.node (778716504522956135859361669) (Tr.node (426136363636363636363636365) (Tr.node
    (276199494949494949494949495) (Tr.node (-257069408740359897172236503) branch8329 .nil)
    (Tr.node (0) branch6367 .nil)) (Tr.node (0) (Tr.node (-217013888888888888888888888)
    branch7356 .nil) .nil)) (Tr.node (0) (Tr.node (398836336336336336336336338) (Tr.node
    (270562770562770562770562770) branch6788 .nil) .nil) (Tr.node (0) (Tr.node
    (294348508634222919937205652) branch6769 .nil) (Tr.node (0) .nil branch8748))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9804 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737158289241622574955908291) (Tr.node (393081761006289308176100629)
    (Tr.node (-179597701149425287356321839) branch6367 .nil) (Tr.node (0) branch4878 .nil))
    (Tr.node (0) (Tr.node (-287356321839080459770114943) .nil .nil) (Tr.node (0) branch4990
    branch9197))) (Tr.node (0) (Tr.node (402046783625730994152046785) (Tr.node
    (-240230621396540679051889814) branch6499 .nil) (Tr.node (0) branch5580 branch9589)) (Tr.node
    (0) (Tr.node (0) branch6569 .nil) (Tr.node (0) branch4601 branch8556))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9805 : Tr ℤ :=
  (Tr.node (0) (Tr.node (515109890109890109890109891) (Tr.node (357142857142857142857142857)
    (Tr.node (-263574064312071692145492883) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch7172 .nil) (Tr.node (0) branch5190 branch9396)))
    (Tr.node (0) (Tr.node (0) (Tr.node (286368843069873997709049255) branch7772 .nil) .nil)
    (Tr.node (0) (Tr.node (318336162988115449915110357) branch6771 .nil) (Tr.node (0) branch4764
    branch8750))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-678301399455245609091762940`. -/
def branch9806 : Tr ℤ :=
  (Tr.node (-678301399455245609091762940) (Tr.node (550176056338028169014084508) (Tr.node
    (-311277125578086090359302740) (Tr.node (191131498470948012232415902) branch8333 .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-258799171842650103519668737) .nil
    .nil) (Tr.node (0) branch4584 branch9398))) (Tr.node (0) (Tr.node
    (-428291727851199216837983358) (Tr.node (256147540983606557377049180) branch6833 .nil)
    (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node (0) branch6773 .nil) (Tr.node (0)
    branch4538 branch8967))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9807 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-182748538011695906432748538) .nil .nil)
    (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node (230627306273062730627306273) branch7178
    .nil) (Tr.node (0) .nil branch9201))) (Tr.node (0) (Tr.node (434027777777777777777777779)
    (Tr.node (-310752019888129272840273461) branch5903 .nil) (Tr.node (0) .nil branch8744))
    (Tr.node (0) (Tr.node (-315656565656565656565656565) branch6063 .nil) (Tr.node (0) branch4606
    branch8753))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9808 : Tr ℤ :=
  (Tr.node (0) (Tr.node (79013906447534766118836915) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1201326884920634920634920639`. -/
def branch9809 : Tr ℤ :=
  (Tr.node (-1201326884920634920634920639) (Tr.node (571378340365682137834036570) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) branch8338 .nil) (Tr.node (0) branch6375 .nil))
    (Tr.node (0) (Tr.node (-264643613267466478475652788) .nil .nil) (Tr.node (0) branch5192
    branch9176))) (Tr.node (0) (Tr.node (-353107344632768361581920904) (Tr.node
    (-186011904761904761904761904) branch7776 .nil) (Tr.node (0) branch5770 branch9808)) (Tr.node
    (0) (Tr.node (294811320754716981132075471) .nil .nil) (Tr.node (0) branch4798 branch8755))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2453207234858449529074275759`. -/
def branch9810 : Tr ℤ :=
  (Tr.node (-2453207234858449529074275759) (Tr.node (0) (Tr.node (-751833673465376812429153163)
    (Tr.node (-817729585672169404226820497) branch9800 branch9391) (Tr.node (0) branch9393
    branch9801)) (Tr.node (0) (Tr.node (1043311535361973958465186541) branch9587 branch9802)
    (Tr.node (0) branch9803 branch9804))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1099390679982785245943140683) branch9591 branch9805) (Tr.node (0) branch9806 branch9200))
    (Tr.node (0) (Tr.node (1350528340600968407042732646) branch9593 branch9807) (Tr.node (0)
    branch9809 branch9594))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-647643709084387050488745407`. -/
def branch9811 : Tr ℤ :=
  (Tr.node (-647643709084387050488745407) (Tr.node (598659003831417624521072798) (Tr.node
    (-308641975308641975308641976) (Tr.node (244140625000000000000000000) branch8342 .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) branch7364 .nil) (Tr.node (0) .nil
    branch9404))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch6949 .nil) (Tr.node (0) branch5775
    .nil)) (Tr.node (0) (Tr.node (0) branch5958 .nil) (Tr.node (0) branch4803 branch8973))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9812 : Tr ℤ :=
  (Tr.node (0) (Tr.node (105042016806722689075630252) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9813 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-706845238095238095238095239) (Tr.node (337577160493827160493827161)
    (Tr.node (0) branch7335 .nil) (Tr.node (0) branch5375 .nil)) (Tr.node (0) (Tr.node
    (-282167042889390519187358916) branch7184 .nil) (Tr.node (0) branch5195 branch9205)))
    (Tr.node (0) (Tr.node (381944444444444444444444446) (Tr.node (-315457413249211356466876971)
    branch7565 .nil) (Tr.node (0) branch5020 branch9812)) (Tr.node (0) (Tr.node
    (248015873015873015873015873) .nil .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9814 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-106632544252505864789933887) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9815 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-450402713013988978380669778) (Tr.node (-343541421279937180997251669)
    (Tr.node (-192901234567901234567901234) branch8146 .nil) (Tr.node (0) branch6190 .nil))
    (Tr.node (0) (Tr.node (275330396475770925110132158) branch7186 .nil) (Tr.node (0) branch4501
    .nil))) (Tr.node (0) (Tr.node (-455729166666666666666666667) (Tr.node
    (298685782556750298685782556) branch7783 .nil) (Tr.node (0) branch5593 branch9814)) (Tr.node
    (0) (Tr.node (0) branch6782 .nil) (Tr.node (0) .nil branch8760))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-602072310405643738977072312`. -/
def branch9816 : Tr ℤ :=
  (Tr.node (-602072310405643738977072312) (Tr.node (0) (Tr.node (314070351758793969849246231)
    (Tr.node (239234449760765550239234449) branch8055 .nil) (Tr.node (0) branch6383 .nil))
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5395
    .nil))) (Tr.node (0) (Tr.node (423441734417344173441734417) (Tr.node
    (248015873015873015873015873) branch7972 .nil) (Tr.node (0) branch5988 .nil)) (Tr.node (0)
    (Tr.node (274122807017543859649122807) branch6993 .nil) (Tr.node (0) .nil branch8978))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `863462669018224573780129339`. -/
def branch9817 : Tr ℤ :=
  (Tr.node (863462669018224573780129339) (Tr.node (0) (Tr.node (336021505376344086021505376)
    (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch6386 .nil)) (Tr.node
    (0) (Tr.node (250668449197860962566844920) branch7370 .nil) (Tr.node (0) branch5095 .nil)))
    (Tr.node (0) (Tr.node (385802469135802469135802470) (Tr.node (0) branch7789 .nil) (Tr.node
    (0) branch5779 .nil)) (Tr.node (0) (Tr.node (300480769230769230769230769) branch6788 .nil)
    (Tr.node (0) branch4808 branch8981))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9818 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-597297742626462349645740650) (Tr.node (-364128173116937161880982106)
    (Tr.node (264550264550264550264550264) branch8151 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch5436 .nil) (Tr.node (0) branch5003 branch8779))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-239005736137667304015296367) branch7571 .nil) (Tr.node (0) branch5598 branch9604)) (Tr.node
    (0) (Tr.node (-354777672658467360454115421) branch6580 .nil) (Tr.node (0) branch4616
    branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9819 : Tr ℤ :=
  (Tr.node (0) (Tr.node (57870370370370370370370370) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9820 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-472852692478860703159768584) (Tr.node (0) (Tr.node
    (260416666666666666666666666) branch7925 .nil) (Tr.node (0) branch6194 .nil)) (Tr.node (0)
    (Tr.node (-278810408921933085501858736) branch5760 .nil) (Tr.node (0) branch5202 .nil)))
    (Tr.node (0) (Tr.node (-397169266320046216060080878) (Tr.node (-212585034013605442176870748)
    branch7573 .nil) (Tr.node (0) branch5395 branch9819)) (Tr.node (0) (Tr.node
    (300480769230769230769230769) .nil .nil) (Tr.node (0) .nil branch8766))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9821 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-105552037154317078319611568) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-799803125384520733357942663`. -/
def branch9822 : Tr ℤ :=
  (Tr.node (-799803125384520733357942663) (Tr.node (-487012987012987012987012988) (Tr.node
    (296409214092140921409214092) (Tr.node (248015873015873015873015873) branch8353 .nil)
    (Tr.node (0) branch6196 .nil)) (Tr.node (0) (Tr.node (0) branch7375 .nil) (Tr.node (0)
    branch4878 branch9409))) (Tr.node (0) (Tr.node (-420026881720430107526881720) (Tr.node
    (-300300300300300300300300300) .nil .nil) (Tr.node (0) branch5297 branch9821)) (Tr.node (0)
    (Tr.node (270562770562770562770562770) branch6791 .nil) (Tr.node (0) branch4813
    branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9823 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2560456002761403630120650777) (Tr.node (-1196580867535093877583335169)
    (Tr.node (0) branch9596 branch9403) (Tr.node (0) branch9811 branch9813)) (Tr.node (0)
    (Tr.node (1303106019731567977182012272) branch9598 branch9815) (Tr.node (0) branch9599
    branch9601))) (Tr.node (0) (Tr.node (2056918478577545060859431864) (Tr.node
    (-672785720940902709757837271) branch9816 branch9602) (Tr.node (0) branch9817 branch9818))
    (Tr.node (0) (Tr.node (1272793797316605166400432560) branch9408 branch9820) (Tr.node (0)
    branch9822 branch9607))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1578627081476347962250047838`. -/
def branch9824 : Tr ℤ :=
  (Tr.node (1578627081476347962250047838) (Tr.node (-4523384646344984302663867634) (Tr.node
    (-3391127240718670653541858525) (Tr.node (3837084762422485232987596828) branch9622
    branch9634) (Tr.node (0) branch9649 branch9661)) (Tr.node (0) (Tr.node
    (-2492856221342909426015124803) branch9679 branch9693) (Tr.node (0) branch9706 branch9717)))
    (Tr.node (0) (Tr.node (-3498822667612026939829483703) (Tr.node
    (-2488992720041611942582971229) branch9732 branch9747) (Tr.node (0) branch9761 branch9772))
    (Tr.node (0) (Tr.node (0) branch9786 branch9799) (Tr.node (0) branch9810 branch9823))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-597046544312169312169312173`. -/
def branch9825 : Tr ℤ :=
  (Tr.node (-597046544312169312169312173) (Tr.node (578703703703703703703703704) (Tr.node
    (285947712418300653594771243) (Tr.node (-252016129032258064516129032) branch8156 .nil)
    (Tr.node (0) branch6200 .nil)) (Tr.node (0) (Tr.node (0) branch6028 .nil) (Tr.node (0)
    branch4413 branch9218))) (Tr.node (0) (Tr.node (-382965686274509803921568627) (Tr.node
    (240847784200385356454720616) .nil .nil) (Tr.node (0) branch5786 branch9421)) (Tr.node (0)
    (Tr.node (-248015873015873015873015873) branch6402 .nil) (Tr.node (0) branch4623 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9826 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-350560897435897435897435898) (Tr.node
    (201938610662358642972536348) branch7980 .nil) (Tr.node (0) branch4895 .nil)) (Tr.node (0)
    (Tr.node (-279017857142857142857142857) branch6470 .nil) (Tr.node (0) branch5010
    branch8987))) (Tr.node (0) (Tr.node (-397858796296296296296296298) (Tr.node
    (204694323144104803493449782) branch7382 .nil) (Tr.node (0) .nil branch9611)) (Tr.node (0)
    (Tr.node (0) branch6394 .nil) (Tr.node (0) branch4406 branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9827 : Tr ℤ :=
  (Tr.node (0) (Tr.node (77591558038485412787088764) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `746693121693121693121693124`. -/
def branch9828 : Tr ℤ :=
  (Tr.node (746693121693121693121693124) (Tr.node (528381642512077294685990339) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) (Tr.node (0)
    branch5362 .nil)) (Tr.node (0) (Tr.node (239158163265306122448979592) branch5325 .nil)
    (Tr.node (0) branch5209 branch9414))) (Tr.node (0) (Tr.node (-396286231884057971014492754)
    (Tr.node (0) branch7797 .nil) (Tr.node (0) branch5640 branch9827)) (Tr.node (0) (Tr.node
    (250000000000000000000000000) .nil .nil) (Tr.node (0) branch4642 branch8631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868331128747795414462081131`. -/
def branch9829 : Tr ℤ :=
  (Tr.node (868331128747795414462081131) (Tr.node (562050359712230215827338132) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) branch8159 .nil)
    (Tr.node (0) branch6203 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) .nil
    .nil) (Tr.node (0) branch5212 branch9221))) (Tr.node (0) (Tr.node
    (318287037037037037037037038) (Tr.node (-294811320754716981132075471) branch4966 .nil)
    (Tr.node (0) .nil branch8818)) (Tr.node (0) (Tr.node (0) branch6569 .nil) (Tr.node (0)
    branch4626 branch8774))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-499338624338624338624338627`. -/
def branch9830 : Tr ℤ :=
  (Tr.node (-499338624338624338624338627) (Tr.node (-462029569892473118279569893) (Tr.node
    (-279017857142857142857142857) (Tr.node (231481481481481481481481481) branch6547 .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) branch6622 .nil) (Tr.node (0) branch5214
    branch9418))) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) branch7800
    .nil) (Tr.node (0) branch5244 branch9536)) (Tr.node (0) (Tr.node (0) branch5449 .nil)
    (Tr.node (0) .nil branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9831 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-567825814536340852130325815) (Tr.node (311609686609686609686609687)
    (Tr.node (251509054325955734406438631) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (0) branch7008 .nil) (Tr.node (0) branch5018 branch8995))) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0)
    branch5338 branch9618)) (Tr.node (0) (Tr.node (-349813432835820895522388060) branch5856 .nil)
    (Tr.node (0) branch4413 branch8362))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9832 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-103820598006644518272425249) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `702908478206097253716301338`. -/
def branch9833 : Tr ℤ :=
  (Tr.node (702908478206097253716301338) (Tr.node (0) (Tr.node (-384221311475409836065573770)
    (Tr.node (-177556818181818181818181818) branch8166 .nil) (Tr.node (0) branch4528 .nil))
    (Tr.node (0) (Tr.node (0) branch7196 .nil) (Tr.node (0) branch5216 branch9421))) (Tr.node (0)
    (Tr.node (-405092592592592592592592593) (Tr.node (262054507337526205450733752) branch5501
    .nil) (Tr.node (0) .nil branch9832)) (Tr.node (0) (Tr.node (304136253041362530413625304)
    branch6800 .nil) (Tr.node (0) branch4820 branch8779))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `831148431594860166288737719`. -/
def branch9834 : Tr ℤ :=
  (Tr.node (831148431594860166288737719) (Tr.node (434027777777777777777777780) (Tr.node
    (-319809941520467836257309942) (Tr.node (0) branch6499 .nil) (Tr.node (0) branch6209 .nil))
    (Tr.node (0) (Tr.node (-241312741312741312741312741) branch6217 .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (-368923611111111111111111112) (Tr.node
    (-297619047619047619047619047) branch7586 .nil) (Tr.node (0) branch5611 branch8872)) (Tr.node
    (0) (Tr.node (267094017094017094017094017) branch6597 .nil) (Tr.node (0) .nil branch8457))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1705530703755909720247039459`. -/
def branch9835 : Tr ℤ :=
  (Tr.node (-1705530703755909720247039459) (Tr.node (0) (Tr.node (-778883859477720271188762154)
    (Tr.node (-1244611818899099600853986823) branch9413 branch9610) (Tr.node (0) branch9825
    branch9826)) (Tr.node (0) (Tr.node (-679793905534037112984481410) branch9828 branch9613)
    (Tr.node (0) branch9829 branch8992))) (Tr.node (0) (Tr.node (1629477875813183068513044313)
    (Tr.node (-675686442838698477796222160) branch9830 branch9616) (Tr.node (0) branch9617
    branch9831)) (Tr.node (0) (Tr.node (1157437393377546178904413207) branch9833 branch8999)
    (Tr.node (0) branch9834 branch9621))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-623005089717046238785369225`. -/
def branch9836 : Tr ℤ :=
  (Tr.node (-623005089717046238785369225) (Tr.node (531462585034013605442176872) (Tr.node
    (279374201787994891443167306) (Tr.node (0) branch8171 .nil) (Tr.node (0) branch6213 .nil))
    (Tr.node (0) (Tr.node (-256147540983606557377049181) branch7202 .nil) (Tr.node (0) .nil
    branch9229))) (Tr.node (0) (Tr.node (385802469135802469135802470) (Tr.node
    (274725274725274725274725274) branch7253 .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0)
    (Tr.node (217013888888888888888888888) branch6049 .nil) (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9837 : Tr ℤ :=
  (Tr.node (0) (Tr.node (94912680334092634776006074) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-627158656672545561434450325`. -/
def branch9838 : Tr ℤ :=
  (Tr.node (-627158656672545561434450325) (Tr.node (454695767195767195767195768) (Tr.node
    (332446808510638297872340425) (Tr.node (-187687687687687687687687687) branch5209 .nil)
    (Tr.node (0) branch5869 .nil)) (Tr.node (0) (Tr.node (250501002004008016032064128) branch7204
    .nil) (Tr.node (0) branch4448 .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496)
    (Tr.node (274122807017543859649122807) branch7018 .nil) (Tr.node (0) branch5799 branch9837))
    (Tr.node (0) (Tr.node (290247678018575851393188855) .nil .nil) (Tr.node (0) .nil
    branch8783))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `837661453470276999688764400`. -/
def branch9839 : Tr ℤ :=
  (Tr.node (837661453470276999688764400) (Tr.node (550474254742547425474254743) (Tr.node
    (339305103148751357220412595) .nil (Tr.node (0) branch6217 .nil)) (Tr.node (0) (Tr.node
    (228658536585365853658536585) branch7206 .nil) (Tr.node (0) branch5221 branch9233))) (Tr.node
    (0) (Tr.node (-345130522088353413654618475) (Tr.node (0) branch7167 .nil) (Tr.node (0)
    branch4867 branch8995)) (Tr.node (0) (Tr.node (-318877551020408163265306122) branch6604 .nil)
    (Tr.node (0) branch4478 branch8592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9840 : Tr ℤ :=
  (Tr.node (0) (Tr.node (586219336219336219336219338) (Tr.node (-368265993265993265993265994)
    (Tr.node (-275330396475770925110132158) branch5607 .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7014 .nil) (Tr.node (0) .nil branch9009))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-240384615384615384615384615) branch7395 .nil) (Tr.node (0) branch5420
    branch9430)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch5682 .nil) (Tr.node
    (0) branch4425 branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9841 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-103305785123966942148760330) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-516557197591680350301039957`. -/
def branch9842 : Tr ℤ :=
  (Tr.node (-516557197591680350301039957) (Tr.node (0) (Tr.node (-375000000000000000000000000)
    (Tr.node (-173611111111111111111111111) branch5120 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5223
    branch9178))) (Tr.node (0) (Tr.node (-392025089605734767025089606) (Tr.node
    (-204248366013071895424836601) branch7811 .nil) (Tr.node (0) branch5801 branch9841)) (Tr.node
    (0) (Tr.node (0) branch6810 .nil) (Tr.node (0) branch4532 branch8787))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9843 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-104690117252931323283082077) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868298708372237784002489889`. -/
def branch9844 : Tr ℤ :=
  (Tr.node (868298708372237784002489889) (Tr.node (0) (Tr.node (-311609686609686609686609687)
    (Tr.node (-255102040816326530612244897) branch7925 .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) branch7209 .nil) (Tr.node (0) branch5226 branch8806)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-293427230046948356807511737) branch6593 .nil) (Tr.node
    (0) branch5221 branch9843)) (Tr.node (0) (Tr.node (-314597315436241610738255034) branch5265
    .nil) (Tr.node (0) branch4640 branch8790))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9845 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-64901349948078920041536863) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-908358134920634920634920638`. -/
def branch9846 : Tr ℤ :=
  (Tr.node (-908358134920634920634920638) (Tr.node (-502558479532163742690058480) (Tr.node (0)
    (Tr.node (219298245614035087719298245) branch8178 .nil) (Tr.node (0) branch6220 .nil))
    (Tr.node (0) (Tr.node (231481481481481481481481482) branch6817 .nil) (Tr.node (0) branch5228
    branch9433))) (Tr.node (0) (Tr.node (-409644194756554307116104870) (Tr.node
    (-198412698412698412698412698) branch6176 .nil) (Tr.node (0) branch5805 branch9845)) (Tr.node
    (0) (Tr.node (-306372549019607843137254902) .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9847 : Tr ℤ :=
  (Tr.node (0) (Tr.node (593734968734968734968734970) (Tr.node (328453453453453453453453455)
    (Tr.node (-268240343347639484978540772) branch7997 .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) branch7021 .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (454059829059829059829059830) (Tr.node (194099378881987577639751553) branch7595
    .nil) (Tr.node (0) branch5425 .nil)) (Tr.node (0) (Tr.node (298566878980891719745222930)
    branch6407 .nil) (Tr.node (0) .nil branch8597))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9848 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1354487053278037482134536910) (Tr.node (1466259138784855353316354019)
    (Tr.node (-824543998886104149262044001) branch9428 branch9623) (Tr.node (0) branch9836
    branch9625)) (Tr.node (0) (Tr.node (0) branch9838 branch9627) (Tr.node (0) branch9839
    branch9840))) (Tr.node (0) (Tr.node (-1103486774387761586546023927) (Tr.node (0) branch9842
    branch9630) (Tr.node (0) branch9844 branch9632)) (Tr.node (0) (Tr.node
    (1231908616230129215629018270) branch9846 branch9847) (Tr.node (0) branch9633 branch9435))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-475560594608213655832703454`. -/
def branch9849 : Tr ℤ :=
  (Tr.node (-475560594608213655832703454) (Tr.node (-520833333333333333333333333) (Tr.node
    (-367647058823529411764705883) (Tr.node (237191650853889943074003795) .nil .nil) (Tr.node (0)
    branch6413 .nil)) (Tr.node (0) (Tr.node (244618395303326810176125244) branch7404 .nil)
    (Tr.node (0) branch5278 .nil))) (Tr.node (0) (Tr.node (408496732026143790849673203) (Tr.node
    (0) branch7817 .nil) (Tr.node (0) branch5811 .nil)) (Tr.node (0) (Tr.node
    (-293887147335423197492163009) .nil .nil) (Tr.node (0) .nil branch8744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9850 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-516141141141141141141141143) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) (Tr.node (0) branch6225 .nil)) (Tr.node (0) (Tr.node
    (212585034013605442176870748) branch6897 .nil) (Tr.node (0) branch5020 branch9243))) (Tr.node
    (0) (Tr.node (-416666666666666666666666667) (Tr.node (0) branch7819 .nil) (Tr.node (0)
    branch5501 branch8995)) (Tr.node (0) (Tr.node (-309405940594059405940594059) branch6817 .nil)
    (Tr.node (0) branch4438 branch8644))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9851 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-546262808921036769138034962) (Tr.node (376506024096385542168674699)
    (Tr.node (0) branch6660 .nil) .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil
    .nil) (Tr.node (0) branch4705 branch9021))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-234962406015037593984962406) branch7367 .nil) (Tr.node (0) .nil branch8655)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) branch6416 .nil) (Tr.node (0) branch4433
    branch8604))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-615755772005772005772005773`. -/
def branch9852 : Tr ℤ :=
  (Tr.node (-615755772005772005772005773) (Tr.node (556865828092243186582809224) (Tr.node (0)
    (Tr.node (0) branch7679 .nil) (Tr.node (0) branch5221 .nil)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000) branch7217 .nil) (Tr.node (0) .nil branch9269))) (Tr.node (0)
    (Tr.node (-303819444444444444444444445) (Tr.node (-284738041002277904328018223) branch7821
    .nil) (Tr.node (0) branch5813 branch8851)) (Tr.node (0) (Tr.node
    (301204819277108433734939759) branch5449 .nil) (Tr.node (0) branch4837 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9853 : Tr ℤ :=
  (Tr.node (0) (Tr.node (91776798825256975036710719) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-527828652828652828652828656`. -/
def branch9854 : Tr ℤ :=
  (Tr.node (-527828652828652828652828656) (Tr.node (-455097087378640776699029128) (Tr.node
    (-315656565656565656565656566) (Tr.node (-198412698412698412698412698) branch8186 .nil)
    (Tr.node (0) branch6229 .nil)) (Tr.node (0) (Tr.node (0) branch7219 .nil) (Tr.node (0)
    branch5234 branch9247))) (Tr.node (0) (Tr.node (-405092592592592592592592592) (Tr.node
    (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5626 branch9853)) (Tr.node (0)
    (Tr.node (277366863905325443786982249) branch6614 .nil) (Tr.node (0) branch4651
    branch8796))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9855 : Tr ℤ :=
  (Tr.node (0) (Tr.node (77399380804953560371517027) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `708885875025115531444645371`. -/
def branch9856 : Tr ℤ :=
  (Tr.node (708885875025115531444645371) (Tr.node (-465785907859078590785907860) (Tr.node (0)
    (Tr.node (205254515599343185550082101) branch8267 .nil) (Tr.node (0) branch5157 .nil))
    (Tr.node (0) (Tr.node (216013824884792626728110599) branch7410 .nil) (Tr.node (0) branch5236
    .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) (Tr.node
    (211505922165820642978003384) branch7825 .nil) (Tr.node (0) branch5816 branch9855)) (Tr.node
    (0) (Tr.node (271739130434782608695652174) .nil .nil) (Tr.node (0) branch4842 branch8798))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9857 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-310283687943262411347517730) (Tr.node
    (144675925925925925925925925) branch7077 .nil) .nil) (Tr.node (0) (Tr.node
    (-258264462809917355371900827) branch7221 .nil) (Tr.node (0) branch5239 branch8644)))
    (Tr.node (0) (Tr.node (-335038986354775828460038987) (Tr.node (243664717348927875243664717)
    branch5921 .nil) .nil) (Tr.node (0) (Tr.node (313283208020050125313283208) branch6618 .nil)
    (Tr.node (0) branch4654 branch8800))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9858 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-103906899418121363258520365) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `685524575327206906154274576`. -/
def branch9859 : Tr ℤ :=
  (Tr.node (685524575327206906154274576) (Tr.node (-498188405797101449275362321) (Tr.node
    (367647058823529411764705883) (Tr.node (231910946196660482374768089) branch8193 .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) branch7223 .nil) (Tr.node (0) branch4867
    branch9441))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 branch9858)) (Tr.node
    (0) (Tr.node (254065040650406504065040650) branch6824 .nil) (Tr.node (0) branch4492
    branch8802))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9860 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539684) (Tr.node (301308539944903581267217631)
    (Tr.node (0) branch4764 .nil) (Tr.node (0) branch6031 .nil)) (Tr.node (0) (Tr.node
    (-276548672566371681415929204) branch7034 .nil) (Tr.node (0) branch5045 branch8448)))
    (Tr.node (0) (Tr.node (0) (Tr.node (212585034013605442176870748) branch6209 .nil) (Tr.node
    (0) branch5436 branch8463)) (Tr.node (0) (Tr.node (340599455040871934604904632) branch5880
    .nil) (Tr.node (0) branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1922188693581547184657225413`. -/
def branch9861 : Tr ℤ :=
  (Tr.node (-1922188693581547184657225413) (Tr.node (2120663819861698175941556130) (Tr.node
    (1401253245461677278093714509) (Tr.node (1076649958228905597326649959) branch9849 branch9636)
    (Tr.node (0) branch9850 branch9851)) (Tr.node (0) (Tr.node (1009656324543845766256632137)
    branch9852 branch9639) (Tr.node (0) branch9854 branch9641))) (Tr.node (0) (Tr.node
    (1567218086990894246224222028) (Tr.node (1053968570415938836991468574) branch9856 branch9643)
    (Tr.node (0) branch9857 branch9646)) (Tr.node (0) (Tr.node (-786078882875415803661715558)
    branch9859 branch9860) (Tr.node (0) branch9443 branch9445))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9862 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-408026113671274961597542245) (Tr.node (-325520833333333333333333334)
    (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node
    (0) (Tr.node (-268624641833810888252148997) branch6425 .nil) (Tr.node (0) branch5048
    branch9256))) (Tr.node (0) (Tr.node (413359788359788359788359789) .nil (Tr.node (0)
    branch5634 branch9227)) (Tr.node (0) (Tr.node (315656565656565656565656565) .nil .nil)
    (Tr.node (0) branch4657 branch8614))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-636849647266313932980599650`. -/
def branch9863 : Tr ℤ :=
  (Tr.node (-636849647266313932980599650) (Tr.node (393907563025210084033613447) (Tr.node
    (328947368421052631578947369) (Tr.node (-253549695740365111561866125) branch8198 .nil)
    (Tr.node (0) branch6233 .nil)) (Tr.node (0) (Tr.node (-223214285714285714285714285)
    branch7228 .nil) (Tr.node (0) branch5246 .nil))) (Tr.node (0) (Tr.node
    (383297258297258297258297259) (Tr.node (281531531531531531531531531) branch7830 .nil)
    (Tr.node (0) branch5636 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6831
    .nil) (Tr.node (0) .nil branch8629))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9864 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-105130361648444070647603027) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `804673721340388007054673725`. -/
def branch9865 : Tr ℤ :=
  (Tr.node (804673721340388007054673725) (Tr.node (578703703703703703703703705) (Tr.node
    (-318413391557496360989810773) .nil (Tr.node (0) branch6237 .nil)) (Tr.node (0) (Tr.node
    (218531468531468531468531469) branch7232 .nil) (Tr.node (0) branch5249 branch9259))) (Tr.node
    (0) (Tr.node (-347222222222222222222222223) (Tr.node (-234962406015037593984962406)
    branch6367 .nil) (Tr.node (0) .nil branch9864)) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) branch5856 .nil) (Tr.node (0) branch4662 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-834986772486772486772486775`. -/
def branch9866 : Tr ℤ :=
  (Tr.node (-834986772486772486772486775) (Tr.node (-473484848484848484848484849) (Tr.node
    (343406593406593406593406593) (Tr.node (216262975778546712802768166) branch7635 .nil)
    (Tr.node (0) branch6240 .nil)) (Tr.node (0) (Tr.node (0) branch7424 .nil) (Tr.node (0)
    branch5066 branch8806))) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-283446712018140589569160997) .nil .nil) (Tr.node (0) .nil branch8592)) (Tr.node (0)
    (Tr.node (-299520766773162939297124601) branch6838 .nil) (Tr.node (0) branch4651
    branch8813))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9867 : Tr ℤ :=
  (Tr.node (0) (Tr.node (78566939032055311125078566) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `847763347763347763347763351`. -/
def branch9868 : Tr ℤ :=
  (Tr.node (847763347763347763347763351) (Tr.node (-446428571428571428571428573) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) branch8201 .nil) (Tr.node (0) branch5244 .nil))
    (Tr.node (0) (Tr.node (-259695290858725761772853186) branch7234 .nil) (Tr.node (0) branch5252
    branch9262))) (Tr.node (0) (Tr.node (375859106529209621993127148) (Tr.node
    (-200320512820512820512820512) branch7618 .nil) (Tr.node (0) branch5640 branch9867)) (Tr.node
    (0) .nil (Tr.node (0) branch4664 branch8816))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9869 : Tr ℤ :=
  (Tr.node (0) (Tr.node (96525096525096525096525096) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `755759479717813051146384481`. -/
def branch9870 : Tr ℤ :=
  (Tr.node (755759479717813051146384481) (Tr.node (-591856060606060606060606060) (Tr.node
    (289351851851851851851851853) (Tr.node (0) branch8204 .nil) (Tr.node (0) branch6243 .nil))
    (Tr.node (0) (Tr.node (234962406015037593984962406) .nil .nil) (Tr.node (0) branch5254
    branch9264))) (Tr.node (0) (Tr.node (440140845070422535211267606) (Tr.node
    (-288683602771362586605080831) branch6159 .nil) (Tr.node (0) branch5436 branch9869)) (Tr.node
    (0) (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4666 branch8818))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9871 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2429473262267064956019298832) (Tr.node (-1047419150818325641056091476)
    (Tr.node (-1302015346526037315510999726) branch9447 branch9862) (Tr.node (0) branch9863
    branch9652)) (Tr.node (0) (Tr.node (-906426720963061815192141008) branch9449 branch9654)
    (Tr.node (0) branch9865 branch9655))) (Tr.node (0) (Tr.node (-1280052394421546864640683949)
    (Tr.node (-652602149312675628465102152) branch9866 branch9656) (Tr.node (0) branch9868
    branch9658)) (Tr.node (0) (Tr.node (0) branch9870 branch9045) (Tr.node (0) branch9660
    branch9458))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-603331244778613199665831248`. -/
def branch9872 : Tr ℤ :=
  (Tr.node (-603331244778613199665831248) (Tr.node (0) (Tr.node (325520833333333333333333333)
    (Tr.node (189107413010590015128593040) branch8208 .nil) (Tr.node (0) branch6247 .nil))
    (Tr.node (0) (Tr.node (-255102040816326530612244898) branch7240 .nil) (Tr.node (0) branch5259
    branch9269))) (Tr.node (0) (Tr.node (392025089605734767025089606) (Tr.node
    (-231481481481481481481481481) branch7843 .nil) (Tr.node (0) .nil branch9083)) (Tr.node (0)
    (Tr.node (308641975308641975308641975) branch6217 .nil) (Tr.node (0) .nil branch8824))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-610208422708422708422708424`. -/
def branch9873 : Tr ℤ :=
  (Tr.node (-610208422708422708422708424) (Tr.node (542534722222222222222222223) (Tr.node
    (-378787878787878787878787879) (Tr.node (-248262164846077457795431976) branch8410 .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) branch6784 .nil) (Tr.node (0) branch5261
    branch9462))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) branch6949
    .nil) (Tr.node (0) branch5837 branch9490)) (Tr.node (0) (Tr.node
    (289351851851851851851851852) branch6848 .nil) (Tr.node (0) branch4867 branch8826))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9874 : Tr ℤ :=
  (Tr.node (0) (Tr.node (94482237339380196523053665) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9875 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-542534722222222222222222222) (Tr.node (-372763419483101391650099403)
    (Tr.node (0) branch7283 .nil) (Tr.node (0) branch5130 .nil)) (Tr.node (0) (Tr.node
    (205592105263157894736842106) branch7434 .nil) (Tr.node (0) branch4528 branch9465))) (Tr.node
    (0) (Tr.node (-388888888888888888888888889) (Tr.node (-281848928974069898534385569)
    branch7847 .nil) (Tr.node (0) branch5841 branch9874)) (Tr.node (0) (Tr.node (0) branch6851
    .nil) (Tr.node (0) branch4870 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9876 : Tr ℤ :=
  (Tr.node (0) (Tr.node (383297258297258297258297260) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) branch8028 .nil) (Tr.node (0) branch6053 .nil)) (Tr.node (0)
    (Tr.node (235552763819095477386934674) .nil .nil) (Tr.node (0) branch5063 branch9273)))
    (Tr.node (0) (Tr.node (335038986354775828460038987) (Tr.node (227686703096539162112932604)
    branch5880 .nil) (Tr.node (0) branch4510 branch9671)) (Tr.node (0) (Tr.node
    (-330687830687830687830687831) .nil .nil) (Tr.node (0) branch4675 branch8629))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9877 : Tr ℤ :=
  (Tr.node (0) (Tr.node (102375102375102375102375102) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-658809979930669585841999638`. -/
def branch9878 : Tr ℤ :=
  (Tr.node (-658809979930669585841999638) (Tr.node (-436046511627906976744186048) (Tr.node
    (270061728395061728395061729) (Tr.node (-254323499491353001017293997) branch6547 .nil)
    (Tr.node (0) branch6254 .nil)) (Tr.node (0) (Tr.node (0) branch6897 .nil) (Tr.node (0)
    branch4732 branch9275))) (Tr.node (0) (Tr.node (386644832605531295487627367) (Tr.node
    (270562770562770562770562770) .nil .nil) (Tr.node (0) branch5095 branch9877)) (Tr.node (0)
    (Tr.node (260416666666666666666666667) branch6639 .nil) (Tr.node (0) branch4677
    branch8832))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9879 : Tr ℤ :=
  (Tr.node (0) (Tr.node (77881619937694704049844236) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `736139866574649183344835522`. -/
def branch9880 : Tr ℤ :=
  (Tr.node (736139866574649183344835522) (Tr.node (454695767195767195767195768) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch6256 .nil)) (Tr.node (0) (Tr.node (-252355316285329744279946164) branch5695 .nil)
    (Tr.node (0) branch5265 branch9467))) (Tr.node (0) (Tr.node (-372023809523809523809523810)
    (Tr.node (0) branch6817 .nil) (Tr.node (0) branch5844 branch9879)) (Tr.node (0) (Tr.node
    (-304878048780487804878048780) branch6470 .nil) (Tr.node (0) branch4874 branch8834))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9881 : Tr ℤ :=
  (Tr.node (0) (Tr.node (421626984126984126984126985) (Tr.node (324074074074074074074074075)
    (Tr.node (-267379679144385026737967914) branch7298 .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) (Tr.node (0) branch5066 branch9058))) (Tr.node (0)
    (Tr.node (0) (Tr.node (202922077922077922077922078) branch7635 .nil) (Tr.node (0) .nil
    branch9676)) (Tr.node (0) (Tr.node (-340290381125226860254083485) branch6450 .nil) (Tr.node
    (0) branch4471 branch8631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9882 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1444043223741597258919200192) (Tr.node (1401848964741906298834672906)
    (Tr.node (-714418320934611661428704037) branch9461 branch9663) (Tr.node (0) branch9872
    branch9665)) (Tr.node (0) (Tr.node (1150814747305975376150814751) branch9873 branch9668)
    (Tr.node (0) branch9669 branch9670))) (Tr.node (0) (Tr.node (1632853861070261700972389325)
    (Tr.node (978873717360559465822623722) branch9875 branch9876) (Tr.node (0) branch9878
    branch9674)) (Tr.node (0) (Tr.node (1255269624868963437158117411) branch9880 branch9881)
    (Tr.node (0) branch9678 branch9062))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9883 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-75120192307692307692307692) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9884 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) branch8221 .nil)
    (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (246710526315789473684210526) branch7250
    .nil) (Tr.node (0) branch5271 branch9282))) (Tr.node (0) (Tr.node
    (394144144144144144144144145) (Tr.node (-181159420289855072463768115) branch6233 .nil)
    (Tr.node (0) branch5658 branch9883)) (Tr.node (0) (Tr.node (-310945273631840796019900497)
    .nil .nil) (Tr.node (0) .nil branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9885 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-103691414350891746163417669) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `735247055811571940604198672`. -/
def branch9886 : Tr ℤ :=
  (Tr.node (735247055811571940604198672) (Tr.node (563959660297239915074309979) (Tr.node
    (352443609022556390977443609) (Tr.node (-162760416666666666666666666) .nil .nil) (Tr.node (0)
    branch4895 .nil)) (Tr.node (0) (Tr.node (240384615384615384615384615) .nil .nil) (Tr.node (0)
    branch4867 branch8583))) (Tr.node (0) (Tr.node (-401744719926538108356290175) (Tr.node
    (-285714285714285714285714285) .nil .nil) (Tr.node (0) .nil branch9885)) (Tr.node (0)
    (Tr.node (0) branch6861 .nil) (Tr.node (0) branch4880 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `826719576719576719576719578`. -/
def branch9887 : Tr ℤ :=
  (Tr.node (826719576719576719576719578) (Tr.node (-461822660098522167487684731) (Tr.node
    (339673913043478260869565217) (Tr.node (235404896421845574387947269) branch6524 .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) branch6817 .nil) (Tr.node (0) branch5275
    branch9285))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) branch6949
    .nil) (Tr.node (0) branch5660 branch9021)) (Tr.node (0) (Tr.node
    (-319420783645655877342419080) branch5449 .nil) (Tr.node (0) branch4686 branch8638))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9888 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-104733975701717637201508169) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-590158252055842417288200423`. -/
def branch9889 : Tr ℤ :=
  (Tr.node (-590158252055842417288200423) (Tr.node (554078014184397163120567377) (Tr.node
    (-312276945039257673090649537) (Tr.node (0) branch8225 .nil) (Tr.node (0) branch5244 .nil))
    (Tr.node (0) (Tr.node (0) branch7253 .nil) (Tr.node (0) branch5278 branch8602))) (Tr.node (0)
    (Tr.node (382965686274509803921568628) (Tr.node (283446712018140589569160997) branch7648
    .nil) (Tr.node (0) branch5265 branch9888)) (Tr.node (0) (Tr.node
    (-288018433179723502304147465) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `738053902116402116402116405`. -/
def branch9890 : Tr ℤ :=
  (Tr.node (738053902116402116402116405) (Tr.node (-504772393538913362701908958) (Tr.node
    (-301932367149758454106280194) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) branch6610 .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-394570707070707070707070707) (Tr.node
    (-288350634371395617070357554) branch7857 .nil) (Tr.node (0) branch5856 branch9502)) (Tr.node
    (0) (Tr.node (267857142857142857142857143) branch6425 .nil) (Tr.node (0) .nil branch8847))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9891 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1730598579362736230327528506) (Tr.node (-853615928301244797207453167)
    (Tr.node (966137856214610600575512860) branch9680 branch9682) (Tr.node (0) branch9884
    branch9684)) (Tr.node (0) (Tr.node (0) branch9886 branch9066) (Tr.node (0) branch9887
    branch9685))) (Tr.node (0) (Tr.node (0) (Tr.node (986543457760563023720918461) branch9287
    branch9687) (Tr.node (0) branch9889 branch9478)) (Tr.node (0) (Tr.node
    (-907853831539647122246885414) branch9890 branch9690) (Tr.node (0) branch9692 branch9480))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9892 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-104297037964121818940342094) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `747721928277483833039388597`. -/
def branch9893 : Tr ℤ :=
  (Tr.node (747721928277483833039388597) (Tr.node (-518476621417797888386123681) (Tr.node
    (-305730258560447239692522712) (Tr.node (-182748538011695906432748538) branch7811 .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) branch7259 .nil) (Tr.node (0) branch5285
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) branch7561 .nil)
    (Tr.node (0) .nil branch9892)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6871
    .nil) (Tr.node (0) branch4696 branch8853))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9894 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-663442460317460317460317461) (Tr.node (325520833333333333333333334)
    (Tr.node (0) branch7345 .nil) (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node (0)
    branch7075 .nil) (Tr.node (0) branch5081 branch9077))) (Tr.node (0) (Tr.node
    (374455337690631808278867104) (Tr.node (-235257214554579673776662484) branch7455 .nil)
    (Tr.node (0) branch5477 branch9695)) (Tr.node (0) (Tr.node (-300480769230769230769230769)
    branch5449 .nil) (Tr.node (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9895 : Tr ℤ :=
  (Tr.node (0) (Tr.node (77688004972032318210068365) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-853725749559082892416225751`. -/
def branch9896 : Tr ℤ :=
  (Tr.node (-853725749559082892416225751) (Tr.node (-483473980309423347398030944) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) branch8441 .nil) (Tr.node (0) branch6267 .nil))
    (Tr.node (0) (Tr.node (208333333333333333333333333) branch6383 .nil) (Tr.node (0) .nil
    branch9484))) (Tr.node (0) (Tr.node (-399543378995433789954337899) (Tr.node
    (-186011904761904761904761904) branch7864 .nil) (Tr.node (0) branch5411 branch9895)) (Tr.node
    (0) (Tr.node (279017857142857142857142857) .nil .nil) (Tr.node (0) branch4438 branch8855))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-534683570397856112141826430`. -/
def branch9897 : Tr ℤ :=
  (Tr.node (-534683570397856112141826430) (Tr.node (0) (Tr.node (297619047619047619047619048)
    (Tr.node (192604006163328197226502311) .nil .nil) (Tr.node (0) branch6270 .nil)) (Tr.node (0)
    (Tr.node (252016129032258064516129032) branch6998 .nil) (Tr.node (0) branch5288 branch9298)))
    (Tr.node (0) (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) (Tr.node (0) .nil
    branch9097)) (Tr.node (0) (Tr.node (-263713080168776371308016877) branch6665 .nil) (Tr.node
    (0) branch4415 branch8652))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9898 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-513621524259822132162557697) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5865 .nil)) (Tr.node (0) (Tr.node
    (250668449197860962566844920) branch7079 .nil) (Tr.node (0) branch4895 branch9079))) (Tr.node
    (0) (Tr.node (0) (Tr.node (0) branch7458 .nil) (Tr.node (0) branch5482 branch9487)) (Tr.node
    (0) (Tr.node (-357142857142857142857142857) branch6470 .nil) (Tr.node (0) branch4448
    branch8443))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9899 : Tr ℤ :=
  (Tr.node (0) (Tr.node (98736176935229067930489731) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-512142178808845475512142180`. -/
def branch9900 : Tr ℤ :=
  (Tr.node (-512142178808845475512142180) (Tr.node (424382716049382716049382717) (Tr.node
    (-374251497005988023952095808) (Tr.node (-246791707798617966436327739) branch8445 .nil)
    (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (247524752475247524752475247) branch5880
    .nil) .nil)) (Tr.node (0) (Tr.node (-361689814814814814814814815) (Tr.node
    (-282485875706214689265536723) branch7867 .nil) (Tr.node (0) branch5867 branch9899)) (Tr.node
    (0) (Tr.node (248015873015873015873015873) branch6875 .nil) (Tr.node (0) .nil branch8858))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `891116680590364800891116682`. -/
def branch9901 : Tr ℤ :=
  (Tr.node (891116680590364800891116682) (Tr.node (411184210526315789473684211) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) (Tr.node (0) branch6273 .nil)) (Tr.node
    (0) (Tr.node (239158163265306122448979592) branch6547 .nil) (Tr.node (0) branch4686
    branch9302))) (Tr.node (0) (Tr.node (318287037037037037037037038) (Tr.node (0) branch7869
    .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node (-244140625000000000000000000)
    branch6668 .nil) (Tr.node (0) branch4703 branch8666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9902 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-103950103950103950103950103) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `671192956349206349206349209`. -/
def branch9903 : Tr ℤ :=
  (Tr.node (671192956349206349206349209) (Tr.node (-588037634408602150537634408) (Tr.node
    (262290167865707434052757795) (Tr.node (0) branch6396 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-253036437246963562753036437) branch7265 .nil) (Tr.node (0) branch5292
    branch9490))) (Tr.node (0) (Tr.node (-408496732026143790849673204) (Tr.node (0) branch6614
    .nil) (Tr.node (0) branch5869 branch9902)) (Tr.node (0) (Tr.node
    (-284090909090909090909090909) branch6878 .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1865832053865418449917363785`. -/
def branch9904 : Tr ℤ :=
  (Tr.node (-1865832053865418449917363785) (Tr.node (2132817600061896504794855745) (Tr.node
    (1356472601722700205783308866) (Tr.node (0) branch9694 branch9295) (Tr.node (0) branch9893
    branch9894)) (Tr.node (0) (Tr.node (-699393334627252755907726672) branch9896 branch9697)
    (Tr.node (0) branch9897 branch9898))) (Tr.node (0) (Tr.node (-961181659658790324299312279)
    (Tr.node (-713932845263530467105442284) branch9900 branch9699) (Tr.node (0) branch9901
    branch9701)) (Tr.node (0) (Tr.node (0) branch9903 branch9703) (Tr.node (0) branch9705
    branch9493))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-746114417989417989417989421`. -/
def branch9905 : Tr ℤ :=
  (Tr.node (-746114417989417989417989421) (Tr.node (520833333333333333333333334) (Tr.node
    (370919881305637982195845697) .nil (Tr.node (0) branch6476 .nil)) (Tr.node (0) (Tr.node
    (231481481481481481481481482) .nil .nil) (Tr.node (0) branch5295 branch9495))) (Tr.node (0)
    (Tr.node (352254428341384863123993559) (Tr.node (0) branch7875 .nil) (Tr.node (0) branch4938
    branch8664)) (Tr.node (0) (Tr.node (-296208530805687203791469194) .nil .nil) (Tr.node (0)
    branch4829 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9906 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-410231660231660231660231663) (Tr.node (315656565656565656565656566)
    (Tr.node (253036437246963562753036437) branch8240 .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) branch7088 .nil) (Tr.node (0) branch4813 branch9307))) (Tr.node
    (0) (Tr.node (0) (Tr.node (-303030303030303030303030303) branch7666 .nil) (Tr.node (0)
    branch5678 branch8498)) (Tr.node (0) (Tr.node (0) branch5380 .nil) (Tr.node (0) branch4584
    branch8662))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9907 : Tr ℤ :=
  (Tr.node (0) (Tr.node (98502758077226162332545311) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `820059891240446796002351560`. -/
def branch9908 : Tr ℤ :=
  (Tr.node (820059891240446796002351560) (Tr.node (0) (Tr.node (294018817204301075268817204)
    (Tr.node (-175070028011204481792717086) branch7571 .nil) (Tr.node (0) branch6278 .nil))
    (Tr.node (0) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch5297
    branch9309))) (Tr.node (0) (Tr.node (368265993265993265993265994) (Tr.node
    (277777777777777777777777777) branch7877 .nil) (Tr.node (0) .nil branch9907)) (Tr.node (0)
    (Tr.node (0) branch6675 .nil) (Tr.node (0) branch4710 branch8865))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-545871126228269085411942556`. -/
def branch9909 : Tr ℤ :=
  (Tr.node (-545871126228269085411942556) (Tr.node (0) (Tr.node (-289351851851851851851851852)
    (Tr.node (-249750249750249750249750249) branch6504 .nil) (Tr.node (0) branch6280 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4445 branch9498))) (Tr.node (0) (Tr.node
    (-391604010025062656641604010) (Tr.node (-286368843069873997709049255) .nil .nil) (Tr.node
    (0) branch4724 branch8416)) (Tr.node (0) (Tr.node (-303889789303079416531604538) branch6882
    .nil) (Tr.node (0) branch4905 branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9910 : Tr ℤ :=
  (Tr.node (0) (Tr.node (78864353312302839116719242) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `871851716877227081308713966`. -/
def branch9911 : Tr ℤ :=
  (Tr.node (871851716877227081308713966) (Tr.node (516141141141141141141141143) (Tr.node (0)
    (Tr.node (0) branch8245 .nil) (Tr.node (0) branch6283 .nil)) (Tr.node (0) (Tr.node
    (-262973352033660589060308555) branch7270 .nil) (Tr.node (0) branch5095 branch8762)))
    (Tr.node (0) (Tr.node (394570707070707070707070708) (Tr.node (-208333333333333333333333333)
    branch7672 .nil) (Tr.node (0) branch5491 branch9910)) (Tr.node (0) (Tr.node
    (-320512820512820512820512821) .nil .nil) (Tr.node (0) branch4478 branch8666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9912 : Tr ℤ :=
  (Tr.node (0) (Tr.node (90448625180897250361794500) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `702908478206097253716301337`. -/
def branch9913 : Tr ℤ :=
  (Tr.node (702908478206097253716301337) (Tr.node (0) (Tr.node (-377263581488933601609657948)
    (Tr.node (-154320987654320987654320987) branch6512 .nil) (Tr.node (0) branch5265 .nil))
    (Tr.node (0) (Tr.node (-249003984063745019920318725) branch6888 .nil) (Tr.node (0) branch5302
    branch9502))) (Tr.node (0) (Tr.node (0) (Tr.node (262605042016806722689075630) branch7879
    .nil) (Tr.node (0) .nil branch9912)) (Tr.node (0) (Tr.node (0) branch6367 .nil) (Tr.node (0)
    branch4909 branch8869))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9914 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-104821802935010482180293501) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `837466931216931216931216933`. -/
def branch9915 : Tr ℤ :=
  (Tr.node (837466931216931216931216933) (Tr.node (537367724867724867724867726) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) branch7077 .nil) (Tr.node (0) branch6288 .nil))
    (Tr.node (0) (Tr.node (0) branch7272 .nil) (Tr.node (0) branch5304 .nil))) (Tr.node (0)
    (Tr.node (393518518518518518518518519) (Tr.node (-212585034013605442176870748) branch7676
    .nil) (Tr.node (0) branch5684 branch9914)) (Tr.node (0) (Tr.node
    (-316188870151770657672849915) branch6174 .nil) (Tr.node (0) .nil branch8872))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9916 : Tr ℤ :=
  (Tr.node (0) (Tr.node (477430555555555555555555556) (Tr.node (324506749740394600207684320)
    (Tr.node (0) branch8249 .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0) (Tr.node
    (222156398104265402843601896) branch7274 .nil) (Tr.node (0) .nil branch9313))) (Tr.node (0)
    (Tr.node (385802469135802469135802470) (Tr.node (216637781629116117850953206) branch7178
    .nil) (Tr.node (0) branch5883 .nil)) (Tr.node (0) (Tr.node (256147540983606557377049181)
    branch6888 .nil) (Tr.node (0) branch4713 branch8874))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9917 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-536083998816918071576456671) (Tr.node (-349720223820943245403677059)
    (Tr.node (224014336917562724014336917) branch6233 .nil) (Tr.node (0) branch6046 .nil))
    (Tr.node (0) (Tr.node (0) branch7097 .nil) (Tr.node (0) branch5102 branch8393))) (Tr.node (0)
    (Tr.node (434027777777777777777777777) (Tr.node (-234082397003745318352059925) .nil .nil)
    (Tr.node (0) branch5278 branch9120)) (Tr.node (0) (Tr.node (-344036697247706422018348624)
    .nil .nil) (Tr.node (0) branch4510 branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9918 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2612741559706223640472617386) (Tr.node (0) (Tr.node
    (-763513315452373624118776475) branch9905 branch9906) (Tr.node (0) branch9908 branch9497))
    (Tr.node (0) (Tr.node (-826908673506876331009835507) branch9909 branch9709) (Tr.node (0)
    branch9911 branch9710))) (Tr.node (0) (Tr.node (-1319885973436273555800304751) (Tr.node
    (-1446949975497907828734896408) branch9913 branch9713) (Tr.node (0) branch9915 branch9715))
    (Tr.node (0) (Tr.node (-755281318281425717516375424) branch9916 branch9917) (Tr.node (0)
    branch9316 branch9509))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-469965764083411142234671648`. -/
def branch9919 : Tr ℤ :=
  (Tr.node (-469965764083411142234671648) (Tr.node (-448467058056099151989562949) (Tr.node
    (304878048780487804878048780) (Tr.node (-244259892525647288715192965) branch5120 .nil)
    (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch7477 .nil) (Tr.node (0)
    branch4584 branch9145))) (Tr.node (0) (Tr.node (-351914414414414414414414415) (Tr.node
    (-279173646007816862088218872) .nil .nil) (Tr.node (0) branch5887 .nil)) (Tr.node (0)
    (Tr.node (-293197810789679437060203284) branch6894 .nil) (Tr.node (0) branch4914
    branch8744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9920 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-68231441048034934497816593) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `793650793650793650793650796`. -/
def branch9921 : Tr ℤ :=
  (Tr.node (793650793650793650793650796) (Tr.node (477430555555555555555555556) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) branch6300 .nil) (Tr.node (0) branch6293 .nil))
    (Tr.node (0) (Tr.node (239463601532567049808429119) branch5695 .nil) (Tr.node (0) branch5309
    branch8498))) (Tr.node (0) (Tr.node (443262411347517730496453901) (Tr.node
    (217013888888888888888888888) branch7887 .nil) (Tr.node (0) branch5889 branch9920)) (Tr.node
    (0) (Tr.node (269396551724137931034482759) .nil .nil) (Tr.node (0) .nil branch8879))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9922 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (319809941520467836257309942) (Tr.node
    (-269541778975741239892183288) branch7581 .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) branch7100 .nil) (Tr.node (0) branch5108 .nil)))
    (Tr.node (0) (Tr.node (461154513888888888888888889) (Tr.node (223214285714285714285714286)
    branch7110 .nil) (Tr.node (0) branch5499 branch9720)) (Tr.node (0) (Tr.node
    (330687830687830687830687831) branch6489 .nil) (Tr.node (0) .nil branch8676))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9923 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-103498240529910991513144276) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `733208406819517930629041742`. -/
def branch9924 : Tr ℤ :=
  (Tr.node (733208406819517930629041742) (Tr.node (-491898148148148148148148149) (Tr.node
    (330105633802816901408450704) (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4955 .nil)) (Tr.node (0) (Tr.node (207641196013289036544850498) .nil .nil) (Tr.node (0)
    branch5312 branch9512))) (Tr.node (0) (Tr.node (365497076023391812865497076) (Tr.node
    (-284252416145537237066515065) branch6859 .nil) (Tr.node (0) branch5891 branch9923)) (Tr.node
    (0) (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4609 branch8881))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9925 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-104887770086007971470526536) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-616140061894778875910951386`. -/
def branch9926 : Tr ℤ :=
  (Tr.node (-616140061894778875910951386) (Tr.node (-451807228915662650602409640) (Tr.node
    (294612794612794612794612795) (Tr.node (248015873015873015873015873) branch7911 .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) branch6784 .nil) (Tr.node (0) .nil
    branch8932))) (Tr.node (0) (Tr.node (0) (Tr.node (-294985250737463126843657817) branch7687
    .nil) (Tr.node (0) branch5693 branch9925)) (Tr.node (0) (Tr.node
    (-236742424242424242424242424) branch5436 .nil) (Tr.node (0) branch4722 branch8750))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9927 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-413585052549630206305955625) (Tr.node (289351851851851851851851853)
    (Tr.node (218722659667541557305336832) branch8259 .nil) (Tr.node (0) branch6104 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node
    (-434027777777777777777777778) (Tr.node (292397660818713450292397660) .nil .nil) (Tr.node (0)
    .nil branch9724)) (Tr.node (0) (Tr.node (-330396475770925110132158590) branch6098 .nil)
    (Tr.node (0) branch4724 branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9928 : Tr ℤ :=
  (Tr.node (0) (Tr.node (87077673284569836293974225) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-655045351473922902494331068`. -/
def branch9929 : Tr ℤ :=
  (Tr.node (-655045351473922902494331068) (Tr.node (-558035714285714285714285715) (Tr.node
    (-297619047619047619047619047) (Tr.node (0) branch8261 .nil) (Tr.node (0) branch6298 .nil))
    (Tr.node (0) (Tr.node (-257731958762886597938144330) branch7283 .nil) (Tr.node (0) branch5316
    branch9322))) (Tr.node (0) (Tr.node (-333575934012615235322658905) (Tr.node
    (267094017094017094017094017) branch7891 .nil) (Tr.node (0) branch5695 branch9928)) (Tr.node
    (0) (Tr.node (-289351851851851851851851851) branch6693 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9930 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-103842159916926272066458982) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `672949735449735449735449738`. -/
def branch9931 : Tr ℤ :=
  (Tr.node (672949735449735449735449738) (Tr.node (0) (Tr.node (-384615384615384615384615384)
    (Tr.node (218531468531468531468531468) branch8264 .nil) (Tr.node (0) branch6300 .nil))
    (Tr.node (0) (Tr.node (252016129032258064516129032) branch7285 .nil) (Tr.node (0) branch5318
    .nil))) (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node
    (-220458553791887125220458553) .nil .nil) (Tr.node (0) branch4938 branch9930)) (Tr.node (0)
    (Tr.node (289351851851851851851851852) branch6174 .nil) (Tr.node (0) .nil branch8886))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9932 : Tr ℤ :=
  (Tr.node (0) (Tr.node (617825255102040816326530614) (Tr.node (-344352617079889807162534436)
    (Tr.node (-189393939393939393939393939) branch8077 .nil) (Tr.node (0) branch5856 .nil))
    (Tr.node (0) (Tr.node (-223214285714285714285714286) .nil .nil) (Tr.node (0) branch5116
    branch9114))) (Tr.node (0) (Tr.node (-387760857304004512126339538) (Tr.node
    (-232198142414860681114551084) .nil .nil) (Tr.node (0) branch5506 branch9729)) (Tr.node (0)
    (Tr.node (0) branch6696 .nil) (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9933 : Tr ℤ :=
  (Tr.node (0) (Tr.node (78914141414141414141414141) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1163401124338624338624338628`. -/
def branch9934 : Tr ℤ :=
  (Tr.node (-1163401124338624338624338628) (Tr.node (-469924812030075187969924812) (Tr.node
    (342653508771929824561403509) (Tr.node (250250250250250250250250250) .nil .nil) (Tr.node (0)
    branch5887 .nil)) (Tr.node (0) (Tr.node (219298245614035087719298245) branch6932 .nil)
    (Tr.node (0) branch4966 branch8896))) (Tr.node (0) (Tr.node (-337577160493827160493827161)
    (Tr.node (0) branch6705 .nil) (Tr.node (0) branch5095 branch9933)) (Tr.node (0) (Tr.node
    (-321336760925449871465295630) branch6698 .nil) (Tr.node (0) branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1871997150222305899961370437`. -/
def branch9935 : Tr ℤ :=
  (Tr.node (-1871997150222305899961370437) (Tr.node (-1403132042873711415512020084) (Tr.node (0)
    (Tr.node (986805845632600018564930847) branch9919 branch9719) (Tr.node (0) branch9921
    branch9922)) (Tr.node (0) (Tr.node (0) branch9924 branch9514) (Tr.node (0) branch9926
    branch9723))) (Tr.node (0) (Tr.node (1596351605122986924858777171) (Tr.node
    (1033653759217668992105082332) branch9519 branch9927) (Tr.node (0) branch9929 branch9727))
    (Tr.node (0) (Tr.node (-756227786057362038965701043) branch9931 branch9932) (Tr.node (0)
    branch9934 branch9731))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `797896110396110396110396113`. -/
def branch9936 : Tr ℤ :=
  (Tr.node (797896110396110396110396113) (Tr.node (-427107061503416856492027336) (Tr.node
    (-306694707325622152120574834) (Tr.node (231481481481481481481481481) branch8269 .nil)
    (Tr.node (0) branch6307 .nil)) (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0)
    branch5322 branch9328))) (Tr.node (0) (Tr.node (448994252873563218390804598) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch5703 branch8556)) (Tr.node (0)
    (Tr.node (292968750000000000000000000) branch6909 .nil) (Tr.node (0) branch4732
    branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9937 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (202922077922077922077922077) branch8081 .nil) (Tr.node (0) branch6112 .nil)) (Tr.node (0)
    (Tr.node (263713080168776371308016878) branch7110 .nil) (Tr.node (0) branch4918 branch9120)))
    (Tr.node (0) (Tr.node (367254273504273504273504275) (Tr.node (-235700817096165933375235701)
    branch4759 .nil) .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil)
    (Tr.node (0) .nil branch8686))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9938 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-64699792960662525879917184) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-896990740740740740740740743`. -/
def branch9939 : Tr ℤ :=
  (Tr.node (-896990740740740740740740743) (Tr.node (-486553432413305024769992924) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) (Tr.node
    (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch7292 .nil) (Tr.node (0) branch5325
    branch9525))) (Tr.node (0) (Tr.node (-401192113709307657038055938) (Tr.node (0) branch7122
    .nil) (Tr.node (0) branch4724 branch9938)) (Tr.node (0) (Tr.node
    (-302663438256658595641646489) branch6911 .nil) (Tr.node (0) .nil branch8892))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `734183351370851370851370855`. -/
def branch9940 : Tr ℤ :=
  (Tr.node (734183351370851370851370855) (Tr.node (574448529411764705882352942) (Tr.node
    (289351851851851851851851853) (Tr.node (137061403508771929824561403) branch6512 .nil)
    (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-262054507337526205450733753) .nil
    .nil) (Tr.node (0) branch5327 branch9331))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-296384113811499703615886188) branch6563 .nil) (Tr.node (0) branch5705 branch8951)) (Tr.node
    (0) (Tr.node (0) branch6705 .nil) (Tr.node (0) branch4735 branch8689))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9941 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-103327133705311014672452986) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-586434068576925719782862641`. -/
def branch9942 : Tr ℤ :=
  (Tr.node (-586434068576925719782862641) (Tr.node (520833333333333333333333334) (Tr.node
    (-375375375375375375375375375) (Tr.node (205761316872427983539094650) branch8482 .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7122 .nil) (Tr.node (0) branch5329
    branch9073))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) branch7898
    .nil) (Tr.node (0) branch5910 branch9941)) (Tr.node (0) (Tr.node
    (276141384388807069219440354) branch6914 .nil) (Tr.node (0) .nil branch8896))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9943 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-104014978156854587060536717) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-576044907075057828826673049`. -/
def branch9944 : Tr ℤ :=
  (Tr.node (-576044907075057828826673049) (Tr.node (0) (Tr.node (-301620130989314029644950018)
    (Tr.node (188253012048192771084337349) branch8077 .nil) (Tr.node (0) branch6314 .nil))
    (Tr.node (0) (Tr.node (-253549695740365111561866126) branch7298 .nil) (Tr.node (0) branch4764
    branch9531))) (Tr.node (0) (Tr.node (0) (Tr.node (-288184438040345821325648414) branch7903
    .nil) (Tr.node (0) .nil branch9943)) (Tr.node (0) (Tr.node (-254065040650406504065040650)
    branch6916 .nil) (Tr.node (0) branch4741 branch8900))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9945 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-939105739705868629177418663) (Tr.node
    (1050885677736006683375104430) branch9733 branch9735) (Tr.node (0) branch9936 branch9937))
    (Tr.node (0) (Tr.node (-803331546676979223863676377) branch9939 branch9737) (Tr.node (0)
    branch9940 branch9739))) (Tr.node (0) (Tr.node (1897684911196150528470892953) (Tr.node
    (1025780239439387309061494528) branch9942 branch9741) (Tr.node (0) branch9742 branch9743))
    (Tr.node (0) (Tr.node (1299584225709299571611898926) branch9944 branch9745) (Tr.node (0)
    branch9746 branch9533))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `666690287226001511715797433`. -/
def branch9946 : Tr ℤ :=
  (Tr.node (666690287226001511715797433) (Tr.node (-452005259697567389875082183) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node
    (0) branch6509 .nil)) (Tr.node (0) (Tr.node (-244937949052906596995427825) branch7503 .nil)
    (Tr.node (0) branch4914 branch8806))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7906 .nil)
    (Tr.node (0) branch5325 .nil)) (Tr.node (0) (Tr.node (-294117647058823529411764706)
    branch6920 .nil) (Tr.node (0) branch4936 branch8903))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-613010355657414480943892710`. -/
def branch9947 : Tr ℤ :=
  (Tr.node (-613010355657414480943892710) (Tr.node (-607638888888888888888888889) (Tr.node
    (289351851851851851851851853) (Tr.node (189393939393939393939393939) branch8281 .nil)
    (Tr.node (0) branch6319 .nil)) (Tr.node (0) (Tr.node (223214285714285714285714286) .nil .nil)
    (Tr.node (0) branch4749 branch9340))) (Tr.node (0) (Tr.node (379774305555555555555555556)
    (Tr.node (-220458553791887125220458553) branch7908 .nil) (Tr.node (0) branch5713 branch8951))
    (Tr.node (0) .nil (Tr.node (0) branch4746 branch8905))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `821552579365079365079365083`. -/
def branch9948 : Tr ℤ :=
  (Tr.node (821552579365079365079365083) (Tr.node (-456204379562043795620437957) (Tr.node (0)
    (Tr.node (241545893719806763285024154) branch8284 .nil) (Tr.node (0) branch6322 .nil))
    (Tr.node (0) (Tr.node (246710526315789473684210526) branch6833 .nil) (Tr.node (0) branch5338
    branch9342))) (Tr.node (0) (Tr.node (325520833333333333333333333) (Tr.node (0) branch7715
    .nil) (Tr.node (0) branch4951 .nil)) (Tr.node (0) (Tr.node (-318066157760814249363867684)
    .nil .nil) (Tr.node (0) branch4749 branch8910))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9949 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (319809941520467836257309942)
    (Tr.node (-274876305662451896646509070) branch5921 .nil) (Tr.node (0) branch5921 .nil))
    (Tr.node (0) (Tr.node (-262605042016806722689075630) branch7128 .nil) (Tr.node (0) branch4609
    .nil))) (Tr.node (0) (Tr.node (491898148148148148148148149) (Tr.node (0) branch6504 .nil)
    (Tr.node (0) branch5532 branch8359)) (Tr.node (0) (Tr.node (325520833333333333333333333)
    branch6514 .nil) (Tr.node (0) .nil branch8495))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9950 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-79365079365079365079365079) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `670372315592903828197945848`. -/
def branch9951 : Tr ℤ :=
  (Tr.node (670372315592903828197945848) (Tr.node (0) (Tr.node (310945273631840796019900497)
    (Tr.node (-161082474226804123711340206) branch7323 .nil) (Tr.node (0) branch6516 .nil))
    (Tr.node (0) (Tr.node (228937728937728937728937729) .nil .nil) (Tr.node (0) branch5340
    branch9539))) (Tr.node (0) (Tr.node (-390450691655510932619366354) (Tr.node
    (-282326369282891022021456804) branch7911 .nil) (Tr.node (0) .nil branch9950)) (Tr.node (0)
    (Tr.node (297619047619047619047619047) branch6925 .nil) (Tr.node (0) branch4528
    branch8912))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `814060433201058201058201061`. -/
def branch9952 : Tr ℤ :=
  (Tr.node (814060433201058201058201061) (Tr.node (-439110070257611241217798596) (Tr.node
    (-310614128505502307419240327) (Tr.node (0) branch8288 .nil) (Tr.node (0) branch6325 .nil))
    (Tr.node (0) (Tr.node (258264462809917355371900826) branch7309 .nil) .nil)) (Tr.node (0)
    (Tr.node (372023809523809523809523809) (Tr.node (-292911540714704159343878148) branch7913
    .nil) (Tr.node (0) branch5719 branch9120)) (Tr.node (0) (Tr.node
    (-313807531380753138075313808) branch6720 .nil) (Tr.node (0) .nil branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9953 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-458567112645662494605092794) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) branch8101 .nil) (Tr.node (0) branch5436 .nil))
    (Tr.node (0) (Tr.node (0) branch7132 .nil) (Tr.node (0) branch4817 branch9145))) (Tr.node (0)
    (Tr.node (-409915123456790123456790124) (Tr.node (-232774674115456238361266294) .nil .nil)
    (Tr.node (0) branch4724 branch9757)) (Tr.node (0) (Tr.node (0) branch5265 .nil) (Tr.node (0)
    branch4545 branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-742263332191389745346579880`. -/
def branch9954 : Tr ℤ :=
  (Tr.node (-742263332191389745346579880) (Tr.node (591856060606060606060606061) (Tr.node (0)
    (Tr.node (0) branch8290 .nil) (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node
    (-264270613107822410147991543) branch7312 .nil) (Tr.node (0) branch5146 branch9347)))
    (Tr.node (0) (Tr.node (-352022529441884280593958015) (Tr.node (280583613916947250280583613)
    branch7720 .nil) (Tr.node (0) branch5721 branch9759)) (Tr.node (0) (Tr.node (0) branch6722
    .nil) (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3197537375673853565068897701`. -/
def branch9955 : Tr ℤ :=
  (Tr.node (3197537375673853565068897701) (Tr.node (-1219295365119537399938370412) (Tr.node (0)
    (Tr.node (0) branch9946 branch9749) (Tr.node (0) branch9947 branch9750)) (Tr.node (0)
    (Tr.node (-691707693587392835513136270) branch9537 branch9752) (Tr.node (0) branch9948
    branch9949))) (Tr.node (0) (Tr.node (1569865521690327022759939342) (Tr.node
    (1006064653953908339873252159) branch9951 branch9754) (Tr.node (0) branch9952 branch9756))
    (Tr.node (0) (Tr.node (-875925014012167379456570177) branch9542 branch9953) (Tr.node (0)
    branch9954 branch9545))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9956 : Tr ℤ :=
  (Tr.node (0) (Tr.node (78320802005012531328320802) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1018931878306878306878306882`. -/
def branch9957 : Tr ℤ :=
  (Tr.node (-1018931878306878306878306882) (Tr.node (477430555555555555555555556) (Tr.node
    (329641350210970464135021097) (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0)
    branch6332 .nil)) (Tr.node (0) (Tr.node (-257025359835503769705277587) branch7316 .nil)
    (Tr.node (0) branch5346 branch8495))) (Tr.node (0) (Tr.node (-331644958996623251326579837)
    .nil (Tr.node (0) branch5727 branch9956)) (Tr.node (0) (Tr.node
    (-234962406015037593984962406) branch6934 .nil) (Tr.node (0) branch4757 branch8829))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9958 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-562277028075073677679540872) (Tr.node (-356125356125356125356125357)
    (Tr.node (-204248366013071895424836601) branch4764 .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) branch6925 .nil) (Tr.node (0) branch5151 branch9149))) (Tr.node
    (0) (Tr.node (0) (Tr.node (223214285714285714285714286) branch7519 .nil) (Tr.node (0)
    branch4560 .nil)) (Tr.node (0) (Tr.node (304383116883116883116883117) branch6527 .nil)
    (Tr.node (0) branch4551 branch8507))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-543284059279319942827051835`. -/
def branch9959 : Tr ℤ :=
  (Tr.node (-543284059279319942827051835) (Tr.node (567574786324786324786324787) (Tr.node
    (360576923076923076923076923) (Tr.node (0) branch8509 .nil) (Tr.node (0) branch6334 .nil))
    (Tr.node (0) (Tr.node (229779411764705882352941176) branch7318 .nil) (Tr.node (0) branch4675
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (250000000000000000000000000) branch7920 .nil)
    (Tr.node (0) branch5930 branch9120)) (Tr.node (0) (Tr.node (303398058252427184466019417)
    branch6936 .nil) (Tr.node (0) branch4949 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9960 : Tr ℤ :=
  (Tr.node (0) (Tr.node (101999184006527947776417788) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-631006370802289169636108414`. -/
def branch9961 : Tr ℤ :=
  (Tr.node (-631006370802289169636108414) (Tr.node (-578703703703703703703703705) (Tr.node
    (303819444444444444444444445) (Tr.node (-257864878803506962351727694) branch7335 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch7320 .nil) (Tr.node (0) .nil branch9355))) (Tr.node (0)
    (Tr.node (402462121212121212121212122) (Tr.node (247279920870425321463897131) .nil .nil)
    (Tr.node (0) branch5730 branch9960)) (Tr.node (0) (Tr.node (-320239111870196413321947054)
    branch6730 .nil) (Tr.node (0) branch4759 branch8711))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `736868212197159565580618213`. -/
def branch9962 : Tr ℤ :=
  (Tr.node (736868212197159565580618213) (Tr.node (536941580756013745704467355) (Tr.node (0)
    (Tr.node (226449275362318840579710144) branch8513 .nil) (Tr.node (0) branch6337 .nil))
    (Tr.node (0) (Tr.node (236742424242424242424242424) branch7523 .nil) (Tr.node (0) branch5351
    branch9552))) (Tr.node (0) (Tr.node (343946540880503144654088051) (Tr.node (0) branch7922
    .nil) (Tr.node (0) branch5935 branch9149)) (Tr.node (0) (Tr.node
    (288018433179723502304147466) .nil .nil) (Tr.node (0) branch4953 branch8924))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9963 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-313283208020050125313283209) (Tr.node
    (191717791411042944785276073) branch8298 .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (216262975778546712802768166) branch6504 .nil) (Tr.node (0) branch5354 branch9358)))
    (Tr.node (0) (Tr.node (318287037037037037037037038) (Tr.node (284090909090909090909090909)
    branch4759 .nil) (Tr.node (0) .nil branch8498)) (Tr.node (0) (Tr.node
    (-274122807017543859649122807) branch6734 .nil) (Tr.node (0) branch4762 branch8416))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9964 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-81221572449642625081221572) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-587861212861212861212861215`. -/
def branch9965 : Tr ℤ :=
  (Tr.node (-587861212861212861212861215) (Tr.node (471536351165980795610425242) (Tr.node (0)
    (Tr.node (241545893719806763285024154) branch8300 .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch7323 .nil) (Tr.node (0) branch4959 branch9360))) (Tr.node
    (0) (Tr.node (0) (Tr.node (-288850375505488157134604274) branch7925 .nil) (Tr.node (0)
    branch5938 branch9964)) (Tr.node (0) (Tr.node (-307629204265791632485643970) branch6174 .nil)
    (Tr.node (0) branch4764 branch8928))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9966 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-682043650793650793650793651) (Tr.node (-349301397205588822355289422)
    (Tr.node (0) branch8114 .nil) (Tr.node (0) branch6143 .nil)) (Tr.node (0) (Tr.node
    (-278396436525612472160356347) branch7142 .nil) (Tr.node (0) branch4675 branch9158)))
    (Tr.node (0) (Tr.node (363756613756613756613756614) (Tr.node (194704049844236760124610592)
    .nil .nil) (Tr.node (0) branch4966 branch9770)) (Tr.node (0) (Tr.node
    (343406593406593406593406593) branch6535 .nil) (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9967 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1599665911396848201608842737) (Tr.node (-1149656127631756862776145553)
    (Tr.node (-756874069231048636082961029) branch9547 branch9763) (Tr.node (0) branch9957
    branch9958)) (Tr.node (0) (Tr.node (-1665143872060904224646914711) branch9959 branch9765)
    (Tr.node (0) branch9961 branch9766))) (Tr.node (0) (Tr.node (1781713821478278773985866160)
    (Tr.node (-659194090214823867136466823) branch9962 branch9768) (Tr.node (0) branch9963
    branch9556)) (Tr.node (0) (Tr.node (1397670713708302343077135850) branch9965 branch9966)
    (Tr.node (0) branch9362 branch9558))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `595886502749247847287062977`. -/
def branch9968 : Tr ℤ :=
  (Tr.node (595886502749247847287062977) (Tr.node (0) (Tr.node (339059674502712477396021700)
    (Tr.node (-173611111111111111111111111) branch8521 .nil) .nil) (Tr.node (0) (Tr.node
    (203583061889250814332247557) branch7528 .nil) (Tr.node (0) branch5550 branch9560))) (Tr.node
    (0) (Tr.node (347222222222222222222222223) (Tr.node (0) branch7929 .nil) .nil) (Tr.node (0)
    (Tr.node (-274122807017543859649122807) branch6945 .nil) (Tr.node (0) branch4438
    branch8932))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `715939153439153439153439154`. -/
def branch9969 : Tr ℤ :=
  (Tr.node (715939153439153439153439154) (Tr.node (569661458333333333333333334) (Tr.node
    (-304771856495994427028909788) (Tr.node (237416904083570750237416904) branch5252 .nil)
    (Tr.node (0) branch6341 .nil)) (Tr.node (0) (Tr.node (-231481481481481481481481481)
    branch7331 .nil) (Tr.node (0) branch5359 .nil))) (Tr.node (0) (Tr.node
    (445156695156695156695156695) (Tr.node (-289855072463768115942028985) branch7931 .nil)
    (Tr.node (0) branch4724 branch9565)) (Tr.node (0) (Tr.node (0) branch6947 .nil) (Tr.node (0)
    .nil branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9970 : Tr ℤ :=
  (Tr.node (0) (Tr.node (652796495956873315363881403) (Tr.node (-351829513470044229995979092)
    (Tr.node (148809523809523809523809523) branch7962 .nil) (Tr.node (0) branch5169 .nil))
    (Tr.node (0) (Tr.node (244140625000000000000000000) .nil .nil) (Tr.node (0) branch5159
    .nil))) (Tr.node (0) (Tr.node (452898550724637681159420291) (Tr.node
    (225360576923076923076923077) branch7531 .nil) (Tr.node (0) branch5552 branch9775)) (Tr.node
    (0) (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4564 branch8720))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9971 : Tr ℤ :=
  (Tr.node (0) (Tr.node (97314130011677695601401323) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-623988979880699625922555861`. -/
def branch9972 : Tr ℤ :=
  (Tr.node (-623988979880699625922555861) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch8308 .nil)
    (Tr.node (0) branch6159 .nil)) (Tr.node (0) (Tr.node (0) branch7335 .nil) (Tr.node (0)
    branch5362 branch9176))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (245821042281219272369714847) branch7739 .nil) (Tr.node (0) branch5743 branch9971)) (Tr.node
    (0) (Tr.node (317258883248730964467005076) branch6425 .nil) (Tr.node (0) branch4773 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9973 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-508214981899192425508214984) (Tr.node (0) (Tr.node
    (251004016064257028112449799) branch8119 .nil) (Tr.node (0) branch5946 .nil)) (Tr.node (0)
    (Tr.node (-286478227654698242933537051) .nil .nil) (Tr.node (0) branch4966 branch9165)))
    (Tr.node (0) (Tr.node (397858796296296296296296298) (Tr.node (-208333333333333333333333333)
    .nil .nil) (Tr.node (0) branch5285 branch8674)) (Tr.node (0) (Tr.node
    (296208530805687203791469194) .nil .nil) (Tr.node (0) branch4568 branch8526))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9974 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-103199174406604747162022703) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `611772486772486772486772488`. -/
def branch9975 : Tr ℤ :=
  (Tr.node (611772486772486772486772488) (Tr.node (526094276094276094276094276) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) branch4905 .nil) (Tr.node (0) branch6542 .nil))
    (Tr.node (0) (Tr.node (0) branch7534 .nil) (Tr.node (0) branch5364 branch8393))) (Tr.node (0)
    (Tr.node (416666666666666666666666667) (Tr.node (234741784037558685446009389) .nil .nil)
    (Tr.node (0) branch5095 branch9974)) (Tr.node (0) (Tr.node (-297383029341792228390166534)
    branch6953 .nil) (Tr.node (0) branch4968 branch8938))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9976 : Tr ℤ :=
  (Tr.node (0) (Tr.node (78419071518193224592220828) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1067157186948853615520282190`. -/
def branch9977 : Tr ℤ :=
  (Tr.node (-1067157186948853615520282190) (Tr.node (-437062937062937062937062938) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node
    (0) (Tr.node (-186011904761904761904761905) branch7338 .nil) (Tr.node (0) branch4885
    branch9371))) (Tr.node (0) (Tr.node (0) (Tr.node (-204248366013071895424836601) branch7077
    .nil) (Tr.node (0) branch5746 branch9976)) (Tr.node (0) (Tr.node
    (-313283208020050125313283208) .nil .nil) (Tr.node (0) branch4776 branch8941))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9978 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2025486307422916508276385294) (Tr.node (0) (Tr.node
    (1000843502605720650833432791) branch9968 branch9774) (Tr.node (0) branch9969 branch9970))
    (Tr.node (0) (Tr.node (1205665679349889876205665681) branch9562 branch9777) (Tr.node (0)
    branch9972 branch9973))) (Tr.node (0) (Tr.node (-936500619114362121468755865) (Tr.node
    (998126679150527834738361057) branch9975 branch9779) (Tr.node (0) branch9977 branch9782))
    (Tr.node (0) (Tr.node (0) branch9783 branch9170) (Tr.node (0) branch9785 branch9569))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9979 : Tr ℤ :=
  (Tr.node (0) (Tr.node (522486772486772486772486775) (Tr.node (313620071684587813620071685)
    (Tr.node (239463601532567049808429118) branch8315 .nil) (Tr.node (0) branch5891 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch5167 .nil))) (Tr.node (0) (Tr.node
    (421626984126984126984126985) (Tr.node (251762336354481369587109768) branch7749 .nil)
    (Tr.node (0) branch5752 branch9221)) (Tr.node (0) (Tr.node (-328659070990359333917616126)
    branch5695 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9980 : Tr ℤ :=
  (Tr.node (0) (Tr.node (102082482645977950183748468) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9981 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (268075980392156862745098039) (Tr.node
    (-157828282828282828282828282) branch6934 .nil) (Tr.node (0) branch6352 .nil)) (Tr.node (0)
    (Tr.node (244140625000000000000000000) branch7345 .nil) (Tr.node (0) branch5372 .nil)))
    (Tr.node (0) (Tr.node (374700239808153477218225421) (Tr.node (-291205591147350029120559114)
    branch7943 .nil) (Tr.node (0) .nil branch9980)) (Tr.node (0) (Tr.node
    (-281531531531531531531531531) branch6962 .nil) (Tr.node (0) branch4782 branch8949))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9982 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-488628287135749822316986498) (Tr.node (365497076023391812865497076)
    (Tr.node (235849056603773584905660377) branch8537 .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) branch7347 .nil) (Tr.node (0) branch4724 branch9122)))
    (Tr.node (0) (Tr.node (0) (Tr.node (264550264550264550264550264) branch7945 .nil) (Tr.node
    (0) branch5958 branch8626)) (Tr.node (0) (Tr.node (-303152789005658852061438965) branch6964
    .nil) (Tr.node (0) branch4977 branch8951))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-591555763498994940042974979`. -/
def branch9983 : Tr ℤ :=
  (Tr.node (-591555763498994940042974979) (Tr.node (-491898148148148148148148149) (Tr.node
    (-376128385155466399197592779) (Tr.node (0) branch7544 .nil) (Tr.node (0) branch6356 .nil))
    (Tr.node (0) (Tr.node (217013888888888888888888889) branch7547 .nil) (Tr.node (0) branch5375
    branch9578))) (Tr.node (0) (Tr.node (-393612235717498875393612236) (Tr.node
    (-283286118980169971671388101) .nil .nil) (Tr.node (0) .nil branch8973)) (Tr.node (0)
    (Tr.node (-248015873015873015873015873) branch5436 .nil) (Tr.node (0) branch4981 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `754381613756613756613756618`. -/
def branch9984 : Tr ℤ :=
  (Tr.node (754381613756613756613756618) (Tr.node (0) (Tr.node (334224598930481283422459893)
    (Tr.node (-202922077922077922077922077) branch8321 .nil) (Tr.node (0) branch6358 .nil))
    (Tr.node (0) (Tr.node (0) branch6176 .nil) (Tr.node (0) branch5378 branch9383))) (Tr.node (0)
    (Tr.node (-351355820105820105820105821) (Tr.node (277777777777777777777777777) .nil .nil)
    (Tr.node (0) branch5757 branch8416)) (Tr.node (0) (Tr.node (-315391084945332211942809084)
    branch6759 .nil) (Tr.node (0) .nil branch8955))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9985 : Tr ℤ :=
  (Tr.node (0) (Tr.node (78027465667915106117353308) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `769600769600769600769600772`. -/
def branch9986 : Tr ℤ :=
  (Tr.node (769600769600769600769600772) (Tr.node (572344322344322344322344323) (Tr.node
    (323498964803312629399585921) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-253893026404874746106973595) branch5760 .nil) (Tr.node (0) branch5380
    branch9385))) (Tr.node (0) (Tr.node (378787878787878787878787879) (Tr.node (0) branch7949
    .nil) (Tr.node (0) branch5964 branch9985)) (Tr.node (0) (Tr.node
    (-307125307125307125307125307) branch6970 .nil) (Tr.node (0) .nil branch8957))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9987 : Tr ℤ :=
  (Tr.node (0) (Tr.node (537367724867724867724867725) (Tr.node (303819444444444444444444445)
    (Tr.node (0) branch8134 .nil) .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    branch7163 .nil) (Tr.node (0) branch5178 branch9185))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-233644859813084112149532711) branch7760 .nil) (Tr.node (0) branch5568 branch9531)) (Tr.node
    (0) (Tr.node (-260416666666666666666666667) branch6213 .nil) (Tr.node (0) branch4528
    branch8737))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9988 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1539009783478275809650195690) (Tr.node (-2139626276688850551162878481)
    (Tr.node (-743936050953594813243936054) branch9572 branch9979) (Tr.node (0) branch9981
    branch9789)) (Tr.node (0) (Tr.node (0) branch9982 branch9791) (Tr.node (0) branch9575
    branch9792))) (Tr.node (0) (Tr.node (-1155924284094270255118295525) (Tr.node
    (988651790461000987316776797) branch9983 branch9794) (Tr.node (0) branch9984 branch9796))
    (Tr.node (0) (Tr.node (-921011133446018819670753320) branch9986 branch9987) (Tr.node (0)
    branch9798 branch9189))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9989 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-425170068027210884353741499) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) branch8326 .nil) (Tr.node (0) branch5741 .nil))
    (Tr.node (0) (Tr.node (245098039215686274509803922) .nil .nil) (Tr.node (0) .nil
    branch9392))) (Tr.node (0) (Tr.node (364583333333333333333333334) (Tr.node
    (-205592105263157894736842105) branch7956 .nil) (Tr.node (0) branch4796 .nil)) (Tr.node (0)
    (Tr.node (-310173697270471464019851117) branch6563 .nil) (Tr.node (0) branch4642
    branch8963))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9990 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-103626943005181347150259067) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-624268524614146733962402167`. -/
def branch9991 : Tr ℤ :=
  (Tr.node (-624268524614146733962402167) (Tr.node (0) (Tr.node (347222222222222222222222222)
    (Tr.node (-171703296703296703296703296) branch8553 .nil) (Tr.node (0) branch6364 .nil))
    (Tr.node (0) (Tr.node (241312741312741312741312741) branch6504 .nil) (Tr.node (0) .nil
    branch9586))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (237416904083570750237416904) branch7958 .nil) (Tr.node (0) .nil branch9990)) (Tr.node (0)
    (Tr.node (301932367149758454106280193) branch6978 .nil) (Tr.node (0) branch4675 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9992 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-105019953791220331863053980) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `778716504522956135859361669`. -/
def branch9993 : Tr ℤ :=
  (Tr.node (778716504522956135859361669) (Tr.node (426136363636363636363636365) (Tr.node
    (276199494949494949494949495) (Tr.node (-257069408740359897172236503) branch8329 .nil)
    (Tr.node (0) branch6367 .nil)) (Tr.node (0) (Tr.node (-217013888888888888888888888)
    branch7356 .nil) .nil)) (Tr.node (0) (Tr.node (398836336336336336336336338) (Tr.node
    (270562770562770562770562770) branch6788 .nil) (Tr.node (0) .nil branch9992)) (Tr.node (0)
    (Tr.node (294348508634222919937205652) branch6769 .nil) (Tr.node (0) .nil branch8748))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9994 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-67640692640692640692640692) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-800367890211640211640211643`. -/
def branch9995 : Tr ℤ :=
  (Tr.node (-800367890211640211640211643) (Tr.node (-468643490115882753919563737) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) (Tr.node
    (0) branch6369 .nil)) (Tr.node (0) (Tr.node (0) branch7558 .nil) (Tr.node (0) branch5338
    branch9169))) (Tr.node (0) (Tr.node (-391498881431767337807606265) (Tr.node (0) branch7962
    .nil) (Tr.node (0) branch5976 branch9994)) (Tr.node (0) (Tr.node
    (260416666666666666666666667) branch6981 .nil) (Tr.node (0) branch4992 branch8430))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-678301399455245609091762940`. -/
def branch9996 : Tr ℤ :=
  (Tr.node (-678301399455245609091762940) (Tr.node (550176056338028169014084508) (Tr.node
    (-311277125578086090359302740) (Tr.node (191131498470948012232415902) branch8333 .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-258799171842650103519668737) .nil
    .nil) (Tr.node (0) branch4584 branch9398))) (Tr.node (0) (Tr.node
    (-336514929025942241801272639) (Tr.node (256147540983606557377049180) branch6833 .nil)
    (Tr.node (0) branch5768 branch9565)) (Tr.node (0) (Tr.node (0) branch6773 .nil) (Tr.node (0)
    branch4538 branch8967))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-570313116954907999684119089`. -/
def branch9997 : Tr ℤ :=
  (Tr.node (-570313116954907999684119089) (Tr.node (454695767195767195767195768) (Tr.node
    (277777777777777777777777778) (Tr.node (208855472013366750208855472) branch8336 .nil)
    (Tr.node (0) branch6373 .nil)) (Tr.node (0) (Tr.node (0) branch7359 .nil) (Tr.node (0)
    branch5389 branch9592))) (Tr.node (0) (Tr.node (0) (Tr.node (274122807017543859649122807)
    .nil .nil) (Tr.node (0) branch5979 branch8834)) (Tr.node (0) (Tr.node
    (292968750000000000000000000) branch5891 .nil) (Tr.node (0) branch4796 branch8969))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch9998 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-182748538011695906432748538) .nil .nil)
    (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node (230627306273062730627306273) branch7178
    .nil) (Tr.node (0) .nil branch9201))) (Tr.node (0) (Tr.node (434027777777777777777777779)
    (Tr.node (-233064014916096954630205096) branch5903 .nil) (Tr.node (0) .nil branch8744))
    (Tr.node (0) (Tr.node (-315656565656565656565656565) branch6063 .nil) (Tr.node (0) branch4606
    branch8753))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2428647752478885029315673724`. -/
def branch9999 : Tr ℤ :=
  (Tr.node (-2428647752478885029315673724) (Tr.node (0) (Tr.node (-833055245915019437510374735)
    (Tr.node (-817729585672169404226820497) branch9800 branch9391) (Tr.node (0) branch9989
    branch9801)) (Tr.node (0) (Tr.node (1043311535361973958465186541) branch9991 branch9802)
    (Tr.node (0) branch9993 branch9804))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1099390679982785245943140683) branch9995 branch9805) (Tr.node (0) branch9996 branch9200))
    (Tr.node (0) (Tr.node (1350528340600968407042732646) branch9997 branch9998) (Tr.node (0)
    branch9809 branch9594))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10000 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-103114044132810888843060424) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `584795321637426900584795322`. -/
def branch10001 : Tr ℤ :=
  (Tr.node (584795321637426900584795322) (Tr.node (533383534136546184738955824) (Tr.node
    (-371655104063429137760158573) (Tr.node (-153186274509803921568627450) branch8564 .nil)
    (Tr.node (0) branch6576 .nil)) (Tr.node (0) (Tr.node (-246548323471400394477317554) .nil
    .nil) (Tr.node (0) branch5392 branch8416))) (Tr.node (0) (Tr.node
    (-355113636363636363636363636) (Tr.node (-231481481481481481481481481) branch7968 .nil)
    (Tr.node (0) branch5983 branch10000)) (Tr.node (0) .nil (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10002 : Tr ℤ :=
  (Tr.node (0) (Tr.node (474147992530345471521942112) (Tr.node (354308390022675736961451247)
    (Tr.node (242954324586977648202137998) branch7586 .nil) (Tr.node (0) branch6187 .nil))
    (Tr.node (0) (Tr.node (224014336917562724014336917) branch7181 .nil) (Tr.node (0) .nil
    branch9402))) (Tr.node (0) (Tr.node (-366666666666666666666666667) (Tr.node
    (-197784810126582278481012658) branch7779 .nil) (Tr.node (0) branch5773 .nil)) (Tr.node (0)
    (Tr.node (-329815303430079155672823219) branch6779 .nil) (Tr.node (0) branch4801
    branch8758))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-647643709084387050488745407`. -/
def branch10003 : Tr ℤ :=
  (Tr.node (-647643709084387050488745407) (Tr.node (518837803320561941251596426) (Tr.node
    (-308641975308641975308641976) (Tr.node (244140625000000000000000000) branch8342 .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) branch7364 .nil) (Tr.node (0) .nil
    branch9404))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch6949 .nil) (Tr.node (0) branch5775
    branch9467)) (Tr.node (0) (Tr.node (0) branch5958 .nil) (Tr.node (0) branch4803
    branch8973))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10004 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-706845238095238095238095239) (Tr.node (337577160493827160493827161)
    (Tr.node (0) branch7335 .nil) (Tr.node (0) branch5375 .nil)) (Tr.node (0) (Tr.node
    (-282167042889390519187358916) branch7184 .nil) (Tr.node (0) branch5195 branch9205)))
    (Tr.node (0) (Tr.node (381944444444444444444444446) (Tr.node (-236593059936908517350157729)
    branch7565 .nil) (Tr.node (0) branch5020 branch9812)) (Tr.node (0) (Tr.node
    (248015873015873015873015873) .nil .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `725623582766439909297052158`. -/
def branch10005 : Tr ℤ :=
  (Tr.node (725623582766439909297052158) (Tr.node (-492831541218637992831541219) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) branch8345 .nil) (Tr.node (0) branch5130 .nil))
    (Tr.node (0) (Tr.node (232919254658385093167701863) branch6190 .nil) (Tr.node (0) .nil
    branch9597))) (Tr.node (0) (Tr.node (368265993265993265993265994) (Tr.node
    (214776632302405498281786941) branch7768 .nil) .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481482) .nil .nil) (Tr.node (0) branch5000 branch8975))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10006 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-450402713013988978380669778) (Tr.node (-343541421279937180997251669)
    (Tr.node (-192901234567901234567901234) branch8146 .nil) (Tr.node (0) branch6190 .nil))
    (Tr.node (0) (Tr.node (275330396475770925110132158) branch7186 .nil) (Tr.node (0) branch4501
    .nil))) (Tr.node (0) (Tr.node (-455729166666666666666666667) (Tr.node
    (224014336917562724014336917) branch7783 .nil) (Tr.node (0) branch5593 branch9814)) (Tr.node
    (0) (Tr.node (0) branch6782 .nil) (Tr.node (0) .nil branch8760))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10007 : Tr ℤ :=
  (Tr.node (0) (Tr.node (87627059235892043463021381) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10008 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) branch8347 .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-205592105263157894736842106)
    branch7367 .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node
    (320961718020541549953314661) (Tr.node (-297441998810232004759071980) branch7785 .nil)
    (Tr.node (0) .nil branch10007)) (Tr.node (0) (Tr.node (-297619047619047619047619047)
    branch6784 .nil) (Tr.node (0) branch4806 branch8762))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10009 : Tr ℤ :=
  (Tr.node (0) (Tr.node (86177180282661151327128576) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-602072310405643738977072312`. -/
def branch10010 : Tr ℤ :=
  (Tr.node (-602072310405643738977072312) (Tr.node (0) (Tr.node (314070351758793969849246231)
    (Tr.node (239234449760765550239234449) branch8055 .nil) (Tr.node (0) branch6383 .nil))
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5395
    .nil))) (Tr.node (0) (Tr.node (423441734417344173441734417) (Tr.node
    (248015873015873015873015873) branch7972 .nil) (Tr.node (0) branch5988 branch10009)) (Tr.node
    (0) (Tr.node (274122807017543859649122807) branch6993 .nil) (Tr.node (0) .nil branch8978))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10011 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-104144969797958758591960008) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-922481261022927689594356264`. -/
def branch10012 : Tr ℤ :=
  (Tr.node (-922481261022927689594356264) (Tr.node (-527033730158730158730158731) (Tr.node
    (284275503573749187784275504) (Tr.node (0) branch8350 .nil) (Tr.node (0) branch6075 .nil))
    (Tr.node (0) (Tr.node (-195312500000000000000000000) branch7372 .nil) (Tr.node (0) branch5399
    branch9407))) (Tr.node (0) (Tr.node (-413711583924349881796690308) (Tr.node
    (-289184499710815500289184499) branch6563 .nil) (Tr.node (0) branch5990 branch10011))
    (Tr.node (0) (Tr.node (307881773399014778325123152) branch6995 .nil) (Tr.node (0) branch4810
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10013 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-537754042426939623201305447) (Tr.node (0) (Tr.node
    (260416666666666666666666666) branch7925 .nil) (Tr.node (0) branch6194 .nil)) (Tr.node (0)
    (Tr.node (-278810408921933085501858736) branch5760 .nil) (Tr.node (0) branch5202 .nil)))
    (Tr.node (0) (Tr.node (-397169266320046216060080878) (Tr.node (-212585034013605442176870748)
    branch7573 .nil) (Tr.node (0) branch5395 branch9819)) (Tr.node (0) (Tr.node
    (300480769230769230769230769) .nil .nil) (Tr.node (0) .nil branch8766))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-697803941377992785581524875`. -/
def branch10014 : Tr ℤ :=
  (Tr.node (-697803941377992785581524875) (Tr.node (-487012987012987012987012988) (Tr.node
    (296409214092140921409214092) (Tr.node (248015873015873015873015873) branch8353 .nil)
    (Tr.node (0) branch6196 .nil)) (Tr.node (0) (Tr.node (0) branch7375 .nil) (Tr.node (0)
    branch4878 branch9409))) (Tr.node (0) (Tr.node (-420026881720430107526881720) (Tr.node
    (-300300300300300300300300300) .nil .nil) (Tr.node (0) branch5297 branch9821)) (Tr.node (0)
    (Tr.node (270562770562770562770562770) branch6791 .nil) (Tr.node (0) branch4813
    branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10015 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2489594324756868482728360528) (Tr.node (-1196580867535093877583335169)
    (Tr.node (0) branch10001 branch10002) (Tr.node (0) branch10003 branch10004)) (Tr.node (0)
    (Tr.node (1303106019731567977182012272) branch10005 branch10006) (Tr.node (0) branch10008
    branch9601))) (Tr.node (0) (Tr.node (1977553399212465695780066785) (Tr.node
    (-672785720940902709757837271) branch10010 branch9602) (Tr.node (0) branch9817 branch9818))
    (Tr.node (0) (Tr.node (1272793797316605166400432560) branch10012 branch10013) (Tr.node (0)
    branch10014 branch9607))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1804840882397495563991789931`. -/
def branch10016 : Tr ℤ :=
  (Tr.node (1804840882397495563991789931) (Tr.node (-4376647426000605741216006789) (Tr.node
    (-3324170030181869055119548169) (Tr.node (3707483619513743787066142781) branch9835
    branch9848) (Tr.node (0) branch9861 branch9871)) (Tr.node (0) (Tr.node
    (-2541679196190429666274190228) branch9882 branch9891) (Tr.node (0) branch9904 branch9918)))
    (Tr.node (0) (Tr.node (-3756315166693939055968999399) (Tr.node
    (-2456235032669868348016240201) branch9935 branch9945) (Tr.node (0) branch9955 branch9967))
    (Tr.node (0) (Tr.node (0) branch9978 branch9988) (Tr.node (0) branch9999 branch10015))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `616017803517803517803517806`. -/
def branch10017 : Tr ℤ :=
  (Tr.node (616017803517803517803517806) (Tr.node (-461154513888888888888888889) (Tr.node
    (347222222222222222222222222) (Tr.node (0) branch8357 .nil) (Tr.node (0) branch4413 .nil))
    (Tr.node (0) (Tr.node (234962406015037593984962406) branch7379 .nil) (Tr.node (0) branch4474
    branch8602))) (Tr.node (0) (Tr.node (405844155844155844155844156) (Tr.node
    (-279017857142857142857142857) branch7795 .nil) (Tr.node (0) branch5784 branch9385)) (Tr.node
    (0) (Tr.node (292740046838407494145199063) .nil .nil) (Tr.node (0) branch4817 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-597046544312169312169312173`. -/
def branch10018 : Tr ℤ :=
  (Tr.node (-597046544312169312169312173) (Tr.node (501543209876543209876543211) (Tr.node
    (285947712418300653594771243) (Tr.node (-252016129032258064516129032) branch8156 .nil)
    (Tr.node (0) branch6200 .nil)) (Tr.node (0) (Tr.node (0) branch6028 .nil) (Tr.node (0)
    branch4413 branch9218))) (Tr.node (0) (Tr.node (-382965686274509803921568627) (Tr.node
    (240847784200385356454720616) .nil .nil) (Tr.node (0) branch5786 branch9421)) (Tr.node (0)
    (Tr.node (-248015873015873015873015873) branch6402 .nil) (Tr.node (0) branch4623 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10019 : Tr ℤ :=
  (Tr.node (0) (Tr.node (399436090225563909774436092) (Tr.node (307665260196905766526019692)
    (Tr.node (0) branch6512 .nil) .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424)
    branch6425 .nil) (Tr.node (0) branch5013 branch8989))) (Tr.node (0) (Tr.node (0) (Tr.node
    (212585034013605442176870748) branch7581 .nil) (Tr.node (0) branch4560 branch8834)) (Tr.node
    (0) (Tr.node (-334821428571428571428571429) branch6325 .nil) (Tr.node (0) branch4408
    branch8581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `781525573192239858906525576`. -/
def branch10020 : Tr ℤ :=
  (Tr.node (781525573192239858906525576) (Tr.node (562050359712230215827338132) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) branch8159 .nil)
    (Tr.node (0) branch6203 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) .nil
    .nil) (Tr.node (0) branch5212 branch9221))) (Tr.node (0) (Tr.node
    (318287037037037037037037038) (Tr.node (-294811320754716981132075471) branch4966 .nil)
    (Tr.node (0) .nil branch8818)) (Tr.node (0) (Tr.node (0) branch6569 .nil) (Tr.node (0)
    branch4626 branch8774))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10021 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-102124183006535947712418300) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10022 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-354308390022675736961451247) (Tr.node
    (239463601532567049808429118) branch7018 .nil) (Tr.node (0) branch5411 branch10021)) (Tr.node
    (0) (Tr.node (274926686217008797653958944) branch4878 .nil) (Tr.node (0) .nil branch8991)))
    (Tr.node (0) (Tr.node (-421262254901960784313725491) (Tr.node (173611111111111111111111111)
    branch7385 .nil) (Tr.node (0) branch4703 .nil)) (Tr.node (0) (Tr.node
    (-355113636363636363636363636) branch6396 .nil) (Tr.node (0) branch4411 branch8359))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10023 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-331439393939393939393939395) (Tr.node (0) branch8162 .nil)
    (Tr.node (0) branch5999 .nil)) (Tr.node (0) (Tr.node (0) branch7006 .nil) (Tr.node (0)
    branch5016 branch9071))) (Tr.node (0) (Tr.node (347222222222222222222222223) (Tr.node
    (189393939393939393939393939) branch6026 .nil) (Tr.node (0) branch5607 branch9615)) (Tr.node
    (0) (Tr.node (329815303430079155672823218) branch6591 .nil) (Tr.node (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10024 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-567825814536340852130325815) (Tr.node (311609686609686609686609687)
    (Tr.node (251509054325955734406438631) .nil .nil) (Tr.node (0) branch5436 branch8498))
    (Tr.node (0) (Tr.node (0) branch7008 .nil) (Tr.node (0) branch5018 branch8995))) (Tr.node (0)
    (Tr.node (473484848484848484848484849) (Tr.node (-236742424242424242424242424) .nil .nil)
    (Tr.node (0) branch5338 branch9618)) (Tr.node (0) (Tr.node (-349813432835820895522388060)
    branch5856 .nil) (Tr.node (0) branch4413 branch8362))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `702908478206097253716301338`. -/
def branch10025 : Tr ℤ :=
  (Tr.node (702908478206097253716301338) (Tr.node (0) (Tr.node (-298838797814207650273224044)
    (Tr.node (-177556818181818181818181818) branch8166 .nil) (Tr.node (0) branch4528 .nil))
    (Tr.node (0) (Tr.node (0) branch7196 .nil) (Tr.node (0) branch5216 branch9421))) (Tr.node (0)
    (Tr.node (-405092592592592592592592593) (Tr.node (262054507337526205450733752) branch5501
    .nil) (Tr.node (0) .nil branch9832)) (Tr.node (0) (Tr.node (304136253041362530413625304)
    branch6800 .nil) (Tr.node (0) branch4820 branch8779))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10026 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-101132686084142394822006472) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10027 : Tr ℤ :=
  (Tr.node (0) (Tr.node (520033282130056323604710703) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6003 branch10026))
    (Tr.node (0) (Tr.node (-275735294117647058823529412) branch5760 .nil) (Tr.node (0) branch5020
    branch8998))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7122 .nil) (Tr.node (0) branch5409
    .nil)) (Tr.node (0) (Tr.node (-339673913043478260869565217) branch6176 .nil) (Tr.node (0)
    branch4415 branch8583))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10028 : Tr ℤ :=
  (Tr.node (0) (Tr.node (76828518746158574062692071) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10029 : Tr ℤ :=
  (Tr.node (0) (Tr.node (684087737659166230594802026) (Tr.node (-372023809523809523809523809)
    (Tr.node (-172176308539944903581267217) branch7986 .nil) (Tr.node (0) branch5157
    branch10028)) (Tr.node (0) (Tr.node (-289351851851851851851851852) .nil .nil) (Tr.node (0)
    branch4823 branch9001))) (Tr.node (0) (Tr.node (491352201257861635220125786) (Tr.node
    (231481481481481481481481482) branch6848 .nil) (Tr.node (0) branch5411 branch9424)) (Tr.node
    (0) .nil (Tr.node (0) branch4417 branch8365))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1594543526066262375510162214`. -/
def branch10030 : Tr ℤ :=
  (Tr.node (-1594543526066262375510162214) (Tr.node (0) (Tr.node (-860264067811053604522095487)
    (Tr.node (-1244611818899099600853986823) branch10017 branch9610) (Tr.node (0) branch10018
    branch9826)) (Tr.node (0) (Tr.node (-752131868497000075947444372) branch9828 branch10019)
    (Tr.node (0) branch10020 branch10022))) (Tr.node (0) (Tr.node (1549349670684977940307916108)
    (Tr.node (-675686442838698477796222160) branch9830 branch10023) (Tr.node (0) branch9617
    branch10024)) (Tr.node (0) (Tr.node (1157437393377546178904413207) branch10025 branch10027)
    (Tr.node (0) branch9834 branch10029))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10031 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-403685410334346504559270519) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) branch5813 .nil) (Tr.node (0) branch6006 .nil)) (Tr.node (0)
    (Tr.node (0) branch6934 .nil) (Tr.node (0) branch5025 branch9227))) (Tr.node (0) (Tr.node
    (419628751974723538704581359) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0)
    branch5275 branch8943)) (Tr.node (0) (Tr.node (-327797202797202797202797203) branch5464 .nil)
    (Tr.node (0) .nil branch8587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-623005089717046238785369225`. -/
def branch10032 : Tr ℤ :=
  (Tr.node (-623005089717046238785369225) (Tr.node (531462585034013605442176872) (Tr.node
    (279374201787994891443167306) (Tr.node (0) branch8171 .nil) (Tr.node (0) branch6213 .nil))
    (Tr.node (0) (Tr.node (-256147540983606557377049181) branch7202 .nil) (Tr.node (0) .nil
    branch9229))) (Tr.node (0) (Tr.node (303130511463844797178130513) (Tr.node
    (274725274725274725274725274) branch7253 .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0)
    (Tr.node (217013888888888888888888888) branch6049 .nil) (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10033 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-101626016260162601626016260) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10034 : Tr ℤ :=
  (Tr.node (0) (Tr.node (653108465608465608465608466) (Tr.node (0) (Tr.node
    (225225225225225225225225225) .nil .nil) (Tr.node (0) branch6009 branch10033)) (Tr.node (0)
    (Tr.node (-280688622754491017964071856) branch5422 .nil) (Tr.node (0) .nil branch8872)))
    (Tr.node (0) (Tr.node (456871345029239766081871345) (Tr.node (235404896421845574387947269)
    branch5880 .nil) (Tr.node (0) branch5415 branch9624)) (Tr.node (0) (Tr.node
    (325520833333333333333333333) .nil .nil) (Tr.node (0) branch4421 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-627158656672545561434450325`. -/
def branch10035 : Tr ℤ :=
  (Tr.node (-627158656672545561434450325) (Tr.node (454695767195767195767195768) (Tr.node
    (258569739952718676122931442) (Tr.node (-187687687687687687687687687) branch5209 .nil)
    (Tr.node (0) branch5869 .nil)) (Tr.node (0) (Tr.node (250501002004008016032064128) branch7204
    .nil) (Tr.node (0) branch4448 .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496)
    (Tr.node (274122807017543859649122807) branch7018 .nil) (Tr.node (0) branch5799 branch9837))
    (Tr.node (0) (Tr.node (290247678018575851393188855) .nil .nil) (Tr.node (0) .nil
    branch8783))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10036 : Tr ℤ :=
  (Tr.node (0) (Tr.node (601708074534161490683229816) (Tr.node (324074074074074074074074075)
    (Tr.node (-173611111111111111111111111) branch7196 .nil) (Tr.node (0) branch6011 .nil))
    (Tr.node (0) (Tr.node (228102189781021897810218978) .nil .nil) (Tr.node (0) branch5029
    branch8991))) (Tr.node (0) (Tr.node (347222222222222222222222223) (Tr.node
    (217013888888888888888888889) branch6547 .nil) (Tr.node (0) branch5417 branch9626)) (Tr.node
    (0) (Tr.node (0) branch5157 .nil) (Tr.node (0) branch4423 branch8590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-583906335522714833059660646`. -/
def branch10037 : Tr ℤ :=
  (Tr.node (-583906335522714833059660646) (Tr.node (0) (Tr.node (-375000000000000000000000000)
    (Tr.node (-173611111111111111111111111) branch5120 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5223
    branch9178))) (Tr.node (0) (Tr.node (-392025089605734767025089606) (Tr.node
    (-204248366013071895424836601) branch7811 .nil) (Tr.node (0) branch5801 branch9841)) (Tr.node
    (0) (Tr.node (0) branch6810 .nil) (Tr.node (0) branch4532 branch8787))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `786599361967009025832555249`. -/
def branch10038 : Tr ℤ :=
  (Tr.node (786599361967009025832555249) (Tr.node (0) (Tr.node (-311609686609686609686609687)
    (Tr.node (-255102040816326530612244897) branch7925 .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) branch7209 .nil) (Tr.node (0) branch5226 branch8806)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-293427230046948356807511737) branch6593 .nil) (Tr.node
    (0) branch5221 branch9843)) (Tr.node (0) (Tr.node (-314597315436241610738255034) branch5265
    .nil) (Tr.node (0) branch4640 branch8790))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10039 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-66773504273504273504273504) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10040 : Tr ℤ :=
  (Tr.node (0) (Tr.node (698953823953823953823953825) (Tr.node (-347222222222222222222222222)
    (Tr.node (0) branch7995 .nil) (Tr.node (0) branch4715 branch10039)) (Tr.node (0) (Tr.node
    (-223214285714285714285714286) branch7018 .nil) (Tr.node (0) branch4829 branch9013)))
    (Tr.node (0) (Tr.node (-415157004830917874396135267) (Tr.node (226449275362318840579710145)
    branch7398 .nil) (Tr.node (0) branch5422 .nil)) (Tr.node (0) (Tr.node
    (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10041 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-101296596434359805510534846) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10042 : Tr ℤ :=
  (Tr.node (0) (Tr.node (593734968734968734968734970) (Tr.node (328453453453453453453453455)
    (Tr.node (-268240343347639484978540772) branch7997 .nil) (Tr.node (0) .nil branch10041))
    (Tr.node (0) (Tr.node (-257201646090534979423868312) branch7021 .nil) (Tr.node (0) branch5033
    .nil))) (Tr.node (0) (Tr.node (454059829059829059829059830) (Tr.node
    (194099378881987577639751553) branch7595 .nil) (Tr.node (0) branch5425 .nil)) (Tr.node (0)
    (Tr.node (298566878980891719745222930) branch6407 .nil) (Tr.node (0) .nil branch8597))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10043 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-102627257799671592775041050) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10044 : Tr ℤ :=
  (Tr.node (0) (Tr.node (599371693121693121693121696) (Tr.node (-361689814814814814814814815)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5808 branch10043))
    (Tr.node (0) (Tr.node (0) branch6156 .nil) (Tr.node (0) branch4834 branch9016))) (Tr.node (0)
    (Tr.node (-440705128205128205128205129) (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4878
    branch9218)) (Tr.node (0) (Tr.node (-363372093023255813953488372) branch6410 .nil) (Tr.node
    (0) branch4429 branch8375))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10045 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1441292608833593037690092465) (Tr.node (1393159723580176990743254604)
    (Tr.node (-725337649679754942912837652) branch9428 branch10031) (Tr.node (0) branch10032
    branch10034)) (Tr.node (0) (Tr.node (0) branch10035 branch10036) (Tr.node (0) branch9839
    branch9840))) (Tr.node (0) (Tr.node (-1177891536292523491307928688) (Tr.node (0) branch10037
    branch9630) (Tr.node (0) branch10038 branch10040)) (Tr.node (0) (Tr.node
    (1293912584484097469597272238) branch9846 branch10042) (Tr.node (0) branch9633
    branch10044))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10046 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-102880658436213991769547325) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-475560594608213655832703454`. -/
def branch10047 : Tr ℤ :=
  (Tr.node (-475560594608213655832703454) (Tr.node (-520833333333333333333333333) (Tr.node
    (-367647058823529411764705883) (Tr.node (237191650853889943074003795) .nil .nil) (Tr.node (0)
    branch6413 .nil)) (Tr.node (0) (Tr.node (244618395303326810176125244) branch7404 .nil)
    (Tr.node (0) branch5278 .nil))) (Tr.node (0) (Tr.node (408496732026143790849673203) (Tr.node
    (0) branch7817 .nil) (Tr.node (0) branch5811 branch10046)) (Tr.node (0) (Tr.node
    (-293887147335423197492163009) .nil .nil) (Tr.node (0) .nil branch8744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10048 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-552868716931216931216931218) (Tr.node (-326980568011958146487294470)
    (Tr.node (195618153364632237871674491) branch8184 .nil) (Tr.node (0) branch6020 .nil))
    (Tr.node (0) (Tr.node (233208955223880597014925373) .nil .nil) (Tr.node (0) branch5037
    branch9241))) (Tr.node (0) (Tr.node (341021825396825396825396827) (Tr.node
    (-301204819277108433734939759) branch7599 .nil) (Tr.node (0) branch5621 branch9635)) (Tr.node
    (0) (Tr.node (0) branch5436 .nil) (Tr.node (0) branch4458 branch8602))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10049 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-422297297297297297297297300) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) (Tr.node (0) branch6225 .nil)) (Tr.node (0) (Tr.node
    (212585034013605442176870748) branch6897 .nil) (Tr.node (0) branch5020 branch9243))) (Tr.node
    (0) (Tr.node (-327380952380952380952380953) (Tr.node (0) branch7819 .nil) (Tr.node (0)
    branch5501 branch8995)) (Tr.node (0) (Tr.node (-309405940594059405940594059) branch6817 .nil)
    (Tr.node (0) branch4438 branch8644))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10050 : Tr ℤ :=
  (Tr.node (0) (Tr.node (98814229249011857707509881) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10051 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-546262808921036769138034962) (Tr.node (376506024096385542168674699)
    (Tr.node (0) branch6660 .nil) (Tr.node (0) .nil branch10050)) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) .nil .nil) (Tr.node (0) branch4705 branch9021))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-234962406015037593984962406) branch7367 .nil) (Tr.node (0) .nil
    branch8655)) (Tr.node (0) (Tr.node (315656565656565656565656565) branch6416 .nil) (Tr.node
    (0) branch4433 branch8604))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10052 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-416993720565149136577708009) (Tr.node (311609686609686609686609687)
    (Tr.node (252525252525252525252525252) branch8006 .nil) (Tr.node (0) branch6026 .nil))
    (Tr.node (0) (Tr.node (0) branch7029 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-434027777777777777777777778) (Tr.node (215517241379310344827586207) branch6788
    .nil) (Tr.node (0) branch4686 branch9642)) (Tr.node (0) (Tr.node
    (316722972972972972972972973) branch6616 .nil) (Tr.node (0) .nil branch8608))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10053 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-575396825396825396825396827) (Tr.node (384378843788437884378843789)
    (Tr.node (-272331154684095860566448801) .nil .nil) (Tr.node (0) branch6028 branch9145))
    (Tr.node (0) (Tr.node (-283232628398791540785498489) branch7032 .nil) (Tr.node (0) branch4844
    branch8666))) (Tr.node (0) (Tr.node (374455337690631808278867104) (Tr.node (0) branch7412
    .nil) (Tr.node (0) branch5285 branch9645)) (Tr.node (0) (Tr.node
    (-252016129032258064516129032) branch5839 .nil) (Tr.node (0) branch4441 branch8384))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `685524575327206906154274576`. -/
def branch10054 : Tr ℤ :=
  (Tr.node (685524575327206906154274576) (Tr.node (-498188405797101449275362321) (Tr.node
    (285947712418300653594771243) (Tr.node (231910946196660482374768089) branch8193 .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) branch7223 .nil) (Tr.node (0) branch4867
    branch9441))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 branch9858)) (Tr.node
    (0) (Tr.node (254065040650406504065040650) branch6824 .nil) (Tr.node (0) branch4492
    branch8802))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10055 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539684) (Tr.node (301308539944903581267217631)
    (Tr.node (0) branch4764 .nil) (Tr.node (0) branch6031 branch8800)) (Tr.node (0) (Tr.node
    (-276548672566371681415929204) branch7034 .nil) (Tr.node (0) branch5045 branch8448)))
    (Tr.node (0) (Tr.node (0) (Tr.node (212585034013605442176870748) branch6209 .nil) (Tr.node
    (0) branch5436 branch8463)) (Tr.node (0) (Tr.node (340599455040871934604904632) branch5880
    .nil) (Tr.node (0) branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1944190101671664952194347789`. -/
def branch10056 : Tr ℤ :=
  (Tr.node (-1944190101671664952194347789) (Tr.node (2101373696404908052484766007) (Tr.node
    (1318581287789719606136042552) (Tr.node (1076649958228905597326649959) branch10047
    branch10048) (Tr.node (0) branch10049 branch10051)) (Tr.node (0) (Tr.node
    (1009656324543845766256632137) branch9852 branch9639) (Tr.node (0) branch9854 branch9641)))
    (Tr.node (0) (Tr.node (1494118671786215883651122613) (Tr.node (1053968570415938836991468574)
    branch9856 branch10052) (Tr.node (0) branch9857 branch10053)) (Tr.node (0) (Tr.node
    (-864399684880428334990036360) branch10054 branch10055) (Tr.node (0) branch9443
    branch9445))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10057 : Tr ℤ :=
  (Tr.node (0) (Tr.node (99522292993630573248407643) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-491152745251105906843611763`. -/
def branch10058 : Tr ℤ :=
  (Tr.node (-491152745251105906843611763) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) branch8389 .nil) (Tr.node (0) branch6243 .nil)) (Tr.node (0)
    (Tr.node (224820143884892086330935252) branch7416 .nil) (Tr.node (0) branch5244 branch8556)))
    (Tr.node (0) (Tr.node (-385802469135802469135802470) (Tr.node (-280898876404494382022471910)
    branch7061 .nil) (Tr.node (0) .nil branch10057)) (Tr.node (0) (Tr.node (0) branch6618 .nil)
    (Tr.node (0) branch4851 branch8806))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10059 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-714521919879062736205593350) (Tr.node (324074074074074074074074075)
    (Tr.node (203252032520325203252032520) branch7578 .nil) (Tr.node (0) branch5020 branch8800))
    (Tr.node (0) (Tr.node (-281531531531531531531531532) .nil .nil) (Tr.node (0) branch5050
    branch9035))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7419 .nil) (Tr.node (0) branch5441
    branch9651)) (Tr.node (0) (Tr.node (0) branch6430 .nil) (Tr.node (0) branch4448
    branch8393))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10060 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-482253086419753086419753087) (Tr.node (318552497451580020387359837)
    (Tr.node (-249500998003992015968063872) branch8395 .nil) (Tr.node (0) branch5536 .nil))
    (Tr.node (0) (Tr.node (237341772151898734177215190) branch7230 .nil) (Tr.node (0) .nil
    branch9448))) (Tr.node (0) (Tr.node (-402854511970534069981583794) (Tr.node
    (-178062678062678062678062678) branch7832 .nil) (Tr.node (0) branch4813 .nil)) (Tr.node (0)
    (Tr.node (264830508474576271186440678) branch6833 .nil) (Tr.node (0) branch4854
    branch8809))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10061 : Tr ℤ :=
  (Tr.node (0) (Tr.node (546647230320699708454810496) (Tr.node (315656565656565656565656566)
    (Tr.node (0) branch6833 .nil) (Tr.node (0) branch6037 branch9288)) (Tr.node (0) (Tr.node (0)
    branch7040 .nil) (Tr.node (0) .nil branch9037))) (Tr.node (0) (Tr.node
    (444932998324958123953098828) (Tr.node (223214285714285714285714286) .nil .nil) (Tr.node (0)
    branch5275 branch9653)) (Tr.node (0) (Tr.node (281531531531531531531531532) branch6626 .nil)
    (Tr.node (0) .nil branch8616))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `862544091710758377425044095`. -/
def branch10062 : Tr ℤ :=
  (Tr.node (862544091710758377425044095) (Tr.node (578703703703703703703703705) (Tr.node
    (-318413391557496360989810773) .nil (Tr.node (0) branch6237 .nil)) (Tr.node (0) (Tr.node
    (218531468531468531468531469) branch7232 .nil) (Tr.node (0) branch5249 branch9259))) (Tr.node
    (0) (Tr.node (-347222222222222222222222223) (Tr.node (-234962406015037593984962406)
    branch6367 .nil) (Tr.node (0) .nil branch9864)) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) branch5856 .nil) (Tr.node (0) branch4662 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10063 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-102375102375102375102375102) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10064 : Tr ℤ :=
  (Tr.node (0) (Tr.node (482804232804232804232804235) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) branch7581 .nil) (Tr.node (0) branch5037 branch10063))
    (Tr.node (0) (Tr.node (274122807017543859649122807) branch6325 .nil) (Tr.node (0) branch4856
    branch9040))) (Tr.node (0) (Tr.node (-430764411027568922305764411) (Tr.node
    (-224014336917562724014336917) branch7422 .nil) (Tr.node (0) branch4834 branch9451)) (Tr.node
    (0) (Tr.node (-359195402298850574712643678) .nil .nil) (Tr.node (0) branch4450 branch8397))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10065 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (359195402298850574712643678) (Tr.node
    (-182215743440233236151603498) branch8018 .nil) .nil) (Tr.node (0) (Tr.node
    (260416666666666666666666667) branch7044 .nil) (Tr.node (0) branch4642 branch8644))) (Tr.node
    (0) (Tr.node (-374455337690631808278867104) (Tr.node (-229217603911980440097799511)
    branch5880 .nil) (Tr.node (0) .nil branch9122)) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) branch6629 .nil) (Tr.node (0) branch4452 branch8618))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10066 : Tr ℤ :=
  (Tr.node (0) (Tr.node (661375661375661375661375663) (Tr.node (-362769485903814262023217248)
    (Tr.node (-210437710437710437710437710) branch6383 .nil) (Tr.node (0) branch6040 branch9120))
    (Tr.node (0) (Tr.node (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859
    .nil))) (Tr.node (0) (Tr.node (-492680180180180180180180181) (Tr.node
    (208333333333333333333333333) branch7426 .nil) (Tr.node (0) branch5278 branch8991)) (Tr.node
    (0) (Tr.node (326655052264808362369337979) branch6046 .nil) (Tr.node (0) .nil branch8401))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10067 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-532774838330393885949441507) (Tr.node (373357228195937873357228196)
    (Tr.node (-268817204301075268817204301) branch8021 .nil) (Tr.node (0) branch5532 branch8739))
    (Tr.node (0) (Tr.node (0) branch7047 .nil) (Tr.node (0) .nil branch9044))) (Tr.node (0)
    (Tr.node (369623655913978494623655916) (Tr.node (233644859813084112149532710) branch7204
    .nil) (Tr.node (0) branch5447 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947369)
    branch6300 .nil) (Tr.node (0) branch4456 branch8620))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-681944760892129313181944764`. -/
def branch10068 : Tr ℤ :=
  (Tr.node (-681944760892129313181944764) (Tr.node (0) (Tr.node (282622739018087855297157623)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) branch6046 .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7622 .nil) (Tr.node (0) branch5642
    branch9659)) (Tr.node (0) (Tr.node (-324394463667820069204152249) branch6597 .nil) (Tr.node
    (0) branch4668 branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10069 : Tr ℤ :=
  (Tr.node (0) (Tr.node (643700966976829045794563039) (Tr.node (-377806563039723661485319517)
    (Tr.node (0) branch7839 .nil) (Tr.node (0) branch5832 branch9819)) (Tr.node (0) (Tr.node
    (274122807017543859649122807) branch6843 .nil) (Tr.node (0) branch4528 branch8515))) (Tr.node
    (0) (Tr.node (-444121447028423772609819122) (Tr.node (-243506493506493506493506493) .nil
    .nil) (Tr.node (0) branch5449 branch9457)) (Tr.node (0) (Tr.node
    (-301932367149758454106280193) branch6438 .nil) (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10070 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2420615552516498062595262551) (Tr.node (-1127547355946530769261219681)
    (Tr.node (-1302015346526037315510999726) branch10058 branch9862) (Tr.node (0) branch9863
    branch10059)) (Tr.node (0) (Tr.node (-807220371756712608842934659) branch10060 branch10061)
    (Tr.node (0) branch10062 branch10064))) (Tr.node (0) (Tr.node (-1080201922831944840256050869)
    (Tr.node (-652602149312675628465102152) branch9866 branch10065) (Tr.node (0) branch9868
    branch10066)) (Tr.node (0) (Tr.node (0) branch9870 branch10067) (Tr.node (0) branch10068
    branch10069))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10071 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-67349137931034482758620689) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10072 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-449346405228758169934640524) (Tr.node (0) (Tr.node
    (-244379276637341153470185728) branch8407 .nil) (Tr.node (0) branch6441 .nil)) (Tr.node (0)
    (Tr.node (-244458930899608865710560626) branch5477 .nil) (Tr.node (0) branch5252
    branch9460))) (Tr.node (0) (Tr.node (-380765883376849434290687555) (Tr.node
    (209380234505862646566164154) .nil .nil) (Tr.node (0) branch4623 branch10071)) (Tr.node (0)
    (Tr.node (-211148648648648648648648649) .nil .nil) (Tr.node (0) branch4865 branch8822))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-603331244778613199665831248`. -/
def branch10073 : Tr ℤ :=
  (Tr.node (-603331244778613199665831248) (Tr.node (0) (Tr.node (325520833333333333333333333)
    (Tr.node (189107413010590015128593040) branch8208 .nil) (Tr.node (0) branch6247 .nil))
    (Tr.node (0) (Tr.node (-255102040816326530612244898) branch7240 .nil) (Tr.node (0) branch5259
    branch9269))) (Tr.node (0) (Tr.node (308019713261648745519713262) (Tr.node
    (-231481481481481481481481481) branch7843 .nil) (Tr.node (0) .nil branch9083)) (Tr.node (0)
    (Tr.node (308641975308641975308641975) branch6217 .nil) (Tr.node (0) .nil branch8824))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10074 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-101502233049127080795777507) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10075 : Tr ℤ :=
  (Tr.node (0) (Tr.node (612289186507936507936507938) (Tr.node (-325520833333333333333333334)
    (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch6049 branch10074))
    (Tr.node (0) (Tr.node (-279433681073025335320417287) branch7051 .nil) (Tr.node (0) branch4878
    branch9049))) (Tr.node (0) (Tr.node (376918859649122807017543861) (Tr.node (0) branch6156
    .nil) (Tr.node (0) .nil branch9664)) (Tr.node (0) (Tr.node (318877551020408163265306122)
    branch6443 .nil) (Tr.node (0) branch4462 branch8626))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-610208422708422708422708424`. -/
def branch10076 : Tr ℤ :=
  (Tr.node (-610208422708422708422708424) (Tr.node (542534722222222222222222223) (Tr.node
    (-294612794612794612794612795) (Tr.node (-248262164846077457795431976) branch8410 .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) branch6784 .nil) (Tr.node (0) branch5261
    branch9462))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) branch6949
    .nil) (Tr.node (0) branch5837 branch9490)) (Tr.node (0) (Tr.node
    (289351851851851851851851852) branch6848 .nil) (Tr.node (0) branch4867 branch8826))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10077 : Tr ℤ :=
  (Tr.node (0) (Tr.node (591422466422466422466422467) (Tr.node (-338360402165506573859242073)
    (Tr.node (0) branch8025 .nil) .nil) (Tr.node (0) (Tr.node (262605042016806722689075630)
    branch7053 .nil) (Tr.node (0) branch4977 branch9051))) (Tr.node (0) (Tr.node
    (419061302681992337164750958) (Tr.node (-230061349693251533742331288) branch6900 .nil)
    (Tr.node (0) branch5646 branch9667)) (Tr.node (0) (Tr.node (-277777777777777777777777777)
    branch6273 .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10078 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-102165917449938700449530036) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10079 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-506438006438006438006438008) (Tr.node (-347222222222222222222222222)
    (Tr.node (-274423710208562019758507135) branch6367 .nil) (Tr.node (0) branch5839
    branch10078)) (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4501
    branch9053))) (Tr.node (0) (Tr.node (0) (Tr.node (229779411764705882352941176) .nil .nil)
    (Tr.node (0) branch5454 .nil)) (Tr.node (0) (Tr.node (0) branch6445 .nil) (Tr.node (0)
    branch4467 branch8413))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `736139866574649183344835522`. -/
def branch10080 : Tr ℤ :=
  (Tr.node (736139866574649183344835522) (Tr.node (454695767195767195767195768) (Tr.node
    (-289351851851851851851851852) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch6256 .nil)) (Tr.node (0) (Tr.node (-252355316285329744279946164) branch5695 .nil)
    (Tr.node (0) branch5265 branch9467))) (Tr.node (0) (Tr.node (-372023809523809523809523810)
    (Tr.node (0) branch6817 .nil) (Tr.node (0) branch5844 branch9879)) (Tr.node (0) (Tr.node
    (-304878048780487804878048780) branch6470 .nil) (Tr.node (0) branch4874 branch8834))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10081 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-101173613921489275596924322) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10082 : Tr ℤ :=
  (Tr.node (0) (Tr.node (421626984126984126984126985) (Tr.node (324074074074074074074074075)
    (Tr.node (-267379679144385026737967914) branch7298 .nil) (Tr.node (0) .nil branch10081))
    (Tr.node (0) (Tr.node (-228937728937728937728937728) .nil .nil) (Tr.node (0) branch5066
    branch9058))) (Tr.node (0) (Tr.node (0) (Tr.node (202922077922077922077922078) branch7635
    .nil) (Tr.node (0) .nil branch9676)) (Tr.node (0) (Tr.node (-340290381125226860254083485)
    branch6450 .nil) (Tr.node (0) branch4471 branch8631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10083 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (399106002554278416347381865) (Tr.node
    (263713080168776371308016877) branch8034 .nil) (Tr.node (0) branch5847 branch9129)) (Tr.node
    (0) (Tr.node (267857142857142857142857143) branch5464 .nil) (Tr.node (0) .nil branch9061)))
    (Tr.node (0) (Tr.node (-435678073510773130544993663) (Tr.node (241779497098646034816247582)
    branch5120 .nil) (Tr.node (0) branch5458 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4474
    branch8419))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10084 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1286966504164877682199623473) (Tr.node (1327444202837144394072768145)
    (Tr.node (-785279998939146808820994286) branch10072 branch9663) (Tr.node (0) branch10073
    branch10075)) (Tr.node (0) (Tr.node (1150814747305975376150814751) branch10076 branch10077)
    (Tr.node (0) branch9669 branch10079))) (Tr.node (0) (Tr.node (1550181903398304029014717368)
    (Tr.node (978873717360559465822623722) branch9875 branch9876) (Tr.node (0) branch9878
    branch9674)) (Tr.node (0) (Tr.node (1255269624868963437158117411) branch10080 branch10082)
    (Tr.node (0) branch9678 branch10083))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-487159633501096915731062076`. -/
def branch10085 : Tr ℤ :=
  (Tr.node (-487159633501096915731062076) (Tr.node (424382716049382716049382717) (Tr.node
    (-369822485207100591715976331) (Tr.node (0) branch8422 .nil) (Tr.node (0) branch6453 .nil))
    (Tr.node (0) (Tr.node (0) branch7440 .nil) (Tr.node (0) branch5269 branch9471))) (Tr.node (0)
    (Tr.node (-408496732026143790849673202) (Tr.node (245098039215686274509803921) .nil .nil)
    (Tr.node (0) branch5392 branch9698)) (Tr.node (0) (Tr.node (-295275590551181102362204725)
    branch6859 .nil) (Tr.node (0) branch4878 branch8839))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10086 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) branch8221 .nil)
    (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (246710526315789473684210526) branch7250
    .nil) (Tr.node (0) branch5271 branch9282))) (Tr.node (0) (Tr.node
    (309684684684684684684684686) (Tr.node (-181159420289855072463768115) branch6233 .nil)
    (Tr.node (0) branch5658 branch9883)) (Tr.node (0) (Tr.node (-310945273631840796019900497)
    .nil .nil) (Tr.node (0) .nil branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10087 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-556835637480798771121351768) (Tr.node (337577160493827160493827161)
    (Tr.node (-270855904658721560130010834) branch6547 .nil) (Tr.node (0) branch6060 branch8674))
    (Tr.node (0) (Tr.node (-244140625000000000000000000) branch7063 .nil) (Tr.node (0) branch4528
    .nil))) (Tr.node (0) (Tr.node (-421626984126984126984126985) .nil (Tr.node (0) branch5461
    branch9683)) (Tr.node (0) (Tr.node (289351851851851851851851852) branch5265 .nil) (Tr.node
    (0) .nil branch8424))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `651241679467485919098822328`. -/
def branch10088 : Tr ℤ :=
  (Tr.node (651241679467485919098822328) (Tr.node (563959660297239915074309979) (Tr.node
    (274122807017543859649122807) (Tr.node (-162760416666666666666666666) .nil .nil) (Tr.node (0)
    branch4895 .nil)) (Tr.node (0) (Tr.node (240384615384615384615384615) .nil .nil) (Tr.node (0)
    branch4867 branch8583))) (Tr.node (0) (Tr.node (-401744719926538108356290175) (Tr.node
    (-285714285714285714285714285) .nil .nil) (Tr.node (0) .nil branch9885)) (Tr.node (0)
    (Tr.node (0) branch6861 .nil) (Tr.node (0) branch4880 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10089 : Tr ℤ :=
  (Tr.node (0) (Tr.node (95785440613026819923371647) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10090 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-443817878028404344193817879) (Tr.node (365497076023391812865497076)
    (Tr.node (221631205673758865248226950) branch8038 .nil) (Tr.node (0) branch6063 branch10089))
    (Tr.node (0) (Tr.node (-274524158125915080527086383) branch7065 .nil) .nil)) (Tr.node (0)
    (Tr.node (434027777777777777777777778) (Tr.node (-217013888888888888888888888) branch5880
    .nil) (Tr.node (0) branch4651 .nil)) (Tr.node (0) (Tr.node (294811320754716981132075471)
    branch6650 .nil) (Tr.node (0) branch4478 branch8636))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `888723544973544973544973546`. -/
def branch10091 : Tr ℤ :=
  (Tr.node (888723544973544973544973546) (Tr.node (-461822660098522167487684731) (Tr.node
    (339673913043478260869565217) (Tr.node (235404896421845574387947269) branch6524 .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) branch6817 .nil) (Tr.node (0) branch5275
    branch9285))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) branch6949
    .nil) (Tr.node (0) branch5660 branch9021)) (Tr.node (0) (Tr.node
    (-319420783645655877342419080) branch5449 .nil) (Tr.node (0) branch4686 branch8638))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10092 : Tr ℤ :=
  (Tr.node (0) (Tr.node (76734192756292203806015960) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10093 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-728818574213311055416318575) (Tr.node (-369198312236286919831223629)
    (Tr.node (0) branch8040 .nil) (Tr.node (0) .nil branch10092)) (Tr.node (0) (Tr.node
    (271739130434782608695652174) branch6470 .nil) (Tr.node (0) branch4882 branch9067))) (Tr.node
    (0) (Tr.node (389739229024943310657596373) (Tr.node (-173611111111111111111111111) branch7444
    .nil) (Tr.node (0) branch5464 branch8699)) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) branch5157 .nil) (Tr.node (0) branch4480 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10094 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-101999184006527947776417788) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10095 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-587139617751862649821833497) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) branch7586 .nil) (Tr.node (0) branch5642 branch10094))
    (Tr.node (0) (Tr.node (-217013888888888888888888889) branch6049 .nil) (Tr.node (0) branch4885
    branch9069))) (Tr.node (0) (Tr.node (461497890295358649789029536) (Tr.node
    (238095238095238095238095238) branch7448 .nil) (Tr.node (0) branch4955 branch8900)) (Tr.node
    (0) (Tr.node (322164948453608247422680413) .nil .nil) (Tr.node (0) branch4485 branch8430))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10096 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-662667410714285714285714287) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) branch8045 .nil) (Tr.node (0) branch4796 branch9073)) (Tr.node
    (0) (Tr.node (-277777777777777777777777778) .nil .nil) (Tr.node (0) branch4817 branch9071)))
    (Tr.node (0) (Tr.node (-393757159221076746849942728) (Tr.node (0) branch7651 .nil) (Tr.node
    (0) branch5469 branch9689)) (Tr.node (0) (Tr.node (0) branch6461 .nil) (Tr.node (0) .nil
    branch8642))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `934120602432005940777870607`. -/
def branch10097 : Tr ℤ :=
  (Tr.node (934120602432005940777870607) (Tr.node (446428571428571428571428573) (Tr.node
    (346068660022148394241417497) (Tr.node (-259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch6070 .nil)) (Tr.node (0) (Tr.node (242248062015503875968992248) branch5869 .nil)
    (Tr.node (0) .nil branch9292))) (Tr.node (0) (Tr.node (-354747162022703818369453046) (Tr.node
    (0) branch7653 .nil) (Tr.node (0) branch5667 branch9691)) (Tr.node (0) (Tr.node
    (269396551724137931034482759) branch6656 .nil) (Tr.node (0) branch4691 branch8644))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10098 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-102669404517453798767967145) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10099 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-552829274203320004846722405) (Tr.node (-289351851851851851851851853)
    (Tr.node (231481481481481481481481481) branch7859 .nil) (Tr.node (0) .nil branch10098))
    (Tr.node (0) (Tr.node (291375291375291375291375291) branch5449 .nil) (Tr.node (0) branch4609
    branch9073))) (Tr.node (0) (Tr.node (0) (Tr.node (-243190661478599221789883268) branch7451
    .nil) (Tr.node (0) branch5471 branch9479)) (Tr.node (0) (Tr.node
    (347222222222222222222222222) branch5930 .nil) (Tr.node (0) .nil branch8435))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10100 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1532103329380072060020337605) (Tr.node (-936287885973202469165125124)
    (Tr.node (966137856214610600575512860) branch10085 branch9682) (Tr.node (0) branch10086
    branch10087)) (Tr.node (0) (Tr.node (0) branch10088 branch10090) (Tr.node (0) branch10091
    branch10093))) (Tr.node (0) (Tr.node (0) (Tr.node (986543457760563023720918461) branch9287
    branch9687) (Tr.node (0) branch9889 branch10095)) (Tr.node (0) (Tr.node
    (-808647482333297915897679065) branch9890 branch10096) (Tr.node (0) branch10097
    branch10099))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-479365079365079365079365081`. -/
def branch10101 : Tr ℤ :=
  (Tr.node (-479365079365079365079365081) (Tr.node (523915187376725838264299803) (Tr.node
    (-274122807017543859649122807) (Tr.node (183553597650513950073421439) branch8438 .nil)
    (Tr.node (0) branch6466 .nil)) (Tr.node (0) (Tr.node (-195312500000000000000000000) .nil
    .nil) (Tr.node (0) branch5474 branch9482))) (Tr.node (0) (Tr.node
    (-382764654418197725284339458) (Tr.node (-279955207166853303471444568) branch6817 .nil)
    (Tr.node (0) branch5859 branch9083)) (Tr.node (0) (Tr.node (0) branch6869 .nil) (Tr.node (0)
    branch4891 branch8851))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10102 : Tr ℤ :=
  (Tr.node (0) (Tr.node (515611946532999164578111947) (Tr.node (350729517396184062850729517)
    (Tr.node (252525252525252525252525252) branch7783 .nil) .nil) (Tr.node (0) (Tr.node
    (-267475035663338088445078459) branch7073 .nil) (Tr.node (0) .nil branch9178))) (Tr.node (0)
    (Tr.node (400641025641025641025641026) (Tr.node (165343915343915343915343915) branch7657
    .nil) (Tr.node (0) branch5344 .nil)) (Tr.node (0) (Tr.node (312500000000000000000000000)
    branch6660 .nil) (Tr.node (0) branch4694 branch8648))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `747721928277483833039388597`. -/
def branch10103 : Tr ℤ :=
  (Tr.node (747721928277483833039388597) (Tr.node (-424208144796380090497737558) (Tr.node
    (-305730258560447239692522712) (Tr.node (-182748538011695906432748538) branch7811 .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) branch7259 .nil) (Tr.node (0) branch5285
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) branch7561 .nil)
    (Tr.node (0) .nil branch9892)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6871
    .nil) (Tr.node (0) branch4696 branch8853))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10104 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-71592210767468499427262313) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10105 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-663442460317460317460317461) (Tr.node (325520833333333333333333334)
    (Tr.node (0) branch7345 .nil) (Tr.node (0) branch6075 branch10104)) (Tr.node (0) (Tr.node (0)
    branch7075 .nil) (Tr.node (0) branch5081 branch9077))) (Tr.node (0) (Tr.node
    (374455337690631808278867104) (Tr.node (-235257214554579673776662484) branch7455 .nil)
    (Tr.node (0) branch5477 branch9695)) (Tr.node (0) (Tr.node (-300480769230769230769230769)
    branch5449 .nil) (Tr.node (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10106 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-438687035507844756399669697) (Tr.node (0) (Tr.node
    (257201646090534979423868312) branch6524 .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0)
    (Tr.node (-248015873015873015873015873) branch7077 .nil) (Tr.node (0) branch5084 .nil)))
    (Tr.node (0) (Tr.node (440505804311774461028192372) (Tr.node (-230627306273062730627306273)
    branch7426 .nil) (Tr.node (0) branch5479 branch8739)) (Tr.node (0) (Tr.node
    (315656565656565656565656565) branch6663 .nil) (Tr.node (0) .nil branch8650))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10107 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-513621524259822132162557697) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5865 branch9053)) (Tr.node (0)
    (Tr.node (250668449197860962566844920) branch7079 .nil) (Tr.node (0) branch4895 branch9079)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7458 .nil) (Tr.node (0) branch5482 branch9487))
    (Tr.node (0) (Tr.node (-357142857142857142857142857) branch6470 .nil) (Tr.node (0) branch4448
    branch8443))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-578915683082349749016415684`. -/
def branch10108 : Tr ℤ :=
  (Tr.node (-578915683082349749016415684) (Tr.node (424382716049382716049382717) (Tr.node
    (-374251497005988023952095808) (Tr.node (-246791707798617966436327739) branch8445 .nil)
    (Tr.node (0) branch5760 .nil)) (Tr.node (0) (Tr.node (247524752475247524752475247) branch5880
    .nil) .nil)) (Tr.node (0) (Tr.node (-361689814814814814814814815) (Tr.node
    (-282485875706214689265536723) branch7867 .nil) (Tr.node (0) branch5867 branch9899)) (Tr.node
    (0) (Tr.node (248015873015873015873015873) branch6875 .nil) (Tr.node (0) .nil branch8858))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `818017265385686438318017267`. -/
def branch10109 : Tr ℤ :=
  (Tr.node (818017265385686438318017267) (Tr.node (411184210526315789473684211) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) (Tr.node (0) branch6273 .nil)) (Tr.node
    (0) (Tr.node (239158163265306122448979592) branch6547 .nil) (Tr.node (0) branch4686
    branch9302))) (Tr.node (0) (Tr.node (318287037037037037037037038) (Tr.node (0) branch7869
    .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node (-244140625000000000000000000)
    branch6668 .nil) (Tr.node (0) branch4703 branch8666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10110 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-101916021198532409294741133) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10111 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-688932980599647266313932982) (Tr.node (-360082304526748971193415638)
    (Tr.node (257731958762886597938144329) branch8055 .nil) (Tr.node (0) .nil branch10110))
    (Tr.node (0) (Tr.node (283446712018140589569160997) branch6425 .nil) (Tr.node (0) branch4897
    branch9083))) (Tr.node (0) (Tr.node (0) (Tr.node (197784810126582278481012658) branch7462
    .nil) (Tr.node (0) .nil branch9262)) (Tr.node (0) (Tr.node (-351782363977485928705440900)
    branch6174 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10112 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-523088023088023088023088025) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) branch8057 .nil) (Tr.node (0) branch6083 .nil)) (Tr.node (0)
    (Tr.node (-276957163958641063515509601) branch7085 .nil) (Tr.node (0) branch5089
    branch8629))) (Tr.node (0) (Tr.node (-391069397042093287827076224) (Tr.node
    (-219298245614035087719298245) branch6470 .nil) (Tr.node (0) branch4891 branch9702)) (Tr.node
    (0) (Tr.node (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4495 branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2093278913855381888156664092`. -/
def branch10113 : Tr ℤ :=
  (Tr.node (-2093278913855381888156664092) (Tr.node (1988887426331465042404630470) (Tr.node
    (1356472601722700205783308866) (Tr.node (0) branch10101 branch10102) (Tr.node (0) branch10103
    branch10105)) (Tr.node (0) (Tr.node (-776553828454413249734887165) branch9896 branch10106)
    (Tr.node (0) branch9897 branch10107))) (Tr.node (0) (Tr.node (-1043853617330747996256984236)
    (Tr.node (-713932845263530467105442284) branch10108 branch9699) (Tr.node (0) branch10109
    branch10111)) (Tr.node (0) (Tr.node (0) branch9903 branch10112) (Tr.node (0) branch9705
    branch9493))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10114 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-410231660231660231660231663) (Tr.node (315656565656565656565656566)
    (Tr.node (253036437246963562753036437) branch8240 .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) branch7088 .nil) (Tr.node (0) branch4813 branch9307))) (Tr.node
    (0) (Tr.node (0) (Tr.node (-227272727272727272727272728) branch7666 .nil) (Tr.node (0)
    branch5678 branch8498)) (Tr.node (0) (Tr.node (0) branch5380 .nil) (Tr.node (0) branch4584
    branch8662))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10115 : Tr ℤ :=
  (Tr.node (0) (Tr.node (98270440251572327044025157) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10116 : Tr ℤ :=
  (Tr.node (0) (Tr.node (620039682539682539682539684) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) branch8061 .nil) (Tr.node (0) branch6070 branch10115))
    (Tr.node (0) (Tr.node (-281954887218045112781954887) branch6779 .nil) (Tr.node (0) .nil
    branch9092))) (Tr.node (0) (Tr.node (-407769869513641755634638199) (Tr.node
    (-205592105263157894736842105) .nil .nil) (Tr.node (0) branch5223 .nil)) (Tr.node (0)
    (Tr.node (328947368421052631578947369) branch6478 .nil) (Tr.node (0) branch4501
    branch8454))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10117 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-343137254901960784313725491) (Tr.node
    (200000000000000000000000000) branch6176 .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0)
    (Tr.node (240384615384615384615384615) branch7092 .nil) (Tr.node (0) branch4942 branch9095)))
    (Tr.node (0) (Tr.node (-385802469135802469135802470) (Tr.node (192901234567901234567901234)
    branch7670 .nil) (Tr.node (0) .nil branch8991)) (Tr.node (0) (Tr.node
    (-306372549019607843137254901) branch5768 .nil) (Tr.node (0) branch4503 branch8664))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10118 : Tr ℤ :=
  (Tr.node (0) (Tr.node (94984802431610942249240121) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10119 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-528617773143320588576063029) (Tr.node (-371077184054283290924512298)
    (Tr.node (-217013888888888888888888888) branch8064 .nil) (Tr.node (0) branch5880
    branch10118)) (Tr.node (0) (Tr.node (-239463601532567049808429118) branch6885 .nil) (Tr.node
    (0) branch4907 .nil))) (Tr.node (0) (Tr.node (500235404896421845574387948) (Tr.node
    (223214285714285714285714286) .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-359884836852207293666026872) branch5682 .nil) (Tr.node (0) .nil branch8457))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10120 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-63710499490316004077471967) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10121 : Tr ℤ :=
  (Tr.node (0) (Tr.node (641773032236949762722958602) (Tr.node (317028985507246376811594204)
    (Tr.node (205254515599343185550082101) branch7341 .nil) (Tr.node (0) branch5640 branch10120))
    (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-419719169719169719169719171) (Tr.node (230343980343980343980343981) branch7473 .nil)
    (Tr.node (0) branch5493 branch9506)) (Tr.node (0) (Tr.node (0) branch6482 .nil) (Tr.node (0)
    branch4406 branch8461))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10122 : Tr ℤ :=
  (Tr.node (0) (Tr.node (390625000000000000000000001) (Tr.node (324506749740394600207684320)
    (Tr.node (0) branch8249 .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0) (Tr.node
    (222156398104265402843601896) branch7274 .nil) (Tr.node (0) .nil branch9313))) (Tr.node (0)
    (Tr.node (303130511463844797178130513) (Tr.node (216637781629116117850953206) branch7178
    .nil) (Tr.node (0) branch5883 .nil)) (Tr.node (0) (Tr.node (256147540983606557377049181)
    branch6888 .nil) (Tr.node (0) branch4713 branch8874))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10123 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-101419878296146044624746450) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10124 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-536083998816918071576456671) (Tr.node (-349720223820943245403677059)
    (Tr.node (224014336917562724014336917) branch6233 .nil) (Tr.node (0) branch6046 branch10123))
    (Tr.node (0) (Tr.node (0) branch7097 .nil) (Tr.node (0) branch5102 branch8393))) (Tr.node (0)
    (Tr.node (434027777777777777777777777) (Tr.node (-234082397003745318352059925) .nil .nil)
    (Tr.node (0) branch5278 branch9120)) (Tr.node (0) (Tr.node (-344036697247706422018348624)
    .nil .nil) (Tr.node (0) branch4510 branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10125 : Tr ℤ :=
  (Tr.node (0) (Tr.node (99681020733652312599681020) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10126 : Tr ℤ :=
  (Tr.node (0) (Tr.node (584427146927146927146927149) (Tr.node (0) (Tr.node
    (262054507337526205450733752) branch7277 .nil) (Tr.node (0) .nil branch10125)) (Tr.node (0)
    (Tr.node (267094017094017094017094017) branch6891 .nil) (Tr.node (0) branch4867 branch9101)))
    (Tr.node (0) (Tr.node (409226190476190476190476192) (Tr.node (0) branch6476 .nil) (Tr.node
    (0) branch4959 branch9508)) (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil)
    (Tr.node (0) branch4335 branch8463))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10127 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2538864491148304018723208403) (Tr.node (0) (Tr.node
    (-663832294718721311519095455) branch9905 branch10114) (Tr.node (0) branch9908 branch10116))
    (Tr.node (0) (Tr.node (-826908673506876331009835507) branch9909 branch10117) (Tr.node (0)
    branch9911 branch10119))) (Tr.node (0) (Tr.node (-1401585319841502313970239391) (Tr.node
    (-1446949975497907828734896408) branch9913 branch9713) (Tr.node (0) branch9915 branch10121))
    (Tr.node (0) (Tr.node (-755281318281425717516375424) branch10122 branch10124) (Tr.node (0)
    branch9316 branch10126))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `793650793650793650793650796`. -/
def branch10128 : Tr ℤ :=
  (Tr.node (793650793650793650793650796) (Tr.node (390625000000000000000000001) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) branch6300 .nil) (Tr.node (0) branch6293 .nil))
    (Tr.node (0) (Tr.node (239463601532567049808429119) branch5695 .nil) (Tr.node (0) branch5309
    branch8498))) (Tr.node (0) (Tr.node (369385342789598108747044918) (Tr.node
    (217013888888888888888888888) branch7887 .nil) (Tr.node (0) branch5889 branch9920)) (Tr.node
    (0) (Tr.node (269396551724137931034482759) .nil .nil) (Tr.node (0) .nil branch8879))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10129 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (319809941520467836257309942) (Tr.node
    (-269541778975741239892183288) branch7581 .nil) (Tr.node (0) branch6098 branch9120)) (Tr.node
    (0) (Tr.node (-231481481481481481481481481) branch7100 .nil) (Tr.node (0) branch5108 .nil)))
    (Tr.node (0) (Tr.node (461154513888888888888888889) (Tr.node (223214285714285714285714286)
    branch7110 .nil) (Tr.node (0) branch5499 branch9720)) (Tr.node (0) (Tr.node
    (330687830687830687830687831) branch6489 .nil) (Tr.node (0) .nil branch8676))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-517869621643206548866926229`. -/
def branch10130 : Tr ℤ :=
  (Tr.node (-517869621643206548866926229) (Tr.node (-451807228915662650602409640) (Tr.node
    (294612794612794612794612795) (Tr.node (248015873015873015873015873) branch7911 .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) branch6784 .nil) (Tr.node (0) .nil
    branch8932))) (Tr.node (0) (Tr.node (0) (Tr.node (-294985250737463126843657817) branch7687
    .nil) (Tr.node (0) branch5693 branch9925)) (Tr.node (0) (Tr.node
    (-236742424242424242424242424) branch5436 .nil) (Tr.node (0) branch4722 branch8750))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10131 : Tr ℤ :=
  (Tr.node (0) (Tr.node (648458167989417989417989421) (Tr.node (-365039632874426366291197330)
    (Tr.node (0) branch8073 .nil) (Tr.node (0) branch5894 branch9149)) (Tr.node (0) (Tr.node
    (-286041189931350114416475972) branch5493 .nil) (Tr.node (0) branch4642 branch9108)))
    (Tr.node (0) (Tr.node (-488281250000000000000000000) (Tr.node (221369539551357733175914994)
    branch7482 .nil) (Tr.node (0) branch5501 branch9516)) (Tr.node (0) (Tr.node
    (-328947368421052631578947368) branch6491 .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10132 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-413585052549630206305955625) (Tr.node (289351851851851851851851853)
    (Tr.node (218722659667541557305336832) branch8259 .nil) (Tr.node (0) branch6104 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node
    (-434027777777777777777777778) (Tr.node (219298245614035087719298245) .nil .nil) (Tr.node (0)
    .nil branch9724)) (Tr.node (0) (Tr.node (-330396475770925110132158590) branch6098 .nil)
    (Tr.node (0) branch4724 branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10133 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) branch5891 .nil)
    (Tr.node (0) .nil branch8943)) (Tr.node (0) (Tr.node (246710526315789473684210526) branch6312
    .nil) (Tr.node (0) branch5114 branch9112))) (Tr.node (0) (Tr.node
    (-409958258795468097793679190) (Tr.node (-196540880503144654088050314) branch7485 .nil)
    (Tr.node (0) branch4929 branch9122)) (Tr.node (0) (Tr.node (-350140056022408963585434174)
    .nil .nil) (Tr.node (0) branch4441 branch8470))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `672949735449735449735449738`. -/
def branch10134 : Tr ℤ :=
  (Tr.node (672949735449735449735449738) (Tr.node (0) (Tr.node (-299145299145299145299145299)
    (Tr.node (218531468531468531468531468) branch8264 .nil) (Tr.node (0) branch6300 .nil))
    (Tr.node (0) (Tr.node (252016129032258064516129032) branch7285 .nil) (Tr.node (0) branch5318
    .nil))) (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node
    (-220458553791887125220458553) .nil .nil) (Tr.node (0) branch4938 branch9930)) (Tr.node (0)
    (Tr.node (289351851851851851851851852) branch6174 .nil) (Tr.node (0) .nil branch8886))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10135 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-63131313131313131313131313) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10136 : Tr ℤ :=
  (Tr.node (0) (Tr.node (617825255102040816326530614) (Tr.node (-344352617079889807162534436)
    (Tr.node (-189393939393939393939393939) branch8077 .nil) (Tr.node (0) branch5856
    branch10135)) (Tr.node (0) (Tr.node (-223214285714285714285714286) .nil .nil) (Tr.node (0)
    branch5116 branch9114))) (Tr.node (0) (Tr.node (-387760857304004512126339538) (Tr.node
    (-232198142414860681114551084) .nil .nil) (Tr.node (0) branch5506 branch9729)) (Tr.node (0)
    (Tr.node (0) branch6696 .nil) (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10137 : Tr ℤ :=
  (Tr.node (0) (Tr.node (93843843843843843843843843) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10138 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-534469630410589820183916126) (Tr.node (398089171974522292993630573)
    (Tr.node (-276701715550636413945766463) branch8077 .nil) (Tr.node (0) .nil branch10137))
    (Tr.node (0) (Tr.node (289351851851851851851851851) branch6176 .nil) (Tr.node (0) branch4923
    branch8416))) (Tr.node (0) (Tr.node (0) (Tr.node (211148648648648648648648649) branch7488
    .nil) (Tr.node (0) branch5508 .nil)) (Tr.node (0) (Tr.node (344669117647058823529411764)
    branch6495 .nil) (Tr.node (0) .nil branch8474))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2014982137999208418469033026`. -/
def branch10139 : Tr ℤ :=
  (Tr.node (-2014982137999208418469033026) (Tr.node (-1487137419217797437017396428) (Tr.node (0)
    (Tr.node (1048809813886568272533184815) branch9919 branch9719) (Tr.node (0) branch10128
    branch10129)) (Tr.node (0) (Tr.node (0) branch9924 branch9514) (Tr.node (0) branch10130
    branch10131))) (Tr.node (0) (Tr.node (1596351605122986924858777171) (Tr.node
    (1033653759217668992105082332) branch9519 branch10132) (Tr.node (0) branch9929 branch10133))
    (Tr.node (0) (Tr.node (-756227786057362038965701043) branch10134 branch10136) (Tr.node (0)
    branch9934 branch10138))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10140 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-84459459459459459459459459) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `546737213403880070546737215`. -/
def branch10141 : Tr ℤ :=
  (Tr.node (546737213403880070546737215) (Tr.node (-536151960784313725490196078) (Tr.node
    (-369458128078817733990147783) (Tr.node (0) branch7653 .nil) .nil) (Tr.node (0) (Tr.node
    (236742424242424242424242424) branch7491 .nil) (Tr.node (0) branch5511 branch9523))) (Tr.node
    (0) (Tr.node (365497076023391812865497076) (Tr.node (-217013888888888888888888888) branch7181
    .nil) (Tr.node (0) branch5903 branch10140)) (Tr.node (0) (Tr.node (0) branch6907 .nil)
    (Tr.node (0) branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10142 : Tr ℤ :=
  (Tr.node (0) (Tr.node (496031746031746031746031748) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) branch8267 .nil) (Tr.node (0) branch6109 .nil)) (Tr.node (0)
    (Tr.node (-268048606147248034310221587) branch7108 .nil) (Tr.node (0) branch5120
    branch9326))) (Tr.node (0) (Tr.node (334062196307094266277939748) (Tr.node
    (226449275362318840579710144) branch7696 .nil) (Tr.node (0) branch5701 branch9734)) (Tr.node
    (0) (Tr.node (272925764192139737991266376) .nil .nil) (Tr.node (0) branch4730 branch8683))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `797896110396110396110396113`. -/
def branch10143 : Tr ℤ :=
  (Tr.node (797896110396110396110396113) (Tr.node (-427107061503416856492027336) (Tr.node
    (-306694707325622152120574834) (Tr.node (231481481481481481481481481) branch8269 .nil)
    (Tr.node (0) branch6307 .nil)) (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0)
    branch5322 branch9328))) (Tr.node (0) (Tr.node (381645114942528735632183909) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch5703 branch8556)) (Tr.node (0)
    (Tr.node (292968750000000000000000000) branch6909 .nil) (Tr.node (0) branch4732
    branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-834986772486772486772486775`. -/
def branch10144 : Tr ℤ :=
  (Tr.node (-834986772486772486772486775) (Tr.node (-486553432413305024769992924) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) (Tr.node
    (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch7292 .nil) (Tr.node (0) branch5325
    branch9525))) (Tr.node (0) (Tr.node (-401192113709307657038055938) (Tr.node (0) branch7122
    .nil) (Tr.node (0) branch4724 branch9938)) (Tr.node (0) (Tr.node
    (-302663438256658595641646489) branch6911 .nil) (Tr.node (0) .nil branch8892))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10145 : Tr ℤ :=
  (Tr.node (0) (Tr.node (567920404876926616057050840) (Tr.node (-341130604288499025341130605)
    (Tr.node (0) branch8083 .nil) .nil) (Tr.node (0) (Tr.node (274122807017543859649122807)
    branch7112 .nil) (Tr.node (0) branch4560 branch9122))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) branch7699 .nil) (Tr.node (0) branch5508 branch9736)) (Tr.node
    (0) (Tr.node (-337533753375337533753375338) branch6703 .nil) (Tr.node (0) branch4524
    branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10146 : Tr ℤ :=
  (Tr.node (0) (Tr.node (98619329388560157790927021) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10147 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-519144336348637423906241113) (Tr.node (-361689814814814814814814815)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch5908 branch10146))
    (Tr.node (0) (Tr.node (239463601532567049808429119) branch7114 .nil) (Tr.node (0) .nil
    branch9125))) (Tr.node (0) (Tr.node (-428348909657320872274143303) (Tr.node
    (240384615384615384615384615) branch7496 .nil) (Tr.node (0) branch5515 .nil)) (Tr.node (0)
    (Tr.node (-279017857142857142857142857) branch6499 .nil) (Tr.node (0) branch4526
    branch8480))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10148 : Tr ℤ :=
  (Tr.node (0) (Tr.node (576636904761904761904761906) (Tr.node (-334864140834290088021431305)
    (Tr.node (0) branch6504 .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node
    (-195312500000000000000000000) branch7116 .nil) (Tr.node (0) branch5127 branch9071)))
    (Tr.node (0) (Tr.node (-372628726287262872628726288) (Tr.node (219298245614035087719298245)
    branch7703 .nil) (Tr.node (0) .nil branch9740)) (Tr.node (0) (Tr.node
    (332446808510638297872340425) branch6707 .nil) (Tr.node (0) branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10149 : Tr ℤ :=
  (Tr.node (0) (Tr.node (539434523809523809523809525) (Tr.node (-361420900454357703428335399)
    (Tr.node (238549618320610687022900763) branch8088 .nil) (Tr.node (0) branch5536 branch9964))
    (Tr.node (0) (Tr.node (0) branch7119 .nil) (Tr.node (0) branch4929 branch9129))) (Tr.node (0)
    (Tr.node (481204710144927536231884058) (Tr.node (229779411764705882352941176) .nil .nil)
    (Tr.node (0) branch5518 branch9529)) (Tr.node (0) (Tr.node (0) branch6502 .nil) (Tr.node (0)
    branch4528 branch8485))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10150 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-527886995776904033784767731) (Tr.node (-338203463203463203463203463)
    .nil (Tr.node (0) branch4938 branch9120)) (Tr.node (0) (Tr.node (266714082503556187766714082)
    branch7122 .nil) (Tr.node (0) branch5130 branch9132))) (Tr.node (0) (Tr.node
    (445156695156695156695156695) (Tr.node (0) branch7705 .nil) (Tr.node (0) branch5521
    branch9744)) (Tr.node (0) (Tr.node (312500000000000000000000000) branch6504 .nil) (Tr.node
    (0) branch4530 branch8693))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10151 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-376344086021505376344086022) (Tr.node
    (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch5914 branch9275)) (Tr.node (0)
    (Tr.node (279017857142857142857142857) .nil .nil) (Tr.node (0) branch4933 branch9071)))
    (Tr.node (0) (Tr.node (410692951015531660692951017) (Tr.node (202265372168284789644012945)
    branch5930 .nil) (Tr.node (0) branch5338 branch9120)) (Tr.node (0) (Tr.node (0) branch5130
    .nil) (Tr.node (0) branch4532 branch8488))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10152 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-838095638695767619076408562) (Tr.node
    (976480915831244778613199669) branch10141 branch10142) (Tr.node (0) branch10143 branch9937))
    (Tr.node (0) (Tr.node (-875170627136749338806205112) branch10144 branch10145) (Tr.node (0)
    branch9940 branch10147))) (Tr.node (0) (Tr.node (1816304702862817195137559620) (Tr.node
    (1025780239439387309061494528) branch9942 branch10148) (Tr.node (0) branch9742 branch10149))
    (Tr.node (0) (Tr.node (1299584225709299571611898926) branch9944 branch10150) (Tr.node (0)
    branch9746 branch10151))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `666690287226001511715797433`. -/
def branch10153 : Tr ℤ :=
  (Tr.node (666690287226001511715797433) (Tr.node (-452005259697567389875082183) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node
    (0) branch6509 .nil)) (Tr.node (0) (Tr.node (-244937949052906596995427825) branch7503 .nil)
    (Tr.node (0) branch4914 branch8806))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch7906 .nil)
    (Tr.node (0) branch5325 branch8995)) (Tr.node (0) (Tr.node (-294117647058823529411764706)
    branch6920 .nil) (Tr.node (0) branch4936 branch8903))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10154 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-400490011307953260459856769) (Tr.node (301932367149758454106280194)
    (Tr.node (228102189781021897810218978) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (192901234567901234567901234) branch6530 .nil) (Tr.node (0) branch5135 branch9338))) (Tr.node
    (0) (Tr.node (0) (Tr.node (289351851851851851851851851) branch7710 .nil) (Tr.node (0)
    branch5711 branch9748)) (Tr.node (0) (Tr.node (-326939843068875326939843069) branch6713 .nil)
    (Tr.node (0) branch4744 branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-613010355657414480943892710`. -/
def branch10155 : Tr ℤ :=
  (Tr.node (-613010355657414480943892710) (Tr.node (-549768518518518518518518519) (Tr.node
    (289351851851851851851851853) (Tr.node (189393939393939393939393939) branch8281 .nil)
    (Tr.node (0) branch6319 .nil)) (Tr.node (0) (Tr.node (223214285714285714285714286) .nil .nil)
    (Tr.node (0) branch4749 branch9340))) (Tr.node (0) (Tr.node (298394097222222222222222223)
    (Tr.node (-220458553791887125220458553) branch7908 .nil) (Tr.node (0) branch5713 branch8951))
    (Tr.node (0) .nil (Tr.node (0) branch4746 branch8905))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10156 : Tr ℤ :=
  (Tr.node (0) (Tr.node (504734057365636313004734058) (Tr.node (-347222222222222222222222222)
    (Tr.node (-270124257158292814694759589) branch7676 .nil) (Tr.node (0) branch6121 branch9122))
    (Tr.node (0) (Tr.node (-280059746079163554891710232) branch6337 .nil) (Tr.node (0) .nil
    branch9138))) (Tr.node (0) (Tr.node (444613821138211382113821139) (Tr.node
    (234962406015037593984962406) branch6176 .nil) (Tr.node (0) branch5528 .nil)) (Tr.node (0)
    (Tr.node (288018433179723502304147466) branch6512 .nil) (Tr.node (0) branch4536
    branch8699))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `668609457671957671957671959`. -/
def branch10157 : Tr ℤ :=
  (Tr.node (668609457671957671957671959) (Tr.node (442406692406692406692406694) (Tr.node
    (-295508274231678486997635935) (Tr.node (-248632521133764296369965191) branch8492 .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch6337 .nil) (Tr.node (0) branch5336 branch9536))) (Tr.node (0)
    (Tr.node (426912568306010928961748634) .nil (Tr.node (0) branch5919 .nil)) (Tr.node (0)
    (Tr.node (-217013888888888888888888889) branch6922 .nil) (Tr.node (0) branch4938
    branch8907))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10158 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (317719680464778503994190270) (Tr.node
    (-165343915343915343915343915) branch8095 .nil) (Tr.node (0) branch6123 .nil)) (Tr.node (0)
    (Tr.node (-273522975929978118161925602) branch6934 .nil) (Tr.node (0) branch5139
    branch9140))) (Tr.node (0) (Tr.node (430440771349862258953168045) (Tr.node
    (-230485556238475722188076214) branch7713 .nil) (Tr.node (0) .nil branch9751)) (Tr.node (0)
    (Tr.node (336021505376344086021505376) .nil .nil) (Tr.node (0) branch4538 branch8701))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10159 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-102228583111838069924350848) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10160 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (319809941520467836257309942)
    (Tr.node (-274876305662451896646509070) branch5921 .nil) (Tr.node (0) branch5921
    branch10159)) (Tr.node (0) (Tr.node (-262605042016806722689075630) branch7128 .nil) (Tr.node
    (0) branch4609 .nil))) (Tr.node (0) (Tr.node (491898148148148148148148149) (Tr.node (0)
    branch6504 .nil) (Tr.node (0) branch5532 branch8359)) (Tr.node (0) (Tr.node
    (325520833333333333333333333) branch6514 .nil) (Tr.node (0) .nil branch8495))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `727254877645502645502645506`. -/
def branch10161 : Tr ℤ :=
  (Tr.node (727254877645502645502645506) (Tr.node (-439110070257611241217798596) (Tr.node
    (-310614128505502307419240327) (Tr.node (0) branch8288 .nil) (Tr.node (0) branch6325 .nil))
    (Tr.node (0) (Tr.node (258264462809917355371900826) branch7309 .nil) .nil)) (Tr.node (0)
    (Tr.node (372023809523809523809523809) (Tr.node (-292911540714704159343878148) branch7913
    .nil) (Tr.node (0) branch5719 branch9120)) (Tr.node (0) (Tr.node
    (-313807531380753138075313808) branch6720 .nil) (Tr.node (0) .nil branch8371))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10162 : Tr ℤ :=
  (Tr.node (0) (Tr.node (76405867970660146699266503) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10163 : Tr ℤ :=
  (Tr.node (0) (Tr.node (691964285714285714285714287) (Tr.node (-359638306617344841759145088)
    (Tr.node (204248366013071895424836601) branch8099 .nil) (Tr.node (0) branch6128 branch10162))
    (Tr.node (0) .nil (Tr.node (0) .nil branch8371))) (Tr.node (0) (Tr.node
    (-412912912912912912912912913) (Tr.node (-186011904761904761904761905) branch7509 .nil)
    (Tr.node (0) branch5536 branch8699)) (Tr.node (0) (Tr.node (0) branch6519 .nil) (Tr.node (0)
    branch4542 branch8498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10164 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (321502057613168724279835391)
    (Tr.node (-250626566416040100250626566) .nil .nil) (Tr.node (0) branch6327 .nil)) (Tr.node
    (0) (Tr.node (210437710437710437710437710) branch5930 .nil) (Tr.node (0) .nil branch9541)))
    (Tr.node (0) (Tr.node (-407925407925407925407925409) (Tr.node (-201612903225806451612903225)
    branch7915 .nil) .nil) (Tr.node (0) (Tr.node (279017857142857142857142857) branch5921 .nil)
    (Tr.node (0) branch4942 branch8916))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10165 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-458567112645662494605092794) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) branch8101 .nil) (Tr.node (0) branch5436 branch8416))
    (Tr.node (0) (Tr.node (0) branch7132 .nil) (Tr.node (0) branch4817 branch9145))) (Tr.node (0)
    (Tr.node (-409915123456790123456790124) (Tr.node (-232774674115456238361266294) .nil .nil)
    (Tr.node (0) branch4724 branch9757)) (Tr.node (0) (Tr.node (0) branch5265 .nil) (Tr.node (0)
    branch4545 branch8704))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10166 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-102564102564102564102564102) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10167 : Tr ℤ :=
  (Tr.node (0) (Tr.node (614134542705971277399848831) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) branch7676 .nil) (Tr.node (0) branch5926 branch10166))
    (Tr.node (0) (Tr.node (277777777777777777777777778) branch5695 .nil) (Tr.node (0) branch4945
    .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778) (Tr.node
    (242248062015503875968992248) branch7513 .nil) (Tr.node (0) branch4749 branch9544)) (Tr.node
    (0) (Tr.node (-362318840579710144927536232) .nil .nil) (Tr.node (0) branch4441 branch8501))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3063414733469314808806003508`. -/
def branch10168 : Tr ℤ :=
  (Tr.node (3063414733469314808806003508) (Tr.node (-1300516937569180025019591984) (Tr.node (0)
    (Tr.node (0) branch10153 branch10154) (Tr.node (0) branch10155 branch10156)) (Tr.node (0)
    (Tr.node (-691707693587392835513136270) branch10157 branch10158) (Tr.node (0) branch9948
    branch10160))) (Tr.node (0) (Tr.node (1569865521690327022759939342) (Tr.node
    (1006064653953908339873252159) branch9951 branch9754) (Tr.node (0) branch10161 branch10163))
    (Tr.node (0) (Tr.node (-875925014012167379456570177) branch10164 branch10165) (Tr.node (0)
    branch9954 branch10167))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10169 : Tr ℤ :=
  (Tr.node (0) (Tr.node (101010101010101010101010101) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `620208400820645718604902281`. -/
def branch10170 : Tr ℤ :=
  (Tr.node (620208400820645718604902281) (Tr.node (-459251837007348029392117569) (Tr.node
    (355113636363636363636363636) (Tr.node (227479526842584167424931756) branch6788 .nil)
    (Tr.node (0) branch6524 .nil)) (Tr.node (0) (Tr.node (173611111111111111111111111) branch7516
    .nil) (Tr.node (0) branch5344 .nil))) (Tr.node (0) (Tr.node (413359788359788359788359789)
    (Tr.node (-281056773468240584598088813) branch7918 .nil) (Tr.node (0) branch5338
    branch10169)) (Tr.node (0) (Tr.node (277777777777777777777777778) branch6932 .nil) (Tr.node
    (0) .nil branch8921))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10171 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-101729399796541200406917599) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10172 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-562277028075073677679540872) (Tr.node (-356125356125356125356125357)
    (Tr.node (-204248366013071895424836601) branch4764 .nil) (Tr.node (0) .nil branch10171))
    (Tr.node (0) (Tr.node (281531531531531531531531531) branch6925 .nil) (Tr.node (0) branch5151
    branch9149))) (Tr.node (0) (Tr.node (0) (Tr.node (223214285714285714285714286) branch7519
    .nil) (Tr.node (0) branch4560 .nil)) (Tr.node (0) (Tr.node (304383116883116883116883117)
    branch6527 .nil) (Tr.node (0) branch4551 branch8507))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-543284059279319942827051835`. -/
def branch10173 : Tr ℤ :=
  (Tr.node (-543284059279319942827051835) (Tr.node (567574786324786324786324787) (Tr.node
    (280448717948717948717948718) (Tr.node (0) branch8509 .nil) (Tr.node (0) branch6334 .nil))
    (Tr.node (0) (Tr.node (229779411764705882352941176) branch7318 .nil) (Tr.node (0) branch4675
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (250000000000000000000000000) branch7920 .nil)
    (Tr.node (0) branch5930 branch9120)) (Tr.node (0) (Tr.node (303398058252427184466019417)
    branch6936 .nil) (Tr.node (0) branch4949 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10174 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-447745469869363674673409189) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch8106 .nil) (Tr.node (0) branch5095 branch9140)) (Tr.node
    (0) (Tr.node (0) branch6897 .nil) (Tr.node (0) branch5153 .nil))) (Tr.node (0) (Tr.node
    (363756613756613756613756614) (Tr.node (-212585034013605442176870748) branch7726 .nil)
    (Tr.node (0) branch5020 branch9122)) (Tr.node (0) (Tr.node (-338753387533875338753387534)
    .nil .nil) (Tr.node (0) branch4553 branch8709))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10175 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-427565392354124748490945677) (Tr.node (-336409073433294886582083814)
    (Tr.node (250000000000000000000000000) branch8111 .nil) (Tr.node (0) branch6098 .nil))
    (Tr.node (0) (Tr.node (271739130434782608695652173) branch5760 .nil) .nil)) (Tr.node (0)
    (Tr.node (-388340643274853801169590644) (Tr.node (200320512820512820512820513) branch7730
    .nil) (Tr.node (0) branch5733 branch9767)) (Tr.node (0) (Tr.node
    (277777777777777777777777778) branch6732 .nil) (Tr.node (0) .nil branch8713))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10176 : Tr ℤ :=
  (Tr.node (0) (Tr.node (100040016006402561024409763) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10177 : Tr ℤ :=
  (Tr.node (0) (Tr.node (617087112622826908541194257) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) (Tr.node (0) branch6140 branch10176))
    (Tr.node (0) (Tr.node (260416666666666666666666667) .nil .nil) (Tr.node (0) branch4955
    branch9156))) (Tr.node (0) (Tr.node (-418951858622790981109079830) (Tr.node (0) branch7525
    .nil) (Tr.node (0) branch5546 branch9555)) (Tr.node (0) (Tr.node
    (337837837837837837837837838) branch6533 .nil) (Tr.node (0) .nil branch8515))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10178 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-71839080459770114942528735) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10179 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-682043650793650793650793651) (Tr.node (-349301397205588822355289422)
    (Tr.node (0) branch8114 .nil) (Tr.node (0) branch6143 branch10178)) (Tr.node (0) (Tr.node
    (-278396436525612472160356347) branch7142 .nil) (Tr.node (0) branch4675 branch9158)))
    (Tr.node (0) (Tr.node (363756613756613756613756614) (Tr.node (194704049844236760124610592)
    .nil .nil) (Tr.node (0) branch4966 branch9770)) (Tr.node (0) (Tr.node
    (343406593406593406593406593) branch6535 .nil) (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10180 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-102732689541812204643517567) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10181 : Tr ℤ :=
  (Tr.node (0) (Tr.node (560791446208112874779541449) (Tr.node (357434640522875816993464053)
    (Tr.node (268528464017185821697099892) branch7903 .nil) (Tr.node (0) branch5940 branch10180))
    (Tr.node (0) (Tr.node (0) branch6942 .nil) (Tr.node (0) branch4959 branch9160))) (Tr.node (0)
    (Tr.node (0) (Tr.node (228937728937728937728937729) .nil .nil) (Tr.node (0) .nil branch9557))
    (Tr.node (0) (Tr.node (-365141187925998052580331061) branch4914 .nil) (Tr.node (0) branch4560
    branch8518))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10182 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1654305878317516876663482704) (Tr.node (-1049616111625354301751735790)
    (Tr.node (-658059839982036778375451148) branch10170 branch9763) (Tr.node (0) branch9957
    branch10172)) (Tr.node (0) (Tr.node (-1607273501690533854276544341) branch10173 branch10174)
    (Tr.node (0) branch9961 branch9766))) (Tr.node (0) (Tr.node (1843717789732247027954120128)
    (Tr.node (-659194090214823867136466823) branch9962 branch10175) (Tr.node (0) branch9963
    branch10177)) (Tr.node (0) (Tr.node (1313211254248842883617676391) branch9965 branch10179)
    (Tr.node (0) branch9362 branch10181))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10183 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-102859493931289858053898374) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `595886502749247847287062977`. -/
def branch10184 : Tr ℤ :=
  (Tr.node (595886502749247847287062977) (Tr.node (0) (Tr.node (339059674502712477396021700)
    (Tr.node (-173611111111111111111111111) branch8521 .nil) .nil) (Tr.node (0) (Tr.node
    (203583061889250814332247557) branch7528 .nil) (Tr.node (0) branch5550 branch9560))) (Tr.node
    (0) (Tr.node (347222222222222222222222223) (Tr.node (0) branch7929 .nil) (Tr.node (0) .nil
    branch10183)) (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6945 .nil) (Tr.node
    (0) branch4438 branch8932))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10185 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-398387701537307836520434948) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) (Tr.node (0) branch6147 .nil)) (Tr.node
    (0) (Tr.node (0) branch7329 .nil) (Tr.node (0) branch5157 branch9364))) (Tr.node (0) (Tr.node
    (337009803921568627450980393) (Tr.node (0) branch7736 .nil) (Tr.node (0) branch4878
    branch9773)) (Tr.node (0) (Tr.node (-326370757180156657963446475) branch6741 .nil) (Tr.node
    (0) branch4642 branch8718))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `715939153439153439153439154`. -/
def branch10186 : Tr ℤ :=
  (Tr.node (715939153439153439153439154) (Tr.node (488281250000000000000000001) (Tr.node
    (-304771856495994427028909788) (Tr.node (237416904083570750237416904) branch5252 .nil)
    (Tr.node (0) branch6341 .nil)) (Tr.node (0) (Tr.node (-231481481481481481481481481)
    branch7331 .nil) (Tr.node (0) branch5359 .nil))) (Tr.node (0) (Tr.node
    (378383190883190883190883191) (Tr.node (-289855072463768115942028985) branch7931 .nil)
    (Tr.node (0) branch4724 branch9565)) (Tr.node (0) (Tr.node (0) branch6947 .nil) (Tr.node (0)
    .nil branch8670))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10187 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-480433263452131376659678547) (Tr.node (315656565656565656565656565)
    (Tr.node (0) branch8524 .nil) (Tr.node (0) branch6343 .nil)) (Tr.node (0) (Tr.node
    (-249833444370419720186542305) branch5695 .nil) (Tr.node (0) .nil branch8498))) (Tr.node (0)
    (Tr.node (425170068027210884353741497) (Tr.node (213310580204778156996587030) branch7933
    .nil) (Tr.node (0) branch4566 .nil)) (Tr.node (0) (Tr.node (284090909090909090909090909)
    branch6949 .nil) (Tr.node (0) branch4963 branch8748))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10188 : Tr ℤ :=
  (Tr.node (0) (Tr.node (401549508692365835222978083) (Tr.node (-338753387533875338753387534)
    (Tr.node (-265251989389920424403183023) .nil .nil) (Tr.node (0) branch6151 .nil)) (Tr.node
    (0) (Tr.node (0) branch7147 .nil) (Tr.node (0) branch5162 branch9163))) (Tr.node (0) (Tr.node
    (-395275297619047619047619048) (Tr.node (-230202578268876611418047882) .nil .nil) (Tr.node
    (0) branch5741 branch8498)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6744
    .nil) (Tr.node (0) branch4566 branch8722))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-524466686887069052674148218`. -/
def branch10189 : Tr ℤ :=
  (Tr.node (-524466686887069052674148218) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch8308 .nil)
    (Tr.node (0) branch6159 .nil)) (Tr.node (0) (Tr.node (0) branch7335 .nil) (Tr.node (0)
    branch5362 branch9176))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (245821042281219272369714847) branch7739 .nil) (Tr.node (0) branch5743 branch9971)) (Tr.node
    (0) (Tr.node (317258883248730964467005076) branch6425 .nil) (Tr.node (0) branch4773 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10190 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-508214981899192425508214984) (Tr.node (0) (Tr.node
    (251004016064257028112449799) branch8119 .nil) (Tr.node (0) branch5946 branch9409)) (Tr.node
    (0) (Tr.node (-286478227654698242933537051) .nil .nil) (Tr.node (0) branch4966 branch9165)))
    (Tr.node (0) (Tr.node (397858796296296296296296298) (Tr.node (-208333333333333333333333333)
    .nil .nil) (Tr.node (0) branch5285 branch8674)) (Tr.node (0) (Tr.node
    (296208530805687203791469194) .nil .nil) (Tr.node (0) branch4568 branch8526))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10191 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-332573166096541239072595971) (Tr.node
    (-171703296703296703296703296) branch7962 .nil) (Tr.node (0) branch6153 .nil)) (Tr.node (0)
    (Tr.node (-269978401727861771058315335) branch6833 .nil) (Tr.node (0) .nil branch8816)))
    (Tr.node (0) (Tr.node (344094094094094094094094095) (Tr.node (-186011904761904761904761905)
    branch6998 .nil) (Tr.node (0) .nil branch9778)) (Tr.node (0) (Tr.node
    (-274122807017543859649122807) branch6748 .nil) (Tr.node (0) branch4589 branch8724))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10192 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-101853738032185781218170706) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10193 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-573485208036703053314348997) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) branch7172 .nil) (Tr.node (0) branch6156 branch10192))
    (Tr.node (0) (Tr.node (282805429864253393665158371) branch5760 .nil) (Tr.node (0) branch4597
    .nil))) (Tr.node (0) (Tr.node (-482253086419753086419753086) (Tr.node
    (227272727272727272727272728) branch6504 .nil) (Tr.node (0) branch5557 branch9781)) (Tr.node
    (0) (Tr.node (-350795135640785781103835360) branch5648 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10194 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539684) (Tr.node (369385342789598108747044917)
    (Tr.node (257997936016511867905056759) branch8124 .nil) (Tr.node (0) branch6159 branch8755))
    (Tr.node (0) (Tr.node (-276344878408253500368459838) branch6831 .nil) (Tr.node (0) .nil
    branch9169))) (Tr.node (0) (Tr.node (353652263374485596707818931) (Tr.node (0) branch7744
    .nil) (Tr.node (0) branch5559 .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333)
    branch6547 .nil) (Tr.node (0) branch4573 branch8726))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-731734774287965777327479458`. -/
def branch10195 : Tr ℤ :=
  (Tr.node (-731734774287965777327479458) (Tr.node (432027649769585253456221200) (Tr.node
    (303819444444444444444444445) (Tr.node (215331610680447889750215331) branch6547 .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) branch7341 .nil) (Tr.node (0) branch5164
    branch9375))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) branch7581
    .nil) (Tr.node (0) branch5288 branch9784)) (Tr.node (0) (Tr.node
    (301932367149758454106280193) .nil .nil) (Tr.node (0) branch4779 branch8728))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10196 : Tr ℤ :=
  (Tr.node (0) (Tr.node (76875768757687576875768757) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10197 : Tr ℤ :=
  (Tr.node (0) (Tr.node (691688712522045855379188714) (Tr.node (325520833333333333333333334)
    (Tr.node (0) branch7335 .nil) (Tr.node (0) branch5952 branch10196)) (Tr.node (0) (Tr.node
    (-217013888888888888888888889) branch6934 .nil) (Tr.node (0) branch4973 branch8735)))
    (Tr.node (0) (Tr.node (-436507936507936507936507937) (Tr.node (228658536585365853658536585)
    branch7539 .nil) (Tr.node (0) .nil branch9568)) (Tr.node (0) (Tr.node
    (361271676300578034682080924) branch6549 .nil) (Tr.node (0) branch4576 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10198 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1953647226963146393333856559) (Tr.node (0) (Tr.node
    (1000843502605720650833432791) branch10184 branch10185) (Tr.node (0) branch10186 branch9970))
    (Tr.node (0) (Tr.node (1124444106900247251124444109) branch10187 branch10188) (Tr.node (0)
    branch10189 branch10190))) (Tr.node (0) (Tr.node (-908589933308939473940845179) (Tr.node
    (998126679150527834738361057) branch9975 branch10191) (Tr.node (0) branch9977 branch10193))
    (Tr.node (0) (Tr.node (0) branch9783 branch10194) (Tr.node (0) branch10195 branch10197))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10199 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-64300411522633744855967078) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `682951025938830816879597369`. -/
def branch10200 : Tr ℤ :=
  (Tr.node (682951025938830816879597369) (Tr.node (-434027777777777777777777779) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) branch8532 .nil) (Tr.node (0) branch6552 .nil))
    (Tr.node (0) (Tr.node (-245901639344262295081967213) branch7542 .nil) (Tr.node (0) branch5370
    branch9571))) (Tr.node (0) (Tr.node (360082304526748971193415638) (Tr.node
    (210437710437710437710437710) branch7513 .nil) (Tr.node (0) branch4724 branch10199)) (Tr.node
    (0) (Tr.node (284090909090909090909090909) .nil .nil) (Tr.node (0) branch4584 branch8947))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10201 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-101688021151108399430547081) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10202 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-558637694560024657112035755) (Tr.node (380170316301703163017031630)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch6163 branch10201))
    (Tr.node (0) (Tr.node (-212585034013605442176870748) branch7155 .nil) (Tr.node (0) branch5169
    branch9176))) (Tr.node (0) (Tr.node (-405604719764011799410029500) (Tr.node (0) branch7544
    .nil) (Tr.node (0) .nil branch8995)) (Tr.node (0) (Tr.node (-348189415041782729805013928)
    branch6555 .nil) (Tr.node (0) branch4580 branch8535))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10203 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-488628287135749822316986498) (Tr.node (284275503573749187784275504)
    (Tr.node (235849056603773584905660377) branch8537 .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) branch7347 .nil) (Tr.node (0) branch4724 branch9122)))
    (Tr.node (0) (Tr.node (0) (Tr.node (264550264550264550264550264) branch7945 .nil) (Tr.node
    (0) branch5958 branch8626)) (Tr.node (0) (Tr.node (-303152789005658852061438965) branch6964
    .nil) (Tr.node (0) branch4977 branch8951))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10204 : Tr ℤ :=
  (Tr.node (0) (Tr.node (75757575757575757575757575) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10205 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606986215538847117794486216) (Tr.node (-325520833333333333333333333)
    (Tr.node (0) branch4764 .nil) (Tr.node (0) branch6166 branch10204)) (Tr.node (0) (Tr.node
    (-274725274725274725274725275) .nil .nil) (Tr.node (0) branch5171 branch9178))) (Tr.node (0)
    (Tr.node (-383863763260748185371300949) (Tr.node (202047413793103448275862069) branch5760
    .nil) (Tr.node (0) branch4914 branch9790)) (Tr.node (0) (Tr.node
    (337837837837837837837837837) branch5157 .nil) (Tr.node (0) branch4582 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10206 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-102354145342886386898669396) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10207 : Tr ℤ :=
  (Tr.node (0) (Tr.node (647941468253968253968253970) (Tr.node (347222222222222222222222223)
    (Tr.node (0) branch6900 .nil) (Tr.node (0) branch5961 branch10206)) (Tr.node (0) (Tr.node (0)
    branch6967 .nil) (Tr.node (0) branch4979 branch9181))) (Tr.node (0) (Tr.node
    (-506365740740740740740740741) (Tr.node (220070422535211267605633803) .nil .nil) (Tr.node (0)
    branch5565 branch9576)) (Tr.node (0) (Tr.node (-358851674641148325358851675) branch6557 .nil)
    (Tr.node (0) branch4584 branch8540))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10208 : Tr ℤ :=
  (Tr.node (0) (Tr.node (84430935494765281999324552) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10209 : Tr ℤ :=
  (Tr.node (0) (Tr.node (595238095238095238095238095) (Tr.node (303819444444444444444444445)
    (Tr.node (0) branch8134 .nil) (Tr.node (0) .nil branch10208)) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7163 .nil) (Tr.node (0) branch5178 branch9185)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-233644859813084112149532711) branch7760 .nil) (Tr.node
    (0) branch5568 branch9531)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6213
    .nil) (Tr.node (0) branch4528 branch8737))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `877160751673422238724382978`. -/
def branch10210 : Tr ℤ :=
  (Tr.node (877160751673422238724382978) (Tr.node (-616776315789473684210526317) (Tr.node
    (-323714391416944136145024047) (Tr.node (194704049844236760124610591) branch7676 .nil)
    (Tr.node (0) branch6170 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4703 branch9387)))
    (Tr.node (0) (Tr.node (-355297157622739018087855298) (Tr.node (289351851851851851851851851)
    branch7762 .nil) (Tr.node (0) branch5760 branch9040)) (Tr.node (0) (Tr.node (0) branch6159
    .nil) (Tr.node (0) .nil branch8739))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10211 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-459161953414826978045368854) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) branch7283 .nil) (Tr.node (0) branch5967 branch8416))
    (Tr.node (0) (Tr.node (254755434782608695652173913) branch5869 .nil) (Tr.node (0) .nil
    branch9188))) (Tr.node (0) (Tr.node (-443262411347517730496453901) (Tr.node
    (-223214285714285714285714285) branch7551 .nil) (Tr.node (0) branch5285 .nil)) (Tr.node (0)
    (Tr.node (0) branch6563 .nil) (Tr.node (0) branch4593 branch8547))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10212 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1415821734153862848873598550) (Tr.node (-2139626276688850551162878481)
    (Tr.node (-743936050953594813243936054) branch10200 branch9979) (Tr.node (0) branch9981
    branch10202)) (Tr.node (0) (Tr.node (0) branch10203 branch10205) (Tr.node (0) branch9575
    branch10207))) (Tr.node (0) (Tr.node (-1240383743553729714577754984) (Tr.node
    (988651790461000987316776797) branch9983 branch9794) (Tr.node (0) branch9984 branch9796))
    (Tr.node (0) (Tr.node (-820367011062766001635326589) branch9986 branch10209) (Tr.node (0)
    branch10210 branch10211))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10213 : Tr ℤ :=
  (Tr.node (0) (Tr.node (94268476621417797888386123) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `633129409171075837742504412`. -/
def branch10214 : Tr ℤ :=
  (Tr.node (633129409171075837742504412) (Tr.node (-453795379537953795379537955) (Tr.node
    (347222222222222222222222222) (Tr.node (-192901234567901234567901234) branch7768 .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) branch5903 .nil) (Tr.node (0) branch5572
    branch9584))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) branch7954
    .nil) (Tr.node (0) branch5970 branch10213)) (Tr.node (0) (Tr.node
    (245098039215686274509803922) branch6975 .nil) (Tr.node (0) branch4987 branch8961))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10215 : Tr ℤ :=
  (Tr.node (0) (Tr.node (549178004535147392290249435) (Tr.node (-328083989501312335958005250)
    .nil (Tr.node (0) branch6174 .nil)) (Tr.node (0) (Tr.node (-267665952890792291220556745) .nil
    .nil) (Tr.node (0) branch5182 branch9390))) (Tr.node (0) (Tr.node
    (-361689814814814814814814816) (Tr.node (-301750150875075437537718768) branch4759 .nil)
    (Tr.node (0) branch5764 .nil)) (Tr.node (0) (Tr.node (-284090909090909090909090909)
    branch6765 .nil) (Tr.node (0) branch4789 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10216 : Tr ℤ :=
  (Tr.node (0) (Tr.node (94232943837165473049378062) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10217 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (330687830687830687830687832) (Tr.node
    (-270416441319632233639805300) branch8138 .nil) (Tr.node (0) branch6176 branch10216))
    (Tr.node (0) (Tr.node (0) branch7167 .nil) (Tr.node (0) branch5184 branch9193))) (Tr.node (0)
    (Tr.node (466008771929824561403508772) .nil (Tr.node (0) branch5575 branch8834)) (Tr.node (0)
    (Tr.node (-346901017576318223866790010) branch6567 .nil) (Tr.node (0) branch4597
    branch8744))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-624268524614146733962402167`. -/
def branch10218 : Tr ℤ :=
  (Tr.node (-624268524614146733962402167) (Tr.node (0) (Tr.node (270061728395061728395061729)
    (Tr.node (-171703296703296703296703296) branch8553 .nil) (Tr.node (0) branch6364 .nil))
    (Tr.node (0) (Tr.node (241312741312741312741312741) branch6504 .nil) (Tr.node (0) .nil
    branch9586))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (237416904083570750237416904) branch7958 .nil) (Tr.node (0) .nil branch9990)) (Tr.node (0)
    (Tr.node (301932367149758454106280193) branch6978 .nil) (Tr.node (0) branch4675 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10219 : Tr ℤ :=
  (Tr.node (0) (Tr.node (76687116564417177914110429) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10220 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737158289241622574955908291) (Tr.node (393081761006289308176100629)
    (Tr.node (-179597701149425287356321839) branch6367 .nil) (Tr.node (0) branch4878
    branch10219)) (Tr.node (0) (Tr.node (-287356321839080459770114943) .nil .nil) (Tr.node (0)
    branch4990 branch9197))) (Tr.node (0) (Tr.node (402046783625730994152046785) (Tr.node
    (-240230621396540679051889814) branch6499 .nil) (Tr.node (0) branch5580 branch9589)) (Tr.node
    (0) (Tr.node (0) branch6569 .nil) (Tr.node (0) branch4601 branch8556))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10221 : Tr ℤ :=
  (Tr.node (0) (Tr.node (515109890109890109890109891) (Tr.node (357142857142857142857142857)
    (Tr.node (-263574064312071692145492883) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch7172 .nil) (Tr.node (0) branch5190 branch9396)))
    (Tr.node (0) (Tr.node (0) (Tr.node (214776632302405498281786942) branch7772 .nil) .nil)
    (Tr.node (0) (Tr.node (318336162988115449915110357) branch6771 .nil) (Tr.node (0) branch4764
    branch8750))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-579682070066685451300835919`. -/
def branch10222 : Tr ℤ :=
  (Tr.node (-579682070066685451300835919) (Tr.node (550176056338028169014084508) (Tr.node
    (-311277125578086090359302740) (Tr.node (191131498470948012232415902) branch8333 .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-258799171842650103519668737) .nil
    .nil) (Tr.node (0) branch4584 branch9398))) (Tr.node (0) (Tr.node
    (-336514929025942241801272639) (Tr.node (256147540983606557377049180) branch6833 .nil)
    (Tr.node (0) branch5768 branch9565)) (Tr.node (0) (Tr.node (0) branch6773 .nil) (Tr.node (0)
    branch4538 branch8967))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10223 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-581208914542247875581208917) (Tr.node (0) (Tr.node
    (227066303360581289736603088) branch7783 .nil) (Tr.node (0) branch6182 branch8938)) (Tr.node
    (0) (Tr.node (267857142857142857142857143) branch7175 .nil) (Tr.node (0) .nil branch8416)))
    (Tr.node (0) (Tr.node (-413359788359788359788359789) (Tr.node (237642585551330798479087452)
    branch6367 .nil) (Tr.node (0) branch4732 .nil)) (Tr.node (0) (Tr.node
    (-352112676056338028169014085) .nil .nil) (Tr.node (0) branch4604 branch8558))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10224 : Tr ℤ :=
  (Tr.node (0) (Tr.node (85470085470085470085470085) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10225 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-375375375375375375375375376) (Tr.node
    (256937307297019527235354573) branch6367 .nil) (Tr.node (0) branch5760 branch10224)) (Tr.node
    (0) (Tr.node (290697674418604651162790697) branch6985 .nil) .nil)) (Tr.node (0) (Tr.node
    (508860153256704980842911878) (Tr.node (-242718446601941747572815534) branch7561 .nil)
    (Tr.node (0) branch5275 branch9056)) (Tr.node (0) (Tr.node (-260416666666666666666666667)
    branch6573 .nil) (Tr.node (0) .nil branch8561))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2462007908632378499542993341`. -/
def branch10226 : Tr ℤ :=
  (Tr.node (-2462007908632378499542993341) (Tr.node (0) (Tr.node (-906154661119697800083474150)
    (Tr.node (-719343123649343745037524945) branch10214 branch10215) (Tr.node (0) branch9989
    branch10217)) (Tr.node (0) (Tr.node (1101181905732344328835556911) branch10218 branch9802)
    (Tr.node (0) branch9993 branch10220))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1012585124427229690387585128) branch9995 branch10221) (Tr.node (0) branch10222 branch10223))
    (Tr.node (0) (Tr.node (1268828994195739648872798006) branch9997 branch9998) (Tr.node (0)
    branch9809 branch10225))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10227 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-450402713013988978380669778) (Tr.node (-343541421279937180997251669)
    (Tr.node (-192901234567901234567901234) branch8146 .nil) (Tr.node (0) branch6190 branch8498))
    (Tr.node (0) (Tr.node (275330396475770925110132158) branch7186 .nil) (Tr.node (0) branch4501
    .nil))) (Tr.node (0) (Tr.node (-455729166666666666666666667) (Tr.node
    (224014336917562724014336917) branch7783 .nil) (Tr.node (0) branch5593 branch9814)) (Tr.node
    (0) (Tr.node (0) branch6782 .nil) (Tr.node (0) .nil branch8760))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10228 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628306878306878306878306880) (Tr.node (397582697201017811704834605)
    (Tr.node (-276395798783858485351022664) .nil .nil) (Tr.node (0) branch4966 branch10125))
    (Tr.node (0) (Tr.node (-289128758673862760215882806) branch6991 .nil) (Tr.node (0) branch4764
    branch9208))) (Tr.node (0) (Tr.node (479714912280701754385964913) (Tr.node (0) branch7568
    .nil) (Tr.node (0) branch5595 branch9600)) (Tr.node (0) (Tr.node
    (-360230547550432276657060518) branch5760 .nil) (Tr.node (0) branch4611 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10229 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-625206679894179894179894181) (Tr.node (-260416666666666666666666668)
    (Tr.node (198412698412698412698412698) branch8149 .nil) .nil) (Tr.node (0) (Tr.node
    (-272331154684095860566448802) .nil .nil) (Tr.node (0) branch5199 branch8359))) (Tr.node (0)
    (Tr.node (-376299945265462506841817189) (Tr.node (191131498470948012232415902) branch6962
    .nil) (Tr.node (0) branch5252 .nil)) (Tr.node (0) (Tr.node (0) branch6786 .nil) (Tr.node (0)
    branch4613 branch8764))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10230 : Tr ℤ :=
  (Tr.node (0) (Tr.node (89285714285714285714285714) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10231 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-501180864502663810622288132) (Tr.node (-364128173116937161880982106)
    (Tr.node (264550264550264550264550264) branch8151 .nil) (Tr.node (0) .nil branch10230))
    (Tr.node (0) (Tr.node (0) branch5436 .nil) (Tr.node (0) branch5003 branch8779))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-239005736137667304015296367) branch7571 .nil) (Tr.node (0) branch5598
    branch9604)) (Tr.node (0) (Tr.node (-354777672658467360454115421) branch6580 .nil) (Tr.node
    (0) branch4616 branch8571))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-922481261022927689594356264`. -/
def branch10232 : Tr ℤ :=
  (Tr.node (-922481261022927689594356264) (Tr.node (-465029761904761904761904763) (Tr.node
    (284275503573749187784275504) (Tr.node (0) branch8350 .nil) (Tr.node (0) branch6075 .nil))
    (Tr.node (0) (Tr.node (-195312500000000000000000000) branch7372 .nil) (Tr.node (0) branch5399
    branch9407))) (Tr.node (0) (Tr.node (-325059101654846335697399528) (Tr.node
    (-289184499710815500289184499) branch6563 .nil) (Tr.node (0) branch5990 branch10011))
    (Tr.node (0) (Tr.node (307881773399014778325123152) branch6995 .nil) (Tr.node (0) branch4810
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10233 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-101440454453235950497058226) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10234 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-537754042426939623201305447) (Tr.node (0) (Tr.node
    (260416666666666666666666666) branch7925 .nil) (Tr.node (0) branch6194 branch10233)) (Tr.node
    (0) (Tr.node (-278810408921933085501858736) branch5760 .nil) (Tr.node (0) branch5202 .nil)))
    (Tr.node (0) (Tr.node (-397169266320046216060080878) (Tr.node (-212585034013605442176870748)
    branch7573 .nil) (Tr.node (0) branch5395 branch9819)) (Tr.node (0) (Tr.node
    (300480769230769230769230769) .nil .nil) (Tr.node (0) .nil branch8766))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10235 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2609468663381207107066984866) (Tr.node (-1096540851528691316558925406)
    (Tr.node (0) branch10001 branch10002) (Tr.node (0) branch10003 branch10004)) (Tr.node (0)
    (Tr.node (1219100643387481955676635928) branch10005 branch10227) (Tr.node (0) branch10008
    branch10228))) (Tr.node (0) (Tr.node (1899232597207453164451745983) (Tr.node
    (-744377931708371209185099584) branch10010 branch10229) (Tr.node (0) branch9817 branch10231))
    (Tr.node (0) (Tr.node (1272793797316605166400432560) branch10232 branch10234) (Tr.node (0)
    branch10014 branch9607))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `713718594050175186290135889`. -/
def branch10236 : Tr ℤ :=
  (Tr.node (713718594050175186290135889) (Tr.node (-4629983437681132671086383557) (Tr.node
    (-3769420503869903759531787901) (Tr.node (3574211765739851277189942793) branch10030
    branch10045) (Tr.node (0) branch10056 branch10070)) (Tr.node (0) (Tr.node
    (-2565844350372434338474940860) branch10084 branch10100) (Tr.node (0) branch10113
    branch10127))) (Tr.node (0) (Tr.node (-4022535890039863611245054635) (Tr.node
    (-2343129473113968362011078130) branch10139 branch10152) (Tr.node (0) branch10168
    branch10182)) (Tr.node (0) (Tr.node (0) branch10198 branch10212) (Tr.node (0) branch10226
    branch10235))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10237 : Tr ℤ :=
  (Tr.node (0) (Tr.node (446428571428571428571428573) (Tr.node (0) (Tr.node
    (238095238095238095238095238) .nil .nil) (Tr.node (0) .nil branch8592)) (Tr.node (0) (Tr.node
    (221631205673758865248226950) branch5095 .nil) (Tr.node (0) branch5008 .nil))) (Tr.node (0)
    (Tr.node (-358072916666666666666666667) (Tr.node (225225225225225225225225225) branch7578
    .nil) (Tr.node (0) .nil branch9073)) (Tr.node (0) .nil (Tr.node (0) branch4621 branch8577))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `746693121693121693121693124`. -/
def branch10238 : Tr ℤ :=
  (Tr.node (746693121693121693121693124) (Tr.node (528381642512077294685990339) (Tr.node
    (314702920443101711983887210) (Tr.node (238095238095238095238095238) .nil .nil) (Tr.node (0)
    branch5362 .nil)) (Tr.node (0) (Tr.node (239158163265306122448979592) branch5325 .nil)
    (Tr.node (0) branch5209 branch9414))) (Tr.node (0) (Tr.node (-396286231884057971014492754)
    (Tr.node (0) branch7797 .nil) (Tr.node (0) branch5640 branch9827)) (Tr.node (0) (Tr.node
    (250000000000000000000000000) .nil .nil) (Tr.node (0) branch4642 branch8631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10239 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-81168831168831168831168831) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10240 : Tr ℤ :=
  (Tr.node (0) (Tr.node (399436090225563909774436092) (Tr.node (307665260196905766526019692)
    (Tr.node (0) branch6512 .nil) (Tr.node (0) .nil branch10239)) (Tr.node (0) (Tr.node
    (-236742424242424242424242424) branch6425 .nil) (Tr.node (0) branch5013 branch8989)))
    (Tr.node (0) (Tr.node (0) (Tr.node (212585034013605442176870748) branch7581 .nil) (Tr.node
    (0) branch4560 branch8834)) (Tr.node (0) (Tr.node (-334821428571428571428571429) branch6325
    .nil) (Tr.node (0) branch4408 branch8581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10241 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-331439393939393939393939395) (Tr.node (0) branch8162 .nil)
    (Tr.node (0) branch5999 branch9275)) (Tr.node (0) (Tr.node (0) branch7006 .nil) (Tr.node (0)
    branch5016 branch9071))) (Tr.node (0) (Tr.node (347222222222222222222222223) (Tr.node
    (189393939393939393939393939) branch6026 .nil) (Tr.node (0) branch5607 branch9615)) (Tr.node
    (0) (Tr.node (329815303430079155672823218) branch6591 .nil) (Tr.node (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1666881489029225338473125176`. -/
def branch10242 : Tr ℤ :=
  (Tr.node (-1666881489029225338473125176) (Tr.node (0) (Tr.node (-860264067811053604522095487)
    (Tr.node (-1244611818899099600853986823) branch10017 branch10237) (Tr.node (0) branch10018
    branch9826)) (Tr.node (0) (Tr.node (-752131868497000075947444372) branch10238 branch10240)
    (Tr.node (0) branch10020 branch10022))) (Tr.node (0) (Tr.node (1549349670684977940307916108)
    (Tr.node (-675686442838698477796222160) branch9830 branch10241) (Tr.node (0) branch9617
    branch10024)) (Tr.node (0) (Tr.node (1157437393377546178904413207) branch10025 branch10027)
    (Tr.node (0) branch9834 branch10029))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10243 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-100321027287319422150882825) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10244 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-403685410334346504559270519) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) branch5813 .nil) (Tr.node (0) branch6006 branch10243))
    (Tr.node (0) (Tr.node (0) branch6934 .nil) (Tr.node (0) branch5025 branch9227))) (Tr.node (0)
    (Tr.node (419628751974723538704581359) (Tr.node (-177556818181818181818181818) .nil .nil)
    (Tr.node (0) branch5275 branch8943)) (Tr.node (0) (Tr.node (-327797202797202797202797203)
    branch5464 .nil) (Tr.node (0) .nil branch8587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-530708039388594944150499708`. -/
def branch10245 : Tr ℤ :=
  (Tr.node (-530708039388594944150499708) (Tr.node (454695767195767195767195768) (Tr.node
    (258569739952718676122931442) (Tr.node (-187687687687687687687687687) branch5209 .nil)
    (Tr.node (0) branch5869 .nil)) (Tr.node (0) (Tr.node (250501002004008016032064128) branch7204
    .nil) (Tr.node (0) branch4448 .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496)
    (Tr.node (274122807017543859649122807) branch7018 .nil) (Tr.node (0) branch5799 branch9837))
    (Tr.node (0) (Tr.node (290247678018575851393188855) .nil .nil) (Tr.node (0) .nil
    branch8783))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10246 : Tr ℤ :=
  (Tr.node (0) (Tr.node (75711689884918231374924288) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10247 : Tr ℤ :=
  (Tr.node (0) (Tr.node (601708074534161490683229816) (Tr.node (324074074074074074074074075)
    (Tr.node (-173611111111111111111111111) branch7196 .nil) (Tr.node (0) branch6011
    branch10246)) (Tr.node (0) (Tr.node (228102189781021897810218978) .nil .nil) (Tr.node (0)
    branch5029 branch8991))) (Tr.node (0) (Tr.node (347222222222222222222222223) (Tr.node
    (217013888888888888888888889) branch6547 .nil) (Tr.node (0) branch5417 branch9626)) (Tr.node
    (0) (Tr.node (0) branch5157 .nil) (Tr.node (0) branch4423 branch8590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-583906335522714833059660646`. -/
def branch10248 : Tr ℤ :=
  (Tr.node (-583906335522714833059660646) (Tr.node (0) (Tr.node (-291666666666666666666666667)
    (Tr.node (-173611111111111111111111111) branch5120 .nil) (Tr.node (0) branch5768 .nil))
    (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5223
    branch9178))) (Tr.node (0) (Tr.node (-392025089605734767025089606) (Tr.node
    (-204248366013071895424836601) branch7811 .nil) (Tr.node (0) branch5801 branch9841)) (Tr.node
    (0) (Tr.node (0) branch6810 .nil) (Tr.node (0) branch4532 branch8787))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10249 : Tr ℤ :=
  (Tr.node (0) (Tr.node (83836351441985244802146210) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10250 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-421626984126984126984126985) (Tr.node (-310019841269841269841269841)
    (Tr.node (248015873015873015873015873) branch7561 .nil) (Tr.node (0) branch6014 branch10249))
    (Tr.node (0) (Tr.node (-270953757225433526011560693) branch7016 .nil) (Tr.node (0) .nil
    branch9236))) (Tr.node (0) (Tr.node (-372023809523809523809523811) (Tr.node
    (228519195612431444241316270) .nil .nil) (Tr.node (0) branch4968 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch6606 .nil) (Tr.node (0) branch4638 branch8595))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-908358134920634920634920638`. -/
def branch10251 : Tr ℤ :=
  (Tr.node (-908358134920634920634920638) (Tr.node (-502558479532163742690058480) (Tr.node (0)
    (Tr.node (219298245614035087719298245) branch8178 .nil) (Tr.node (0) branch6220 .nil))
    (Tr.node (0) (Tr.node (231481481481481481481481482) branch6817 .nil) (Tr.node (0) branch5228
    branch9433))) (Tr.node (0) (Tr.node (-321863295880149812734082399) (Tr.node
    (-198412698412698412698412698) branch6176 .nil) (Tr.node (0) branch5805 branch9845)) (Tr.node
    (0) (Tr.node (-306372549019607843137254902) .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10252 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1343022168582020710646067308) (Tr.node (1393159723580176990743254604)
    (Tr.node (-725337649679754942912837652) branch9428 branch10244) (Tr.node (0) branch10032
    branch10034)) (Tr.node (0) (Tr.node (0) branch10245 branch10247) (Tr.node (0) branch9839
    branch9840))) (Tr.node (0) (Tr.node (-1177891536292523491307928688) (Tr.node (0) branch10248
    branch10250) (Tr.node (0) branch10038 branch10040)) (Tr.node (0) (Tr.node
    (1293912584484097469597272238) branch10251 branch10042) (Tr.node (0) branch9633
    branch10044))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10253 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-552868716931216931216931218) (Tr.node (-326980568011958146487294470)
    (Tr.node (195618153364632237871674491) branch8184 .nil) (Tr.node (0) branch6020 .nil))
    (Tr.node (0) (Tr.node (233208955223880597014925373) .nil .nil) (Tr.node (0) branch5037
    branch9241))) (Tr.node (0) (Tr.node (341021825396825396825396827) (Tr.node
    (-225903614457831325301204820) branch7599 .nil) (Tr.node (0) branch5621 branch9635)) (Tr.node
    (0) (Tr.node (0) branch5436 .nil) (Tr.node (0) branch4458 branch8602))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10254 : Tr ℤ :=
  (Tr.node (0) (Tr.node (559807256235827664399092972) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) branch8003 .nil) (Tr.node (0) branch6023 branch9264)) (Tr.node
    (0) (Tr.node (252695417789757412398921833) branch6871 .nil) (Tr.node (0) branch5041
    branch9023))) (Tr.node (0) (Tr.node (353652263374485596707818931) (Tr.node
    (162760416666666666666666666) branch7602 .nil) (Tr.node (0) branch5624 branch9638)) (Tr.node
    (0) (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10255 : Tr ℤ :=
  (Tr.node (0) (Tr.node (98347757671125098347757671) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10256 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-416993720565149136577708009) (Tr.node (311609686609686609686609687)
    (Tr.node (252525252525252525252525252) branch8006 .nil) (Tr.node (0) branch6026 branch10255))
    (Tr.node (0) (Tr.node (0) branch7029 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-434027777777777777777777778) (Tr.node (215517241379310344827586207) branch6788
    .nil) (Tr.node (0) branch4686 branch9642)) (Tr.node (0) (Tr.node
    (316722972972972972972972973) branch6616 .nil) (Tr.node (0) .nil branch8608))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1751733339994473167475681351`. -/
def branch10257 : Tr ℤ :=
  (Tr.node (-1751733339994473167475681351) (Tr.node (2025061120092331739908453431) (Tr.node
    (1318581287789719606136042552) (Tr.node (1076649958228905597326649959) branch10047
    branch10253) (Tr.node (0) branch10049 branch10051)) (Tr.node (0) (Tr.node
    (1009656324543845766256632137) branch9852 branch10254) (Tr.node (0) branch9854 branch9641)))
    (Tr.node (0) (Tr.node (1494118671786215883651122613) (Tr.node (1053968570415938836991468574)
    branch9856 branch10256) (Tr.node (0) branch9857 branch10053)) (Tr.node (0) (Tr.node
    (-864399684880428334990036360) branch10054 branch10055) (Tr.node (0) branch9443
    branch9445))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch10258 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-408026113671274961597542245) (Tr.node (-325520833333333333333333334)
    (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch4686 branch9490))
    (Tr.node (0) (Tr.node (-268624641833810888252148997) branch6425 .nil) (Tr.node (0) branch5048
    branch9256))) (Tr.node (0) (Tr.node (413359788359788359788359789) .nil (Tr.node (0)
    branch5634 branch9227)) (Tr.node (0) (Tr.node (315656565656565656565656565) .nil .nil)
    (Tr.node (0) branch4657 branch8614))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-834986772486772486772486775`. -/
def branch10259 : Tr ℤ :=
  (Tr.node (-834986772486772486772486775) (Tr.node (-473484848484848484848484849) (Tr.node
    (267094017094017094017094017) (Tr.node (216262975778546712802768166) branch7635 .nil)
    (Tr.node (0) branch6240 .nil)) (Tr.node (0) (Tr.node (0) branch7424 .nil) (Tr.node (0)
    branch5066 branch8806))) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-283446712018140589569160997) .nil .nil) (Tr.node (0) .nil branch8592)) (Tr.node (0)
    (Tr.node (-299520766773162939297124601) branch6838 .nil) (Tr.node (0) branch4651
    branch8813))))

end TernaryGoldbach.MinorArcs.SmallG2
