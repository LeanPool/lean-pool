/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup005
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup006
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3780 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-813802083333333333333333334) .nil (Tr.node (0) (Tr.node
    (-370370370370370370370370370) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-859106529209621993127147766) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3781 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2782372880464111863292927914) (Tr.node (-1814190182245737801293356852)
    (Tr.node (1632771164021164021164021166) branch3640 branch3509) (Tr.node (0) branch3641
    branch3642)) (Tr.node (0) (Tr.node (0) branch3643 branch3776) (Tr.node (0) branch3777
    branch3778))) (Tr.node (0) (Tr.node (0) (Tr.node (1959325396825396825396825398) branch3644
    branch3150) (Tr.node (0) branch3269 branch3779)) (Tr.node (0) (Tr.node
    (-1637613378684807256235827667) branch3646 branch3780) (Tr.node (0) branch3647 branch3648))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3782 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (558035714285714285714285714)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (816993464052287581699346405) (Tr.node
    (-313676286072772898368883312) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-300480769230769230769230769) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3783 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1083815028901734104046242775) .nil (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (621890547263681592039800995) (Tr.node (-307503075030750307503075030) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (420875420875420875420875420) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-979344729344729344729344729`. -/
def branch3784 : Tr ℤ :=
  (Tr.node (-979344729344729344729344729) (Tr.node (694444444444444444444444444) (Tr.node
    (-499001996007984031936127744) .nil .nil) (Tr.node (0) (Tr.node (247524752475247524752475247)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-434027777777777777777777777) .nil .nil) (Tr.node
    (0) (Tr.node (330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3785 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-617283950617283950617283950)
    .nil .nil) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-469043151969981238273921200) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3786 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-883838383838383838383838385) .nil (Tr.node (0) (Tr.node
    (-369276218611521418020679468) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-853242320819112627986348122) (Tr.node (-219298245614035087719298245) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3787 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (534188034188034188034188034) .nil .nil) (Tr.node (0)
    (Tr.node (-387596899224806201550387596) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (625000000000000000000000000) (Tr.node (295508274231678486997635933) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3886043190655552586828755480`. -/
def branch3788 : Tr ℤ :=
  (Tr.node (-3886043190655552586828755480) (Tr.node (3986715472313708495560976231) (Tr.node
    (2749531525573192239858906526) (Tr.node (0) branch3650 branch3515) (Tr.node (0) branch3651
    branch3782)) (Tr.node (0) (Tr.node (-1609347442680776014109347446) branch3652 branch3783)
    (Tr.node (0) branch3518 branch3519))) (Tr.node (0) (Tr.node (-2355839996817440426462982855)
    (Tr.node (-1628481581311769991015274037) branch3784 branch3520) (Tr.node (0) branch3521
    branch3785)) (Tr.node (0) (Tr.node (0) branch3654 branch3786) (Tr.node (0) branch3280
    branch3787))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3789 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1013513513513513513513513514) (Tr.node (541125541125541125541125541)
    .nil .nil) (Tr.node (0) (Tr.node (268817204301075268817204301) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-303030303030303030303030303) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3790 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (-378787878787878787878787878)
    .nil .nil) (Tr.node (0) (Tr.node (-375939849624060150375939849) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-889679715302491103202846975) (Tr.node (-205592105263157894736842105) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (438596491228070175438596491) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3791 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-588235294117647058823529411) .nil .nil) (Tr.node (0)
    (Tr.node (320512820512820512820512820) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-841750841750841750841750841) (Tr.node (257201646090534979423868312) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1594387755102040816326530613`. -/
def branch3792 : Tr ℤ :=
  (Tr.node (1594387755102040816326530613) (Tr.node (844594594594594594594594595) .nil (Tr.node
    (0) (Tr.node (-350631136044880785413744740) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (631313131313131313131313131) .nil .nil) (Tr.node (0) (Tr.node (-427350427350427350427350427)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3793 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1064476885644768856447688564) (Tr.node (-636132315521628498727735368)
    .nil .nil) (Tr.node (0) (Tr.node (-239463601532567049808429118) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (706214689265536723163841807) (Tr.node (297619047619047619047619047) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-479846449136276391554702495) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `909391534391534391534391535`. -/
def branch3794 : Tr ℤ :=
  (Tr.node (909391534391534391534391535) (Tr.node (0) (Tr.node (-503018108651911468812877263)
    .nil .nil) (Tr.node (0) (Tr.node (-332005312084993359893758300) .nil .nil) .nil)) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3795 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1073883161512027491408934708) (Tr.node (543478260869565217391304347)
    .nil .nil) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-686813186813186813186813187) (Tr.node (307125307125307125307125307) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3796 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-905797101449275362318840580) (Tr.node (-599520383693045563549160671)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (434027777777777777777777777) (Tr.node
    (-312109862671660424469413233) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-458715596330275229357798165) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3797 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5259377295908841358090667326) (Tr.node (0) (Tr.node
    (-1331453634085213032581453634) branch3657 branch3789) (Tr.node (0) branch3658 branch3790))
    (Tr.node (0) (Tr.node (-1461478900503290747193186220) branch3660 branch3791) (Tr.node (0)
    branch3792 branch3793))) (Tr.node (0) (Tr.node (-1919418086213751848426771031) (Tr.node
    (-2356150793650793650793650794) branch3794 branch3529) (Tr.node (0) branch3403 branch3795))
    (Tr.node (0) (Tr.node (-1736862674362674362674362678) branch3662 branch3796) (Tr.node (0)
    branch3531 branch3663))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3798 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (548245614035087719298245614) .nil .nil) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (651041666666666666666666666) (Tr.node (297619047619047619047619047) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (440917107583774250440917107) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1157407407407407407407407408`. -/
def branch3799 : Tr ℤ :=
  (Tr.node (1157407407407407407407407408) (Tr.node (-694444444444444444444444444) (Tr.node
    (440140845070422535211267605) .nil .nil) (Tr.node (0) (Tr.node (276854928017718715393133997)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (626566416040100250626566416) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3800 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1068376068376068376068376068) .nil (Tr.node (0) (Tr.node
    (-363636363636363636363636363) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-823723228995057660626029654) (Tr.node (229779411764705882352941176) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-446827524575513851653261840) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3801 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1085069444444444444444444445) (Tr.node (-625782227784730913642052565)
    .nil .nil) (Tr.node (0) (Tr.node (-381388253241800152555301296) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-488281250000000000000000000) (Tr.node (295159386068476977567886658) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-328947368421052631578947368) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3802 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1021798365122615803814713896) (Tr.node (496031746031746031746031746)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-496031746031746031746031746) (Tr.node
    (292397660818713450292397660) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-440528634361233480176211453) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3803 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (-894454382826475849731663685) (Tr.node
    (-196540880503144654088050314) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-466853408029878618113912231) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3804 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1116071428571428571428571428) (Tr.node (-590318772136953955135773317)
    .nil .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-846023688663282571912013536) (Tr.node (-309597523219814241486068111) .nil
    .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1649305555555555555555555556`. -/
def branch3805 : Tr ℤ :=
  (Tr.node (-1649305555555555555555555556) (Tr.node (-939849624060150375939849624) (Tr.node
    (411184210526315789473684210) .nil .nil) (Tr.node (0) (Tr.node (292397660818713450292397660)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-578703703703703703703703703) .nil .nil) (Tr.node
    (0) (Tr.node (-428449014567266495287060839) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3806 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1076260762607626076260762608) (Tr.node (530785562632696390658174097)
    .nil .nil) (Tr.node (0) (Tr.node (289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (281531531531531531531531531) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (459558823529411764705882352) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2896335102071067934493100830`. -/
def branch3807 : Tr ℤ :=
  (Tr.node (-2896335102071067934493100830) (Tr.node (-2030496777950088646183722587) (Tr.node (0)
    (Tr.node (1343419312169312169312169314) branch3665 branch3533) (Tr.node (0) branch3666
    branch3798)) (Tr.node (0) (Tr.node (0) branch3799 branch3800) (Tr.node (0) branch3535
    branch3801))) (Tr.node (0) (Tr.node (3076946924603174603174603177) (Tr.node
    (1488095238095238095238095239) branch3668 branch3802) (Tr.node (0) branch3669 branch3803))
    (Tr.node (0) (Tr.node (-1714762909383162547719509747) branch3670 branch3804) (Tr.node (0)
    branch3805 branch3806))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3808 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) .nil .nil) (Tr.node (0)
    (Tr.node (351617440225035161744022503) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (801282051282051282051282051) (Tr.node (-314267756128221244500314267) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3809 : Tr ℤ :=
  (Tr.node (0) (Tr.node (905797101449275362318840579) (Tr.node (-584795321637426900584795321)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-450045004500450045004500450) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3810 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1045400238948626045400238949) (Tr.node (-434027777777777777777777777)
    .nil .nil) (Tr.node (0) (Tr.node (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-700934579439252336448598131) (Tr.node (240384615384615384615384615) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063493`. -/
def branch3811 : Tr ℤ :=
  (Tr.node (-992063492063492063492063493) (Tr.node (669642857142857142857142857) (Tr.node
    (-500500500500500500500500500) .nil .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (368188512518409425625920471) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3812 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) (Tr.node (-574052812858783008036739380)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-813008130081300813008130081) (Tr.node (292397660818713450292397660) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (332446808510638297872340425) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3813 : Tr ℤ :=
  (Tr.node (0) (Tr.node (911458333333333333333333334) (Tr.node (-619578686493184634448574969)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (679347826086956521739130434) (Tr.node
    (306372549019607843137254901) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3814 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-891946992864424057084607544) (Tr.node (-405844155844155844155844155)
    .nil .nil) (Tr.node (0) (Tr.node (355618776671408250355618776) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (712250712250712250712250712) .nil .nil) (Tr.node (0) (Tr.node
    (416666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3815 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-645161290322580645161290322) .nil .nil) (Tr.node (0)
    (Tr.node (372023809523809523809523809) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (672043010752688172043010753) (Tr.node (269687162891046386192017259) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3816 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1781204906204906204906204908) (Tr.node
    (1729910714285714285714285716) branch3672 branch3541) (Tr.node (0) branch3415 branch3808))
    (Tr.node (0) (Tr.node (-1377485860244480934136106552) branch3673 branch3809) (Tr.node (0)
    branch3544 branch3810))) (Tr.node (0) (Tr.node (3223934401977165135059871903) (Tr.node
    (1866024187452758881330309903) branch3811 branch3812) (Tr.node (0) branch3547 branch3813))
    (Tr.node (0) (Tr.node (2116402116402116402116402121) branch3676 branch3814) (Tr.node (0)
    branch3677 branch3815))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3817 : Tr ℤ :=
  (Tr.node (0) (Tr.node (852826510721247563352826511) (Tr.node (-416666666666666666666666666)
    .nil .nil) (Tr.node (0) (Tr.node (-373412994772218073188946975) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (762195121951219512195121951) (Tr.node (234962406015037593984962406) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (384024577572964669738863287) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3818 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (544662309368191721132897603) .nil .nil) (Tr.node (0)
    (Tr.node (-364697301239970824215900802) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (688705234159779614325068870) (Tr.node (-307314074984634296250768285) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3819 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666667) (Tr.node (-616522811344019728729963008)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-900900900900900900900900900) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3820 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1132930513595166163141993958) (Tr.node (493096646942800788954635108)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-578703703703703703703703703) (Tr.node
    (-310366232153941651148355058) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3821 : Tr ℤ :=
  (Tr.node (0) (Tr.node (992063492063492063492063493) .nil (Tr.node (0) (Tr.node
    (370370370370370370370370370) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (242248062015503875968992248) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-483091787439613526570048309) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `6409088457775254878898473863`. -/
def branch3822 : Tr ℤ :=
  (Tr.node (6409088457775254878898473863) (Tr.node (-2555602013251513345835171910) (Tr.node (0)
    (Tr.node (0) branch3680 branch3552) (Tr.node (0) branch3681 branch3817)) (Tr.node (0)
    (Tr.node (-1591662305948020233734519451) branch3682 branch3818) (Tr.node (0) branch3555
    branch3424))) (Tr.node (0) (Tr.node (3145885547201336675020885550) (Tr.node
    (1922123015873015873015873018) branch3683 branch3556) (Tr.node (0) branch3684 branch3819))
    (Tr.node (0) (Tr.node (-1806216931216931216931216932) branch3686 branch3820) (Tr.node (0)
    branch3687 branch3821))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3823 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-950054288816503800217155266) (Tr.node (-610500610500610500610500610)
    .nil .nil) (Tr.node (0) (Tr.node (281531531531531531531531531) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (405844155844155844155844155) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3824 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1106194690265486725663716814) .nil .nil) (Tr.node (0) (Tr.node
    (793650793650793650793650793) (Tr.node (-212585034013605442176870748) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-451671183378500451671183378) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1275510204081632653061224491`. -/
def branch3825 : Tr ℤ :=
  (Tr.node (-1275510204081632653061224491) (Tr.node (-651041666666666666666666667) (Tr.node
    (520833333333333333333333333) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (568181818181818181818181818) .nil .nil) (Tr.node (0) (Tr.node (-426985482493595217762596071)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3826 : Tr ℤ :=
  (Tr.node (0) .nil (Tr.node (0) (Tr.node (-706214689265536723163841808) (Tr.node
    (-321543408360128617363344051) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1165021929824561403508771930`. -/
def branch3827 : Tr ℤ :=
  (Tr.node (1165021929824561403508771930) (Tr.node (644329896907216494845360825) .nil (Tr.node
    (0) (Tr.node (315656565656565656565656565) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (589622641509433962264150943) .nil .nil) (Tr.node (0) (Tr.node (384024577572964669738863287)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3828 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1056338028169014084507042254) (Tr.node (-576701268742791234140715109)
    .nil .nil) (Tr.node (0) (Tr.node (271739130434782608695652173) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-548245614035087719298245614) (Tr.node (267094017094017094017094017) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3829 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (-385802469135802469135802469)
    .nil .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-685557586837294332723948812) .nil .nil) (Tr.node (0) (Tr.node
    (450450450450450450450450450) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3830 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-946969696969696969696969696) (Tr.node (-598802395209580838323353293)
    .nil .nil) (Tr.node (0) (Tr.node (-371195248700816629547141796) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (793650793650793650793650793) (Tr.node (259605399792315680166147455) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (343406593406593406593406593) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3831 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3118587098163648648018966609) (Tr.node (-1614534702769996887643946470)
    (Tr.node (-1319875776397515527950310562) branch3690 branch3560) (Tr.node (0) branch3691
    branch3823)) (Tr.node (0) (Tr.node (-2423666225749559082892416227) branch3693 branch3824)
    (Tr.node (0) branch3825 branch3826))) (Tr.node (0) (Tr.node (3235207850750613908508645353)
    (Tr.node (-1743626743626743626743626746) branch3827 branch3828) (Tr.node (0) branch3563
    branch3829)) (Tr.node (0) (Tr.node (2331349206349206349206349208) branch3696 branch3830)
    (Tr.node (0) branch3565 branch3697))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3832 : Tr ℤ :=
  (Tr.node (0) (Tr.node (982704402515723270440251572) (Tr.node (-603136308805790108564535585)
    .nil .nil) (Tr.node (0) (Tr.node (325520833333333333333333333) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (724637681159420289855072463) (Tr.node (300480769230769230769230769) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3833 : Tr ℤ :=
  (Tr.node (0) (Tr.node (992063492063492063492063492) (Tr.node (-580720092915214866434378629)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-558035714285714285714285714) (Tr.node
    (-306936771025168815224063842) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3834 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1023391812865497076023391813) .nil (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (651041666666666666666666667) (Tr.node (-208333333333333333333333333) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (394944707740916271721958925) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3835 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-570125427594070695553021664) .nil .nil) (Tr.node (0)
    (Tr.node (-359971202303815694744420446) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (750750750750750750750750750) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3836 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-968992248062015503875968993) .nil (Tr.node (0) (Tr.node
    (282805429864253393665158371) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) (Tr.node (303030303030303030303030303) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-467726847521047708138447146) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3837 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1157407407407407407407407407) (Tr.node (558035714285714285714285714)
    .nil .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-714285714285714285714285714) (Tr.node (304878048780487804878048780) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (361271676300578034682080924) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3838 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3928545717197032986506670722) (Tr.node (0) (Tr.node
    (1647534013605442176870748300) branch3699 branch3198) (Tr.node (0) branch3700 branch3832))
    (Tr.node (0) (Tr.node (1818783068783068783068783069) branch3701 branch3833) (Tr.node (0)
    branch3319 branch3834))) (Tr.node (0) (Tr.node (-2000371298616912652000371304) (Tr.node
    (1836867559523809523809523810) branch3702 branch3835) (Tr.node (0) branch3703 branch3836))
    (Tr.node (0) (Tr.node (0) branch3705 branch3571) (Tr.node (0) branch3706 branch3837))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3839 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1096491228070175438596491228) (Tr.node (-434027777777777777777777777)
    .nil .nil) (Tr.node (0) (Tr.node (-366300366300366300366300366) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-837520938023450586264656616) (Tr.node (269396551724137931034482758) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (337837837837837837837837837) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3840 : Tr ℤ :=
  (Tr.node (0) (Tr.node (911458333333333333333333334) (Tr.node (595238095238095238095238095) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-578703703703703703703703703) (Tr.node
    (293427230046948356807511737) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-478468899521531100478468899) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1000727802037845705967976711`. -/
def branch3841 : Tr ℤ :=
  (Tr.node (-1000727802037845705967976711) (Tr.node (-694444444444444444444444444) (Tr.node
    (-501504513540621865596790371) .nil .nil) (Tr.node (0) (Tr.node (289351851851851851851851851)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-674763832658569500674763832) .nil .nil) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3842 : Tr ℤ :=
  (Tr.node (0) (Tr.node (976562500000000000000000000) .nil (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (410509031198686371100164203) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3843 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-621118012422360248447204968) .nil .nil) (Tr.node (0)
    (Tr.node (-379650721336370539104024297) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-683060109289617486338797814) (Tr.node (-243664717348927875243664717) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3844 : Tr ℤ :=
  (Tr.node (0) (Tr.node (810185185185185185185185185) (Tr.node (520833333333333333333333333) .nil
    .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-311526479750778816199376947) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3845 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2891031535460444545300898712) (Tr.node (-3299127810846560846560846565)
    (Tr.node (-1297313797313797313797313798) branch3709 branch3206) (Tr.node (0) branch3710
    branch3711)) (Tr.node (0) (Tr.node (0) branch3712 branch3839) (Tr.node (0) branch3576
    branch3840))) (Tr.node (0) (Tr.node (-2045321124268492689545321127) (Tr.node
    (2035189075630252100840336137) branch3841 branch3842) (Tr.node (0) branch3328 branch3843))
    (Tr.node (0) (Tr.node (-1661346905912123303427651256) branch3714 branch3844) (Tr.node (0)
    branch3715 branch3716))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3846 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-964506172839506172839506173) (Tr.node (524109014675052410901467505)
    .nil .nil) (Tr.node (0) (Tr.node (-383141762452107279693486590) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (657894736842105263157894737) (Tr.node (-320307495195387572069186418) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1139322916666666666666666667`. -/
def branch3847 : Tr ℤ :=
  (Tr.node (-1139322916666666666666666667) (Tr.node (-766871165644171779141104295) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-671140939597315436241610738) .nil .nil) (Tr.node (0) (Tr.node (347222222222222222222222222)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3848 : Tr ℤ :=
  (Tr.node (0) (Tr.node (901442307692307692307692307) (Tr.node (476190476190476190476190476) .nil
    .nil) (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (286368843069873997709049255) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (424448217317487266553480475) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3849 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-982042648709315375982042650) .nil (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-661375661375661375661375661) (Tr.node (237642585551330798479087452) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-469483568075117370892018779) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3850 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) (Tr.node (307503075030750307503075030) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (744047619047619047619047619) (Tr.node
    (-310752019888129272840273461) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3968834233012151674057545612`. -/
def branch3851 : Tr ℤ :=
  (Tr.node (-3968834233012151674057545612) (Tr.node (0) (Tr.node (-1718706488443330548593706490)
    (Tr.node (-1254427390791027154663518303) branch3718 branch3581) (Tr.node (0) branch3719
    branch3215)) (Tr.node (0) (Tr.node (2075066137566137566137566139) branch3720 branch3582)
    (Tr.node (0) branch3583 branch3846))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1785714285714285714285714287) branch3847 branch3848) (Tr.node (0) branch3586 branch3849))
    (Tr.node (0) (Tr.node (2199625220458553791887125224) branch3587 branch3850) (Tr.node (0)
    branch3723 branch3724))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3852 : Tr ℤ :=
  (Tr.node (0) (Tr.node (919117647058823529411764706) (Tr.node (425170068027210884353741496) .nil
    .nil) (Tr.node (0) (Tr.node (298685782556750298685782556) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-800000000000000000000000000) (Tr.node (-197784810126582278481012658) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-439753737906772207563764291) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3853 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (578703703703703703703703703)
    .nil .nil) (Tr.node (0) (Tr.node (-376222723852520692249811888) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (833333333333333333333333333) (Tr.node (-315457413249211356466876971) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (248015873015873015873015873) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3854 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1112759643916913946587537092) (Tr.node (-588928150765606595995288574)
    .nil .nil) (Tr.node (0) (Tr.node (275330396475770925110132158) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-520833333333333333333333333) (Tr.node (298685782556750298685782556) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3855 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1136363636363636363636363637) (Tr.node (477099236641221374045801526)
    .nil .nil) (Tr.node (0) (Tr.node (-385505011565150346954510408) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (616776315789473684210526316) .nil .nil) (Tr.node (0) (Tr.node
    (-480307396733909702209414024) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1018518518518518518518518520`. -/
def branch3856 : Tr ℤ :=
  (Tr.node (-1018518518518518518518518520) (Tr.node (0) (Tr.node (418760469011725293132328308)
    .nil .nil) (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (508130081300813008130081300) .nil .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3857 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (-446428571428571428571428571)
    .nil .nil) (Tr.node (0) (Tr.node (-363108206245461147421931735) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-821018062397372742200328407) (Tr.node (254841997961264016309887869) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3858 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1009227220299884659746251442) (Tr.node (-624219725343320848938826466)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (0) (Tr.node (-318674314850223072020395156) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-473036896877956480605487228) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3859 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-908618899273104880581516097) .nil (Tr.node (0) (Tr.node
    (-371747211895910780669144981) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-866551126516464471403812824) (Tr.node (-212585034013605442176870748) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (400641025641025641025641025) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3860 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5240210196198586885931433265) (Tr.node (-1893019112406867508908325238)
    (Tr.node (0) branch3726 branch3852) (Tr.node (0) branch3727 branch3853)) (Tr.node (0)
    (Tr.node (1899388227513227513227513230) branch3729 branch3854) (Tr.node (0) branch3594
    branch3855))) (Tr.node (0) (Tr.node (3431649108340837664145934825) (Tr.node
    (-1493208967435771559482899690) branch3856 branch3857) (Tr.node (0) branch3596 branch3858))
    (Tr.node (0) (Tr.node (2308802308802308802308802312) branch3731 branch3859) (Tr.node (0)
    branch3598 branch3732))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `10684283853254439957426866043`. -/
def branch3861 : Tr ℤ :=
  (Tr.node (10684283853254439957426866043) (Tr.node (-7835649897470090726918668116) (Tr.node
    (-5844570476102004356325540116) (Tr.node (7762606721911332665137857646) branch3743
    branch3752) (Tr.node (0) branch3759 branch3766)) (Tr.node (0) (Tr.node
    (-5197664457326241542336506152) branch3775 branch3781) (Tr.node (0) branch3788 branch3797)))
    (Tr.node (0) (Tr.node (-6534240341048072443621913434) (Tr.node
    (-5274959533527348183809004255) branch3807 branch3816) (Tr.node (0) branch3822 branch3831))
    (Tr.node (0) (Tr.node (0) branch3838 branch3845) (Tr.node (0) branch3851 branch3860))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3862 : Tr ℤ :=
  (Tr.node (0) (Tr.node (892857142857142857142857143) .nil (Tr.node (0) (Tr.node
    (295508274231678486997635933) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-781250000000000000000000000) (Tr.node (225225225225225225225225225) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1193576388888888888888888890`. -/
def branch3863 : Tr ℤ :=
  (Tr.node (-1193576388888888888888888890) (Tr.node (694444444444444444444444444) (Tr.node
    (490196078431372549019607843) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-459558823529411764705882352) (Tr.node (240847784200385356454720616) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3864 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-600961538461538461538461538) .nil .nil) (Tr.node (0)
    (Tr.node (-372023809523809523809523809) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-651041666666666666666666667) (Tr.node (272925764192139737991266375) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1273148148148148148148148149`. -/
def branch3865 : Tr ℤ :=
  (Tr.node (1273148148148148148148148149) (Tr.node (899280575539568345323741007) (Tr.node
    (-385802469135802469135802469) .nil .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (694444444444444444444444444) (Tr.node (-294811320754716981132075471) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-954861111111111111111111112`. -/
def branch3866 : Tr ℤ :=
  (Tr.node (-954861111111111111111111112) (Tr.node (-756048387096774193548387097) (Tr.node
    (-372023809523809523809523809) .nil .nil) (Tr.node (0) (Tr.node (246548323471400394477317554)
    .nil .nil) .nil)) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3867 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-365497076023391812865497076)
    .nil .nil) (Tr.node (0) (Tr.node (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-190548780487804878048780487) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-416666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1240079365079365079365079365`. -/
def branch3868 : Tr ℤ :=
  (Tr.node (1240079365079365079365079365) (Tr.node (0) (Tr.node (-512295081967213114754098360)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-694444444444444444444444444) (Tr.node
    (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (304136253041362530413625304) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3869 : Tr ℤ :=
  (Tr.node (0) (Tr.node (784050179211469534050179212) (Tr.node (-365497076023391812865497076)
    .nil .nil) (Tr.node (0) (Tr.node (-367647058823529411764705882) .nil .nil) .nil)) (Tr.node
    (0) .nil (Tr.node (0) (Tr.node (-452898550724637681159420289) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1488095238095238095238095238`. -/
def branch3870 : Tr ℤ :=
  (Tr.node (1488095238095238095238095238) (Tr.node (868055555555555555555555556) (Tr.node
    (-548245614035087719298245614) .nil .nil) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2940608840209170048236404834`. -/
def branch3871 : Tr ℤ :=
  (Tr.node (-2940608840209170048236404834) (Tr.node (0) (Tr.node (-1791139632936507936507936510)
    (Tr.node (-1667217813051146384479717814) branch3601 branch3862) (Tr.node (0) branch3863
    branch3864)) (Tr.node (0) (Tr.node (-1508763227513227513227513230) branch3736 branch3737)
    (Tr.node (0) branch3865 branch3738))) (Tr.node (0) (Tr.node (3004298941798941798941798945)
    (Tr.node (-1541241496598639455782312926) branch3866 branch3739) (Tr.node (0) branch3867
    branch3740)) (Tr.node (0) (Tr.node (2074147560258671369782480896) branch3868 branch3869)
    (Tr.node (0) branch3870 branch3742))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3872 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-997340425531914893617021277) .nil .nil) (Tr.node (0) (Tr.node
    (592417061611374407582938388) (Tr.node (-236742424242424242424242424) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-437062937062937062937062937) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1245471014492753623188405799`. -/
def branch3873 : Tr ℤ :=
  (Tr.node (-1245471014492753623188405799) (Tr.node (850340136054421768707482993) (Tr.node
    (478927203065134099616858237) .nil .nil) (Tr.node (0) (Tr.node (-341530054644808743169398907)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (661375661375661375661375661) (Tr.node
    (274725274725274725274725274) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (217013888888888888888888888) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3874 : Tr ℤ :=
  (Tr.node (0) (Tr.node (810185185185185185185185185) .nil (Tr.node (0) (Tr.node
    (-374251497005988023952095808) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (548245614035087719298245614) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (434027777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3875 : Tr ℤ :=
  (Tr.node (0) (Tr.node (905797101449275362318840580) (Tr.node (555555555555555555555555555) .nil
    .nil) (Tr.node (0) (Tr.node (304136253041362530413625304) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (757575757575757575757575757) (Tr.node (289351851851851851851851851) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1531862745098039215686274511`. -/
def branch3876 : Tr ℤ :=
  (Tr.node (1531862745098039215686274511) (Tr.node (762195121951219512195121951) (Tr.node
    (407166123778501628664495114) .nil .nil) (Tr.node (0) (Tr.node (304878048780487804878048780)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-753012048192771084337349397) .nil .nil) (Tr.node
    (0) (Tr.node (-425170068027210884353741496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1531862745098039215686274511`. -/
def branch3877 : Tr ℤ :=
  (Tr.node (1531862745098039215686274511) (Tr.node (0) (Tr.node (-534188034188034188034188034)
    .nil .nil) (Tr.node (0) (Tr.node (-214776632302405498281786941) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (-293427230046948356807511737) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-419463087248322147651006711) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3878 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1052188552188552188552188552) (Tr.node (-462962962962962962962962962)
    .nil .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-679347826086956521739130435) (Tr.node (301932367149758454106280193) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch3879 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-822368421052631578947368421) .nil (Tr.node
    (0) (Tr.node (308641975308641975308641975) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-702247191011235955056179775) (Tr.node (-198412698412698412698412698) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-408496732026143790849673202) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1378676470588235294117647062`. -/
def branch3880 : Tr ℤ :=
  (Tr.node (-1378676470588235294117647062) (Tr.node (0) (Tr.node (510204081632653061224489795)
    .nil .nil) (Tr.node (0) (Tr.node (333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-548245614035087719298245614) (Tr.node (-299043062200956937799043062) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3881 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2511051403051698500947810180) (Tr.node (2248459690893901420217209692)
    (Tr.node (-1264880952380952380952380954) branch3608 branch3872) (Tr.node (0) branch3873
    branch3874)) (Tr.node (0) (Tr.node (0) branch3610 branch3875) (Tr.node (0) branch3876
    branch3746))) (Tr.node (0) (Tr.node (-1891922039948355737829422042) (Tr.node (0) branch3747
    branch3748) (Tr.node (0) branch3877 branch3878)) (Tr.node (0) (Tr.node
    (2285879629629629629629629630) branch3879 branch3750) (Tr.node (0) branch3880 branch3751))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3882 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (-560538116591928251121076233)
    .nil .nil) (Tr.node (0) (Tr.node (310945273631840796019900497) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (744047619047619047619047619) (Tr.node (-301204819277108433734939759) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1201923076923076923076923078`. -/
def branch3883 : Tr ℤ :=
  (Tr.node (-1201923076923076923076923078) (Tr.node (-910194174757281553398058252) (Tr.node
    (-541125541125541125541125541) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (277777777777777777777777777) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (369822485207100591715976331) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3884 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-531914893617021276595744680) .nil .nil) (Tr.node (0)
    (Tr.node (-344352617079889807162534435) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-730994152046783625730994152) (Tr.node (243664717348927875243664717) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (313283208020050125313283208) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3885 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-972222222222222222222222223) (Tr.node (461254612546125461254612546)
    .nil .nil) (Tr.node (0) (Tr.node (-377643504531722054380664652) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (612745098039215686274509804) .nil .nil) (Tr.node (0) (Tr.node
    (-336021505376344086021505376) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3886 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-826719576719576719576719577) (Tr.node (516528925619834710743801652)
    .nil .nil) (Tr.node (0) (Tr.node (-368731563421828908554572271) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (340599455040871934604904632) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3887 : Tr ℤ :=
  (Tr.node (0) (Tr.node (822368421052631578947368421) .nil (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-766871165644171779141104294) (Tr.node (223613595706618962432915921) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3819244204864534047362416039`. -/
def branch3888 : Tr ℤ :=
  (Tr.node (-3819244204864534047362416039) (Tr.node (3781413444095013610199424202) (Tr.node
    (2397486772486772486772486774) (Tr.node (1339285714285714285714285716) branch3616 branch3882)
    (Tr.node (0) branch3617 branch3753)) (Tr.node (0) (Tr.node (1806515616999487967229902717)
    branch3618 branch3754) (Tr.node (0) branch3883 branch3755))) (Tr.node (0) (Tr.node
    (3080139585073795600111389590) (Tr.node (1781204906204906204906204908) branch3756 branch3757)
    (Tr.node (0) branch3884 branch3885)) (Tr.node (0) (Tr.node (-1508328111946532999164578112)
    branch3622 branch3886) (Tr.node (0) branch3887 branch3623))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-939207650273224043715846995`. -/
def branch3889 : Tr ℤ :=
  (Tr.node (-939207650273224043715846995) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (299760191846522781774580335) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-661375661375661375661375661) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1273148148148148148148148149`. -/
def branch3890 : Tr ℤ :=
  (Tr.node (-1273148148148148148148148149) (Tr.node (787815126050420168067226891) (Tr.node
    (438596491228070175438596491) .nil .nil) (Tr.node (0) (Tr.node (-223214285714285714285714285)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (541125541125541125541125541) (Tr.node
    (281531531531531531531531531) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3891 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-578703703703703703703703704) (Tr.node (382262996941896024464831804)
    .nil .nil) (Tr.node (0) (Tr.node (316455696202531645569620253) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-690607734806629834254143646) (Tr.node (-178062678062678062678062678) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (353107344632768361581920903) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3892 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047619) (Tr.node (541125541125541125541125541) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (628140703517587939698492462) (Tr.node
    (297619047619047619047619047) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (375375375375375375375375375) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1504629629629629629629629630`. -/
def branch3893 : Tr ℤ :=
  (Tr.node (1504629629629629629629629630) (Tr.node (925925925925925925925925925) (Tr.node
    (-545851528384279475982532751) .nil .nil) (Tr.node (0) (Tr.node (291375291375291375291375291)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-757575757575757575757575757) (Tr.node
    (-234962406015037593984962406) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1609848484848484848484848485`. -/
def branch3894 : Tr ℤ :=
  (Tr.node (1609848484848484848484848485) (Tr.node (-892857142857142857142857143) .nil (Tr.node
    (0) (Tr.node (-346260387811634349030470914) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (644329896907216494845360824) (Tr.node (-200320512820512820512820512) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1060956790123456790123456791`. -/
def branch3895 : Tr ℤ :=
  (Tr.node (1060956790123456790123456791) (Tr.node (-710227272727272727272727272) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (586854460093896713615023474) (Tr.node
    (-288683602771362586605080831) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3896 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-900205761316872427983539095) (Tr.node (448028673835125448028673835)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (604838709677419354838709678) (Tr.node
    (233644859813084112149532710) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (438596491228070175438596491) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1149891774891774891774891777`. -/
def branch3897 : Tr ℤ :=
  (Tr.node (-1149891774891774891774891777) (Tr.node (0) (Tr.node (484496124031007751937984496)
    .nil .nil) (Tr.node (0) (Tr.node (265392781316348195329087048) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-432525951557093425605536332) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3898 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4374433893469860997788977136) (Tr.node (-1783806471306471306471306475)
    (Tr.node (-1984126984126984126984126985) branch3889 branch3491) (Tr.node (0) branch3890
    branch3371)) (Tr.node (0) (Tr.node (-1426681783824640967498110357) branch3891 branch3892)
    (Tr.node (0) branch3893 branch3762))) (Tr.node (0) (Tr.node (-1812783748090765634625283751)
    (Tr.node (-1448412698412698412698412700) branch3628 branch3763) (Tr.node (0) branch3894
    branch3764)) (Tr.node (0) (Tr.node (0) branch3895 branch3896) (Tr.node (0) branch3897
    branch3631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3899 : Tr ℤ :=
  (Tr.node (0) (Tr.node (852272727272727272727272727) (Tr.node (-559284116331096196868008948)
    .nil .nil) (Tr.node (0) (Tr.node (266524520255863539445628997) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-300842358604091456077015643) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1206140350877192982456140352`. -/
def branch3900 : Tr ℤ :=
  (Tr.node (-1206140350877192982456140352) (Tr.node (0) (Tr.node (434027777777777777777777777)
    .nil .nil) (Tr.node (0) (Tr.node (-340136054421768707482993197) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (672043010752688172043010752) (Tr.node (-231481481481481481481481481) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3901 : Tr ℤ :=
  (Tr.node (0) (Tr.node (976562500000000000000000000) (Tr.node (-390625000000000000000000000)
    .nil .nil) (Tr.node (0) (Tr.node (-372578241430700447093889716) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (616776315789473684210526316) .nil .nil) (Tr.node (0) (Tr.node
    (425170068027210884353741496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3902 : Tr ℤ :=
  (Tr.node (0) (Tr.node (890313390313390313390313390) (Tr.node (-580046403712296983758700696)
    .nil .nil) (Tr.node (0) (Tr.node (350140056022408963585434173) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (718390804597701149425287356) (Tr.node (-306748466257668711656441717) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-277777777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3903 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-905797101449275362318840579) (Tr.node (404530744336569579288025889)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (686813186813186813186813186) (Tr.node
    (221238938053097345132743362) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1317049808429118773946360154`. -/
def branch3904 : Tr ℤ :=
  (Tr.node (-1317049808429118773946360154) (Tr.node (-872093023255813953488372093) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (545851528384279475982532751) (Tr.node (270562770562770562770562770) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3905 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-614250614250614250614250614) .nil .nil) (Tr.node (0)
    (Tr.node (344352617079889807162534435) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (558035714285714285714285715) (Tr.node (-316055625790139064475347661) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-325520833333333333333333333) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3906 : Tr ℤ :=
  (Tr.node (0) (Tr.node (810185185185185185185185185) (Tr.node (555555555555555555555555555) .nil
    .nil) (Tr.node (0) (Tr.node (-228937728937728937728937728) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-453720508166969147005444646) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1320422535211267605633802818`. -/
def branch3907 : Tr ℤ :=
  (Tr.node (-1320422535211267605633802818) (Tr.node (-771604938271604938271604938) (Tr.node
    (514403292181069958847736625) .nil .nil) (Tr.node (0) (Tr.node (-351617440225035161744022503)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-764525993883792048929663608) (Tr.node
    (-224014336917562724014336917) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3908 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2537994818696573082537994823) (Tr.node (2418745275888133030990173849)
    (Tr.node (-1204648526077097505668934242) branch3633 branch3899) (Tr.node (0) branch3900
    branch3901)) (Tr.node (0) (Tr.node (1984126984126984126984126985) branch3767 branch3902)
    (Tr.node (0) branch3903 branch3769))) (Tr.node (0) (Tr.node (2896237990810359231411862991)
    (Tr.node (1870173745173745173745173746) branch3636 branch3770) (Tr.node (0) branch3904
    branch3905)) (Tr.node (0) (Tr.node (2062148644179894179894179897) branch3637 branch3906)
    (Tr.node (0) branch3907 branch3774))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-931571815718157181571815720`. -/
def branch3909 : Tr ℤ :=
  (Tr.node (-931571815718157181571815720) (Tr.node (694444444444444444444444444) (Tr.node
    (-493096646942800788954635108) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) .nil .nil) (Tr.node (0) (Tr.node
    (-393700787401574803149606299) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3910 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) .nil .nil) (Tr.node (0)
    (Tr.node (-270562770562770562770562770) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-793650793650793650793650793) (Tr.node (-302297460701330108827085852) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328083989501312335958005249) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3911 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (675675675675675675675675675) (Tr.node
    (-181159420289855072463768115) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-414593698175787728026533996) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1176075268817204301075268818`. -/
def branch3912 : Tr ℤ :=
  (Tr.node (1176075268817204301075268818) (Tr.node (796178343949044585987261146) (Tr.node
    (469924812030075187969924812) .nil .nil) (Tr.node (0) (Tr.node (320512820512820512820512820)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-688705234159779614325068870) (Tr.node
    (-285714285714285714285714285) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3913 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-852826510721247563352826511) (Tr.node (438596491228070175438596491)
    .nil .nil) (Tr.node (0) (Tr.node (-366032210834553440702781844) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (694444444444444444444444444) (Tr.node (-217013888888888888888888888) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1116071428571428571428571429`. -/
def branch3914 : Tr ℤ :=
  (Tr.node (1116071428571428571428571429) (Tr.node (-923645320197044334975369458) (Tr.node
    (452898550724637681159420289) .nil .nil) (Tr.node (0) (Tr.node (262054507337526205450733752)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-425894378194207836456558773) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1380522088353413654618473897`. -/
def branch3915 : Tr ℤ :=
  (Tr.node (-1380522088353413654618473897) (Tr.node (886524822695035460992907801) (Tr.node
    (-535331905781584582441113490) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (612745098039215686274509803) (Tr.node (283446712018140589569160997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-288018433179723502304147465) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1302083333333333333333333334`. -/
def branch3916 : Tr ℤ :=
  (Tr.node (1302083333333333333333333334) (Tr.node (-825991189427312775330396476) (Tr.node
    (-517598343685300207039337474) .nil .nil) (Tr.node (0) (Tr.node
    (-210437710437710437710437710) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) (Tr.node (-288350634371395617070357554) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (357142857142857142857142857) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3917 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-813802083333333333333333334) .nil (Tr.node (0) (Tr.node
    (-370370370370370370370370370) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-644329896907216494845360825) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1537698412698412698412698414`. -/
def branch3918 : Tr ℤ :=
  (Tr.node (1537698412698412698412698414) (Tr.node (892857142857142857142857143) (Tr.node
    (415282392026578073089700996) .nil .nil) (Tr.node (0) (Tr.node (322997416020671834625322997)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-773993808049535603715170278) .nil .nil) (Tr.node
    (0) (Tr.node (359195402298850574712643678) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3919 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2735024395615627014808079429) (Tr.node (-1524838330393885949441505001)
    (Tr.node (1632771164021164021164021166) branch3909 branch3910) (Tr.node (0) branch3911
    branch3642)) (Tr.node (0) (Tr.node (0) branch3912 branch3913) (Tr.node (0) branch3914
    branch3778))) (Tr.node (0) (Tr.node (0) (Tr.node (1727843915343915343915343917) branch3644
    branch3150) (Tr.node (0) branch3915 branch3779)) (Tr.node (0) (Tr.node
    (-1637613378684807256235827667) branch3916 branch3917) (Tr.node (0) branch3918 branch3648))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-916666666666666666666666667`. -/
def branch3920 : Tr ℤ :=
  (Tr.node (-916666666666666666666666667) (Tr.node (739644970414201183431952662) (Tr.node
    (-365497076023391812865497076) .nil .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-656167979002624671916010498) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3921 : Tr ℤ :=
  (Tr.node (0) (Tr.node (822368421052631578947368421) (Tr.node (420875420875420875420875420) .nil
    .nil) (Tr.node (0) (Tr.node (-356633380884450784593437945) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (686813186813186813186813186) (Tr.node (165343915343915343915343915) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (416666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1350308641975308641975308642`. -/
def branch3922 : Tr ℤ :=
  (Tr.node (1350308641975308641975308642) (Tr.node (-848416289592760180995475113) (Tr.node
    (-524109014675052410901467505) .nil .nil) (Tr.node (0) (Tr.node (255623721881390593047034764)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3923 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (558035714285714285714285714)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (612745098039215686274509804) (Tr.node
    (-313676286072772898368883312) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-300480769230769230769230769) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3924 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-842967244701348747591522159) .nil (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (621890547263681592039800995) (Tr.node (-307503075030750307503075030) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (420875420875420875420875420) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1217532467532467532467532469`. -/
def branch3925 : Tr ℤ :=
  (Tr.node (-1217532467532467532467532469) (Tr.node (0) (Tr.node (510204081632653061224489795)
    .nil .nil) (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-263713080168776371308016877) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3926 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-951776649746192893401015228) (Tr.node (-551876379690949227373068432)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (576036866359447004608294930) (Tr.node
    (-298685782556750298685782556) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (408496732026143790849673202) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3743486374711639868722488987`. -/
def branch3927 : Tr ℤ :=
  (Tr.node (-3743486374711639868722488987) (Tr.node (3947811021644551944051483545) (Tr.node
    (2518050044091710758377425045) (Tr.node (0) branch3920 branch3921) (Tr.node (0) branch3922
    branch3923)) (Tr.node (0) (Tr.node (-1331569664902998236331569669) branch3652 branch3924)
    (Tr.node (0) branch3925 branch3519))) (Tr.node (0) (Tr.node (-2072393284799299836893821858)
    (Tr.node (-1628481581311769991015274037) branch3784 branch3520) (Tr.node (0) branch3521
    branch3785)) (Tr.node (0) (Tr.node (0) branch3654 branch3786) (Tr.node (0) branch3926
    branch3787))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1446759259259259259259259260`. -/
def branch3928 : Tr ℤ :=
  (Tr.node (1446759259259259259259259260) (Tr.node (0) (Tr.node (504032258064516129032258064)
    .nil .nil) (Tr.node (0) (Tr.node (-257201646090534979423868312) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (631313131313131313131313131) (Tr.node (277777777777777777777777777) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3929 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (-378787878787878787878787878)
    .nil .nil) (Tr.node (0) (Tr.node (-375939849624060150375939849) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-667259786476868327402135232) (Tr.node (-205592105263157894736842105) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (438596491228070175438596491) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1091269841269841269841269842`. -/
def branch3930 : Tr ℤ :=
  (Tr.node (-1091269841269841269841269842) (Tr.node (0) (Tr.node (-385802469135802469135802469)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-469924812030075187969924812) (Tr.node
    (-286368843069873997709049255) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-405186385737439222042139384) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1594387755102040816326530613`. -/
def branch3931 : Tr ℤ :=
  (Tr.node (1594387755102040816326530613) (Tr.node (844594594594594594594594595) .nil (Tr.node
    (0) (Tr.node (-350631136044880785413744740) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (631313131313131313131313131) (Tr.node (-208333333333333333333333333) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-427350427350427350427350427) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1273148148148148148148148149`. -/
def branch3932 : Tr ℤ :=
  (Tr.node (1273148148148148148148148149) (Tr.node (744047619047619047619047619) .nil .nil)
    (Tr.node (0) (Tr.node (555555555555555555555555555) (Tr.node (-212585034013605442176870748)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-421585160202360876897133220) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3933 : Tr ℤ :=
  (Tr.node (0) (Tr.node (781250000000000000000000000) (Tr.node (389408099688473520249221183) .nil
    .nil) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (661375661375661375661375661) (Tr.node (216637781629116117850953206) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (341530054644808743169398907) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1409774436090225563909774436`. -/
def branch3934 : Tr ℤ :=
  (Tr.node (1409774436090225563909774436) (Tr.node (968992248062015503875968992) (Tr.node
    (462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (-354609929078014184397163120)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-778816199376947040498442367) (Tr.node
    (-300120048019207683073229291) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (324675324675324675324675324) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3935 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5046792261895235915913796578) (Tr.node (0) (Tr.node
    (-1514202172096908939014202172) branch3657 branch3789) (Tr.node (0) branch3928 branch3929))
    (Tr.node (0) (Tr.node (-1652027680991095625241966707) branch3930 branch3791) (Tr.node (0)
    branch3931 branch3793))) (Tr.node (0) (Tr.node (-2123666452226823743851607632) (Tr.node
    (-2190806878306878306878306879) branch3794 branch3529) (Tr.node (0) branch3932 branch3795))
    (Tr.node (0) (Tr.node (-1736862674362674362674362678) branch3933 branch3796) (Tr.node (0)
    branch3934 branch3663))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1383463541666666666666666667`. -/
def branch3936 : Tr ℤ :=
  (Tr.node (1383463541666666666666666667) (Tr.node (781250000000000000000000000) .nil (Tr.node
    (0) (Tr.node (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (591016548463356973995271867) (Tr.node (217013888888888888888888888) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (359195402298850574712643678) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1179245283018867924528301889`. -/
def branch3937 : Tr ℤ :=
  (Tr.node (-1179245283018867924528301889) (Tr.node (-903614457831325301204819277) (Tr.node
    (505050505050505050505050505) .nil .nil) (Tr.node (0) (Tr.node (-226449275362318840579710144)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node (-294985250737463126843657817) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-315656565656565656565656565) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1309523809523809523809523810`. -/
def branch3938 : Tr ℤ :=
  (Tr.node (-1309523809523809523809523810) (Tr.node (-744047619047619047619047619) (Tr.node
    (-396825396825396825396825396) .nil .nil) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-727802037845705967976710334) (Tr.node (267094017094017094017094017) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3939 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (-670840787119856887298747764) (Tr.node
    (-196540880503144654088050314) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-466853408029878618113912231) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1215277777777777777777777778`. -/
def branch3940 : Tr ℤ :=
  (Tr.node (1215277777777777777777777778) (Tr.node (0) (Tr.node (-512820512820512820512820512)
    .nil .nil) (Tr.node (0) (Tr.node (252016129032258064516129032) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (-220458553791887125220458553) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3941 : Tr ℤ :=
  (Tr.node (0) (Tr.node (930059523809523809523809524) (Tr.node (-590318772136953955135773317)
    .nil .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-846023688663282571912013536) (Tr.node (-309597523219814241486068111) .nil
    .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3359298065034030897456063792`. -/
def branch3942 : Tr ℤ :=
  (Tr.node (-3359298065034030897456063792) (Tr.node (-2456124018093457821810962729) (Tr.node (0)
    (Tr.node (1343419312169312169312169314) branch3665 branch3533) (Tr.node (0) branch3936
    branch3798)) (Tr.node (0) (Tr.node (0) branch3799 branch3800) (Tr.node (0) branch3937
    branch3801))) (Tr.node (0) (Tr.node (2871354819340016708437761072) (Tr.node
    (1653439153439153439153439154) branch3668 branch3802) (Tr.node (0) branch3938 branch3939))
    (Tr.node (0) (Tr.node (-1714762909383162547719509747) branch3940 branch3941) (Tr.node (0)
    branch3805 branch3806))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `848765432098765432098765433`. -/
def branch3943 : Tr ℤ :=
  (Tr.node (848765432098765432098765433) (Tr.node (-612745098039215686274509803) (Tr.node
    (-492610837438423645320197044) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (626566416040100250626566416) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3944 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) .nil (Tr.node (0) (Tr.node
    (-357398141529664045746962115) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (728862973760932944606413994) (Tr.node (226449275362318840579710144) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (363901018922852983988355167) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1407657657657657657657657658`. -/
def branch3945 : Tr ℤ :=
  (Tr.node (1407657657657657657657657658) (Tr.node (-854214123006833712984054669) (Tr.node
    (-525762355415352260778128286) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (538793103448275862068965517) (Tr.node (254065040650406504065040650) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (390625000000000000000000000) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3946 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) .nil .nil) (Tr.node (0)
    (Tr.node (351617440225035161744022503) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (600961538461538461538461539) (Tr.node (-314267756128221244500314267) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1420454545454545454545454546`. -/
def branch3947 : Tr ℤ :=
  (Tr.node (1420454545454545454545454546) (Tr.node (919117647058823529411764705) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (-349406009783368273934311670)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node (-296384113811499703615886188) .nil
    .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3948 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0)
    (Tr.node (315656565656565656565656565) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (694444444444444444444444444) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-419815281276238455079764903) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1151591289782244556113902848`. -/
def branch3949 : Tr ℤ :=
  (Tr.node (-1151591289782244556113902848) (Tr.node (0) (Tr.node (-517063081695966907962771458)
    .nil .nil) (Tr.node (0) (Tr.node (-338066260987153482082488167) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (-288184438040345821325648414) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-254065040650406504065040650) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3950 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-891946992864424057084607544) (Tr.node (-405844155844155844155844155)
    .nil .nil) (Tr.node (0) (Tr.node (355618776671408250355618776) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (534188034188034188034188034) .nil .nil) (Tr.node (0) (Tr.node
    (416666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1124338624338624338624338627`. -/
def branch3951 : Tr ℤ :=
  (Tr.node (-1124338624338624338624338627) (Tr.node (868055555555555555555555556) .nil (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703703) (Tr.node (276854928017718715393133997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (376506024096385542168674698) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3952 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1497113997113997113997113999) (Tr.node
    (1729910714285714285714285716) branch3943 branch3944) (Tr.node (0) branch3945 branch3946))
    (Tr.node (0) (Tr.node (-1377485860244480934136106552) branch3673 branch3809) (Tr.node (0)
    branch3947 branch3810))) (Tr.node (0) (Tr.node (2987191977734740892635629479) (Tr.node
    (1645565633660871756109851350) branch3811 branch3812) (Tr.node (0) branch3948 branch3813))
    (Tr.node (0) (Tr.node (2116402116402116402116402121) branch3949 branch3950) (Tr.node (0)
    branch3951 branch3815))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3953 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-989445910290237467018469657) (Tr.node (517598343685300207039337474)
    .nil .nil) (Tr.node (0) (Tr.node (192901234567901234567901234) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (289351851851851851851851851) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-435919790758500435919790758) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1225490196078431372549019608`. -/
def branch3954 : Tr ℤ :=
  (Tr.node (-1225490196078431372549019608) (Tr.node (-694444444444444444444444444) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (297619047619047619047619047)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (651041666666666666666666666) (Tr.node
    (-220458553791887125220458553) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3955 : Tr ℤ :=
  (Tr.node (0) (Tr.node (852826510721247563352826511) (Tr.node (-416666666666666666666666666)
    .nil .nil) (Tr.node (0) (Tr.node (-373412994772218073188946975) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (571646341463414634146341464) (Tr.node (234962406015037593984962406) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (384024577572964669738863287) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1502403846153846153846153847`. -/
def branch3956 : Tr ℤ :=
  (Tr.node (1502403846153846153846153847) (Tr.node (-912408759124087591240875912) .nil (Tr.node
    (0) (Tr.node (328947368421052631578947368) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (710227272727272727272727272) .nil .nil) (Tr.node (0) (Tr.node (-424088210347752332485156912)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1193576388888888888888888890`. -/
def branch3957 : Tr ℤ :=
  (Tr.node (1193576388888888888888888890) (Tr.node (-878220140515222482435597189) (Tr.node
    (-532481363152289669861554845) .nil .nil) (Tr.node (0) (Tr.node (258264462809917355371900826)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (372023809523809523809523809) (Tr.node
    (-292911540714704159343878148) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-418410041841004184100418410) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3958 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666667) (Tr.node (-616522811344019728729963008)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-675675675675675675675675675) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3959 : Tr ℤ :=
  (Tr.node (0) (Tr.node (710227272727272727272727272) (Tr.node (385802469135802469135802469) .nil
    .nil) (Tr.node (0) (Tr.node (280583613916947250280583613) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-699300699300699300699300699) (Tr.node (-201612903225806451612903225) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3960 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-881168177240684793554884190) (Tr.node (493096646942800788954635108)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-578703703703703703703703703) (Tr.node
    (-310366232153941651148355058) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1348920863309352517985611512`. -/
def branch3961 : Tr ℤ :=
  (Tr.node (-1348920863309352517985611512) (Tr.node (946969696969696969696969696) .nil (Tr.node
    (0) (Tr.node (-352360817477096546863988724) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-768049155145929339477726574) (Tr.node (280583613916947250280583613) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `6218539677287450000849693376`. -/
def branch3962 : Tr ℤ :=
  (Tr.node (6218539677287450000849693376) (Tr.node (-2776060567043400471055630463) (Tr.node (0)
    (Tr.node (0) branch3680 branch3953) (Tr.node (0) branch3954 branch3955)) (Tr.node (0)
    (Tr.node (-1316937031222745508459794177) branch3682 branch3818) (Tr.node (0) branch3956
    branch3424))) (Tr.node (0) (Tr.node (3090770908753364893715770912) (Tr.node
    (1922123015873015873015873018) branch3683 branch3556) (Tr.node (0) branch3957 branch3958))
    (Tr.node (0) (Tr.node (-1528439153439153439153439155) branch3959 branch3960) (Tr.node (0)
    branch3961 branch3821))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1062925170068027210884353742`. -/
def branch3963 : Tr ℤ :=
  (Tr.node (1062925170068027210884353742) (Tr.node (-751503006012024048096192385) (Tr.node
    (473484848484848484848484848) .nil .nil) (Tr.node (0) (Tr.node (173611111111111111111111111)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (496031746031746031746031746) .nil .nil) (Tr.node (0)
    (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3964 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-892857142857142857142857142) (Tr.node (470809792843691148775894538)
    .nil .nil) (Tr.node (0) (Tr.node (-358422939068100358422939068) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (694444444444444444444444444) (Tr.node (-302846759539672925499697153) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1086097946287519747235387047`. -/
def branch3965 : Tr ℤ :=
  (Tr.node (-1086097946287519747235387047) (Tr.node (801282051282051282051282051) (Tr.node
    (480769230769230769230769230) .nil .nil) (Tr.node (0) (Tr.node (306372549019607843137254901)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node (250000000000000000000000000) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (303398058252427184466019417) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3966 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-860373647984267453294001967) .nil .nil) (Tr.node (0) (Tr.node
    (793650793650793650793650793) (Tr.node (-212585034013605442176870748) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-451671183378500451671183378) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1275510204081632653061224491`. -/
def branch3967 : Tr ℤ :=
  (Tr.node (-1275510204081632653061224491) (Tr.node (-651041666666666666666666667) (Tr.node
    (520833333333333333333333333) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (568181818181818181818181818) (Tr.node (247279920870425321463897131) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-426985482493595217762596071) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3968 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-537056928034371643394199785) .nil .nil) (Tr.node (0)
    (Tr.node (288350634371395617070357554) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (694444444444444444444444444) (Tr.node (284090909090909090909090909) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1175213675213675213675213676`. -/
def branch3969 : Tr ℤ :=
  (Tr.node (-1175213675213675213675213676) (Tr.node (771604938271604938271604939) .nil (Tr.node
    (0) (Tr.node (254065040650406504065040650) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0)
    (Tr.node (-288850375505488157134604274) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-410172272354388843314191960) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3970 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-946969696969696969696969696) (Tr.node (-598802395209580838323353293)
    .nil .nil) (Tr.node (0) (Tr.node (-371195248700816629547141796) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (595238095238095238095238095) (Tr.node (259605399792315680166147455) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (343406593406593406593406593) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3971 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-968992248062015503875968992) (Tr.node (416666666666666666666666666)
    .nil .nil) (Tr.node (0) (Tr.node (-279017857142857142857142857) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (645994832041343669250645994) (Tr.node (-204248366013071895424836601) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-432900432900432900432900432) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3972 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3559141609441844136740771120) (Tr.node (-1818783068783068783068783071)
    (Tr.node (-1501035196687370600414078677) branch3963 branch3964) (Tr.node (0) branch3691
    branch3823)) (Tr.node (0) (Tr.node (-2423666225749559082892416227) branch3965 branch3966)
    (Tr.node (0) branch3967 branch3826))) (Tr.node (0) (Tr.node (3235207850750613908508645353)
    (Tr.node (-1463043129709796376463043133) branch3827 branch3828) (Tr.node (0) branch3968
    branch3829)) (Tr.node (0) (Tr.node (2331349206349206349206349208) branch3969 branch3970)
    (Tr.node (0) branch3971 branch3697))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1091269841269841269841269842`. -/
def branch3973 : Tr ℤ :=
  (Tr.node (1091269841269841269841269842) (Tr.node (732421875000000000000000000) (Tr.node
    (-522466039707419017763845350) .nil .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (534188034188034188034188034) (Tr.node (-289855072463768115942028985) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3974 : Tr ℤ :=
  (Tr.node (0) (Tr.node (982704402515723270440251572) (Tr.node (-603136308805790108564535585)
    .nil .nil) (Tr.node (0) (Tr.node (325520833333333333333333333) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (543478260869565217391304348) (Tr.node (300480769230769230769230769) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3975 : Tr ℤ :=
  (Tr.node (0) (Tr.node (771604938271604938271604939) (Tr.node (-580720092915214866434378629)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-558035714285714285714285714) (Tr.node
    (-306936771025168815224063842) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1194267515923566878980891721`. -/
def branch3976 : Tr ℤ :=
  (Tr.node (-1194267515923566878980891721) .nil (Tr.node (0) (Tr.node
    (651041666666666666666666666) (Tr.node (245821042281219272369714847) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (317258883248730964467005076) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868055555555555555555555556`. -/
def branch3977 : Tr ℤ :=
  (Tr.node (868055555555555555555555556) (Tr.node (631313131313131313131313131) .nil .nil)
    (Tr.node (0) (Tr.node (500000000000000000000000000) .nil .nil) (Tr.node (0) (Tr.node
    (-396510705789056304520222045) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1519097222222222222222222223`. -/
def branch3978 : Tr ℤ :=
  (Tr.node (-1519097222222222222222222223) (Tr.node (-874125874125874125874125874) .nil (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0)
    (Tr.node (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-417710944026733500417710944) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1329787234042553191489361704`. -/
def branch3979 : Tr ℤ :=
  (Tr.node (-1329787234042553191489361704) (Tr.node (864055299539170506912442396) (Tr.node
    (520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node (263713080168776371308016877)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (402576489533011272141706924) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3980 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3518599480637893201560434164) (Tr.node (0) (Tr.node
    (1647534013605442176870748300) branch3699 branch3198) (Tr.node (0) branch3973 branch3974))
    (Tr.node (0) (Tr.node (1818783068783068783068783069) branch3701 branch3975) (Tr.node (0)
    branch3976 branch3834))) (Tr.node (0) (Tr.node (-2198783997029611064698784002) (Tr.node
    (1836867559523809523809523810) branch3977 branch3835) (Tr.node (0) branch3978 branch3836))
    (Tr.node (0) (Tr.node (0) branch3705 branch3571) (Tr.node (0) branch3979 branch3837))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1079776422764227642276422765`. -/
def branch3981 : Tr ℤ :=
  (Tr.node (1079776422764227642276422765) (Tr.node (-558035714285714285714285715) .nil (Tr.node
    (0) (Tr.node (-327868852459016393442622950) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (617283950617283950617283950) .nil .nil) (Tr.node (0) (Tr.node (378787878787878787878787878)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3982 : Tr ℤ :=
  (Tr.node (0) (Tr.node (833333333333333333333333334) (Tr.node (537634408602150537634408602) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (595238095238095238095238095) (Tr.node
    (251762336354481369587109768) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-438212094653812445223488168) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3983 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (459558823529411764705882352) .nil .nil) (Tr.node (0)
    (Tr.node (325520833333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (599520383693045563549160671) (Tr.node (-291205591147350029120559114) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3984 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-943905070118662351672060411) (Tr.node (456204379562043795620437956)
    .nil .nil) (Tr.node (0) (Tr.node (-283446712018140589569160997) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-663716814159292035398230089) .nil .nil) (Tr.node (0) (Tr.node
    (-464252553389043639740018570) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3985 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-799573560767590618336886994) (Tr.node (487329434697855750487329434)
    .nil .nil) (Tr.node (0) (Tr.node (-208333333333333333333333333) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (264550264550264550264550264) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-404203718674211802748585286) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3986 : Tr ℤ :=
  (Tr.node (0) (Tr.node (913742690058479532163742690) (Tr.node (-434027777777777777777777777)
    .nil .nil) (Tr.node (0) (Tr.node (-366300366300366300366300366) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-837520938023450586264656616) (Tr.node (269396551724137931034482758) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (337837837837837837837837837) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3987 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-925925925925925925925925926) (Tr.node (-372023809523809523809523809)
    .nil .nil) (Tr.node (0) (Tr.node (-349895031490552834149755073) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-756429652042360060514372163) (Tr.node (222419928825622775800711743) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1519097222222222222222222223`. -/
def branch3988 : Tr ℤ :=
  (Tr.node (1519097222222222222222222223) (Tr.node (0) (Tr.node (445632798573975044563279857)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-496031746031746031746031746) (Tr.node
    (277777777777777777777777777) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-420521446593776282590412111) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1451352145796590241034685481`. -/
def branch3989 : Tr ℤ :=
  (Tr.node (1451352145796590241034685481) (Tr.node (-822368421052631578947368421) (Tr.node
    (-554938956714761376248612652) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-775193798449612403100775193) (Tr.node (289351851851851851851851851) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3990 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2828043377234191080952196268) (Tr.node (-3299127810846560846560846565)
    (Tr.node (-1475376475376475376475376476) branch3981 branch3982) (Tr.node (0) branch3983
    branch3984)) (Tr.node (0) (Tr.node (0) branch3985 branch3986) (Tr.node (0) branch3987
    branch3840))) (Tr.node (0) (Tr.node (-1763789592736961158013789596) (Tr.node
    (1830940709617180205415499536) branch3841 branch3842) (Tr.node (0) branch3988 branch3843))
    (Tr.node (0) (Tr.node (-1661346905912123303427651256) branch3714 branch3844) (Tr.node (0)
    branch3989 branch3716))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3991 : Tr ℤ :=
  (Tr.node (0) (Tr.node (992063492063492063492063492) (Tr.node (-562429696287964004499437570)
    .nil .nil) (Tr.node (0) (Tr.node (-356887937187723054960742326) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-578703703703703703703703703) (Tr.node (-301750150875075437537718768) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-284090909090909090909090909) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3992 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-850340136054421768707482993) (Tr.node (-325520833333333333333333333)
    .nil .nil) (Tr.node (0) (Tr.node (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (625000000000000000000000000) (Tr.node (-205592105263157894736842105) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-413564929693961952026468155) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3993 : Tr ℤ :=
  (Tr.node (0) (Tr.node (771604938271604938271604939) (Tr.node (437062937062937062937062937) .nil
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-831946755407653910149750415) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1456093189964157706093189965`. -/
def branch3994 : Tr ℤ :=
  (Tr.node (1456093189964157706093189965) (Tr.node (852272727272727272727272727) (Tr.node
    (473484848484848484848484848) .nil .nil) (Tr.node (0) (Tr.node (-217013888888888888888888888)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (563063063063063063063063063) (Tr.node
    (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (392464678178963893249607535) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1356015779092702169625246549`. -/
def branch3995 : Tr ℤ :=
  (Tr.node (-1356015779092702169625246549) (Tr.node (880281690140845070422535211) (Tr.node
    (-533617929562433297758804695) .nil .nil) (Tr.node (0) (Tr.node
    (-345065562456866804692891649) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-734214390602055800293685756) (Tr.node (256147540983606557377049180) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3996 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-982042648709315375982042650) .nil (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (237642585551330798479087452) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-469483568075117370892018779) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1140132669983416252072968492`. -/
def branch3997 : Tr ℤ :=
  (Tr.node (-1140132669983416252072968492) (Tr.node (744047619047619047619047619) (Tr.node
    (476190476190476190476190476) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) (Tr.node
    (274122807017543859649122807) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (390625000000000000000000000) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1674107142857142857142857144`. -/
def branch3998 : Tr ℤ :=
  (Tr.node (-1674107142857142857142857144) (Tr.node (791139240506329113924050633) .nil (Tr.node
    (0) (Tr.node (-352858151023288637967537050) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-770416024653312788906009244) (Tr.node (-186011904761904761904761904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3901317327259951804210616942`. -/
def branch3999 : Tr ℤ :=
  (Tr.node (-3901317327259951804210616942) (Tr.node (0) (Tr.node (-1718706488443330548593706490)
    (Tr.node (-1254427390791027154663518303) branch3718 branch3991) (Tr.node (0) branch3992
    branch3215)) (Tr.node (0) (Tr.node (1866732804232804232804232806) branch3720 branch3993)
    (Tr.node (0) branch3994 branch3846))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1785714285714285714285714287) branch3847 branch3848) (Tr.node (0) branch3995 branch3996))
    (Tr.node (0) (Tr.node (1968143738977072310405643743) branch3997 branch3850) (Tr.node (0)
    branch3998 branch3724))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `861528822055137844611528822`. -/
def branch4000 : Tr ℤ :=
  (Tr.node (861528822055137844611528822) (Tr.node (753012048192771084337349397) (Tr.node
    (-495540138751238850346878097) .nil .nil) (Tr.node (0) (Tr.node
    (-328731097961867192636423405) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4001 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (578703703703703703703703703)
    .nil .nil) (Tr.node (0) (Tr.node (-376222723852520692249811888) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (625000000000000000000000000) (Tr.node (-315457413249211356466876971) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (248015873015873015873015873) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1264880952380952380952380953`. -/
def branch4002 : Tr ℤ :=
  (Tr.node (1264880952380952380952380953) (Tr.node (-806451612903225806451612903) .nil (Tr.node
    (0) (Tr.node (310559006211180124223602484) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (631313131313131313131313131) (Tr.node (214776632302405498281786941) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4003 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-865479723046488625123639961) (Tr.node (-588928150765606595995288574)
    .nil .nil) (Tr.node (0) (Tr.node (275330396475770925110132158) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-520833333333333333333333333) (Tr.node (298685782556750298685782556) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4004 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (700280112044817927170868347) (Tr.node
    (-297441998810232004759071980) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch4005 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-744047619047619047619047619) (Tr.node
    (487329434697855750487329434) .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-709219858156028368794326241) (Tr.node
    (-289184499710815500289184499) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (307881773399014778325123152) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4006 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-908618899273104880581516097) .nil (Tr.node (0) (Tr.node
    (-371747211895910780669144981) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-649913344887348353552859618) (Tr.node (-212585034013605442176870748) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (400641025641025641025641025) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1176633444075304540420819492`. -/
def branch4007 : Tr ℤ :=
  (Tr.node (-1176633444075304540420819492) (Tr.node (-974025974025974025974025974) (Tr.node
    (508130081300813008130081300) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-504032258064516129032258064) (Tr.node (-300300300300300300300300300) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (360750360750360750360750360) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4008 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4835641317365002169993776152) (Tr.node (-2105604146420472951085195986)
    (Tr.node (0) branch4000 branch3852) (Tr.node (0) branch3727 branch4001)) (Tr.node (0)
    (Tr.node (1899388227513227513227513230) branch4002 branch4003) (Tr.node (0) branch4004
    branch3855))) (Tr.node (0) (Tr.node (3376534469892865882840820187) (Tr.node
    (-1493208967435771559482899690) branch3856 branch3857) (Tr.node (0) branch3596 branch3858))
    (Tr.node (0) (Tr.node (2308802308802308802308802312) branch4005 branch4006) (Tr.node (0)
    branch4007 branch3732))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `8297596546921896898341654986`. -/
def branch4009 : Tr ℤ :=
  (Tr.node (8297596546921896898341654986) (Tr.node (-8244230322828473114082495568) (Tr.node
    (-5930261354041678266333121166) (Tr.node (7199968096129114205573860326) branch3871
    branch3881) (Tr.node (0) branch3888 branch3898)) (Tr.node (0) (Tr.node
    (-4997886021009151167145265019) branch3908 branch3919) (Tr.node (0) branch3927 branch3935)))
    (Tr.node (0) (Tr.node (-6976501125771275606180409927) (Tr.node
    (-4951481313272302143369246966) branch3942 branch3952) (Tr.node (0) branch3962 branch3972))
    (Tr.node (0) (Tr.node (0) branch3980 branch3990) (Tr.node (0) branch3999 branch4008))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `985360360360360360360360361`. -/
def branch4010 : Tr ℤ :=
  (Tr.node (985360360360360360360360361) (Tr.node (-651041666666666666666666666) (Tr.node
    (462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (541125541125541125541125541) (Tr.node
    (-279017857142857142857142857) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (292740046838407494145199063) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4011 : Tr ℤ :=
  (Tr.node (0) (Tr.node (767543859649122807017543860) (Tr.node (527426160337552742616033755) .nil
    .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-446428571428571428571428571) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4012 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (239463601532567049808429118) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (366568914956011730205278592) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-689338235294117647058823529) (Tr.node (173611111111111111111111111) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-473484848484848484848484848) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-954861111111111111111111112`. -/
def branch4013 : Tr ℤ :=
  (Tr.node (-954861111111111111111111112) (Tr.node (-756048387096774193548387097) (Tr.node
    (-372023809523809523809523809) .nil .nil) (Tr.node (0) (Tr.node (246548323471400394477317554)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4014 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-959429824561403508771929825) (Tr.node (534188034188034188034188034)
    (Tr.node (251509054325955734406438631) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (668449197860962566844919786) (Tr.node (-315656565656565656565656565) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-466417910447761194029850746) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4015 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1144688644688644688644688645) (Tr.node (-637755102040816326530612244)
    (Tr.node (-172176308539944903581267217) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-385802469135802469135802469) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (589622641509433962264150943) (Tr.node (308641975308641975308641975) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3100513810969403966365059803`. -/
def branch4016 : Tr ℤ :=
  (Tr.node (-3100513810969403966365059803) (Tr.node (0) (Tr.node (-1530722966269841269841269844)
    (Tr.node (-1667217813051146384479717814) branch4010 branch3862) (Tr.node (0) branch3863
    branch3864)) (Tr.node (0) (Tr.node (-1248346560846560846560846564) branch3736 branch4011)
    (Tr.node (0) branch3865 branch4012))) (Tr.node (0) (Tr.node (2785000696184906711222500700)
    (Tr.node (-1541241496598639455782312926) branch4013 branch3739) (Tr.node (0) branch3867
    branch4014)) (Tr.node (0) (Tr.node (1881246325690770135214579662) branch3868 branch3869)
    (Tr.node (0) branch3870 branch4015))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4017 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444444) (Tr.node (368731563421828908554572271) .nil
    .nil) (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-393081761006289308176100628) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4018 : Tr ℤ :=
  (Tr.node (0) (Tr.node (810185185185185185185185185) (Tr.node (0) (Tr.node
    (225225225225225225225225225) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-374251497005988023952095808) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (548245614035087719298245614) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (434027777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1060956790123456790123456791`. -/
def branch4019 : Tr ℤ :=
  (Tr.node (-1060956790123456790123456791) (Tr.node (744047619047619047619047619) (Tr.node
    (443262411347517730496453900) .nil .nil) (Tr.node (0) (Tr.node (250501002004008016032064128)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (274122807017543859649122807) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (386996904024767801857585139) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4020 : Tr ℤ :=
  (Tr.node (0) (Tr.node (905797101449275362318840580) (Tr.node (555555555555555555555555555) .nil
    .nil) (Tr.node (0) (Tr.node (304136253041362530413625304) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (568181818181818181818181818) (Tr.node (289351851851851851851851851) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4021 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969698) (Tr.node (-631313131313131313131313131)
    (Tr.node (-275330396475770925110132158) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-320512820512820512820512820) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-987787356321839080459770115`. -/
def branch4022 : Tr ℤ :=
  (Tr.node (-987787356321839080459770115) (Tr.node (0) (Tr.node (-500000000000000000000000000)
    .nil .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-672043010752688172043010752) (Tr.node (-204248366013071895424836601) .nil
    .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4023 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-810185185185185185185185185) (Tr.node (-372023809523809523809523809)
    .nil .nil) (Tr.node (0) (Tr.node (-361271676300578034682080924) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-608766233766233766233766234) (Tr.node (228519195612431444241316270) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1327614379084967320261437910`. -/
def branch4024 : Tr ℤ :=
  (Tr.node (1327614379084967320261437910) (Tr.node (0) (Tr.node (-534188034188034188034188034)
    .nil .nil) (Tr.node (0) (Tr.node (-214776632302405498281786941) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (-293427230046948356807511737) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-419463087248322147651006711) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1116071428571428571428571432`. -/
def branch4025 : Tr ℤ :=
  (Tr.node (-1116071428571428571428571432) (Tr.node (0) (Tr.node (510204081632653061224489795)
    .nil .nil) (Tr.node (0) (Tr.node (333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-548245614035087719298245614) (Tr.node (-299043062200956937799043062) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4026 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795717592592592592592592595) (Tr.node (-434027777777777777777777777)
    (Tr.node (268817204301075268817204301) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-721153846153846153846153846) .nil .nil) (Tr.node (0) (Tr.node
    (-484496124031007751937984496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4027 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2728065291940587389836699068) (Tr.node (2248459690893901420217209692)
    (Tr.node (-1438492063492063492063492065) branch4017 branch3872) (Tr.node (0) branch3873
    branch4018)) (Tr.node (0) (Tr.node (0) branch4019 branch4020) (Tr.node (0) branch3876
    branch4021))) (Tr.node (0) (Tr.node (-1891922039948355737829422042) (Tr.node (0) branch4022
    branch4023) (Tr.node (0) branch4024 branch3878)) (Tr.node (0) (Tr.node
    (2285879629629629629629629630) branch3879 branch3750) (Tr.node (0) branch4025 branch4026))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-909391534391534391534391535`. -/
def branch4028 : Tr ℤ :=
  (Tr.node (-909391534391534391534391535) (Tr.node (-520833333333333333333333333) (Tr.node
    (-490196078431372549019607843) .nil .nil) (Tr.node (0) (Tr.node (244618395303326810176125244)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (490196078431372549019607843) .nil .nil) (Tr.node (0)
    (Tr.node (-391849529780564263322884012) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1041666666666666666666666667`. -/
def branch4029 : Tr ℤ :=
  (Tr.node (-1041666666666666666666666667) (Tr.node (786163522012578616352201257) .nil (Tr.node
    (0) (Tr.node (-333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (-284738041002277904328018223) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301204819277108433734939759) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4030 : Tr ℤ :=
  (Tr.node (0) (Tr.node (892857142857142857142857143) .nil (Tr.node (0) (Tr.node
    (336927223719676549865229110) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703704) (Tr.node (162760416666666666666666666) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (425170068027210884353741496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4031 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (598086124401913875598086124) (Tr.node
    (205930807248764415156507413) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318066157760814249363867684) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (637755102040816326530612245) (Tr.node (308641975308641975308641975) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1120780590717299578059071730`. -/
def branch4032 : Tr ℤ :=
  (Tr.node (1120780590717299578059071730) (Tr.node (-762195121951219512195121951) .nil (Tr.node
    (0) (Tr.node (288018433179723502304147465) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (211505922165820642978003384) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4033 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-801282051282051282051282052) (Tr.node (534188034188034188034188034)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node
    (287356321839080459770114942) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (422297297297297297297297297) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4034 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-972222222222222222222222223) (Tr.node (461254612546125461254612546)
    (Tr.node (-272331154684095860566448801) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-377643504531722054380664652) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (612745098039215686274509804) .nil .nil) (Tr.node (0) (Tr.node (-336021505376344086021505376)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4035 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1157407407407407407407407407) (Tr.node (-641025641025641025641025641)
    (Tr.node (-277161862527716186252771618) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (714285714285714285714285714) (Tr.node (268817204301075268817204301) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (454545454545454545454545454) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3965446248152547799511189284`. -/
def branch4036 : Tr ℤ :=
  (Tr.node (-3965446248152547799511189284) (Tr.node (3577165078081941714774587601) (Tr.node
    (2180472883597883597883597886) (Tr.node (1339285714285714285714285716) branch4028 branch3882)
    (Tr.node (0) branch3617 branch3753)) (Tr.node (0) (Tr.node (1806515616999487967229902717)
    branch4029 branch4030) (Tr.node (0) branch3883 branch4031))) (Tr.node (0) (Tr.node
    (2881726886661097187412976892) (Tr.node (1570767195767195767195767198) branch4032 branch4033)
    (Tr.node (0) branch3884 branch4034)) (Tr.node (0) (Tr.node (-1508328111946532999164578112)
    branch3622 branch3886) (Tr.node (0) branch3887 branch4035))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-939207650273224043715846995`. -/
def branch4037 : Tr ℤ :=
  (Tr.node (-939207650273224043715846995) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (299760191846522781774580335) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-661375661375661375661375661) (Tr.node (-280898876404494382022471910) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4038 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-992063492063492063492063492) (Tr.node (555555555555555555555555555)
    (Tr.node (203252032520325203252032520) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-375375375375375375375375375) .nil .nil) .nil)) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4039 : Tr ℤ :=
  (Tr.node (0) (Tr.node (972222222222222222222222223) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-704887218045112781954887218) (Tr.node (-224014336917562724014336917) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-478927203065134099616858237) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1116071428571428571428571429`. -/
def branch4040 : Tr ℤ :=
  (Tr.node (-1116071428571428571428571429) (Tr.node (-774793388429752066115702479) (Tr.node
    (457875457875457875457875457) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (-283446712018140589569160997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-399361022364217252396166134) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4041 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) .nil .nil) (Tr.node (0)
    (Tr.node (347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-612745098039215686274509804) (Tr.node (-305623471882640586797066014) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1420454545454545454545454546`. -/
def branch4042 : Tr ℤ :=
  (Tr.node (1420454545454545454545454546) (Tr.node (-892857142857142857142857143) .nil (Tr.node
    (0) (Tr.node (-346260387811634349030470914) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (644329896907216494845360824) (Tr.node (-200320512820512820512820512) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4043 : Tr ℤ :=
  (Tr.node (0) (Tr.node (900205761316872427983539095) (Tr.node (-621890547263681592039800995)
    (Tr.node (-210437710437710437710437710) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (284738041002277904328018223) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-563063063063063063063063063) (Tr.node (277777777777777777777777777) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (435540069686411149825783972) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4044 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1017720306513409961685823755) (Tr.node (-647668393782383419689119170)
    .nil .nil) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-726744186046511627906976744) (Tr.node (-324675324675324675324675324) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-301932367149758454106280193) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4045 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4374433893469860997788977136) (Tr.node (-1984126984126984126984126987)
    (Tr.node (-1984126984126984126984126985) branch4037 branch3491) (Tr.node (0) branch3890
    branch4038)) (Tr.node (0) (Tr.node (-1612693688586545729402872261) branch3891 branch3892)
    (Tr.node (0) branch3893 branch4039))) (Tr.node (0) (Tr.node (-2005684982658666869193184985)
    (Tr.node (-1448412698412698412698412700) branch4040 branch4041) (Tr.node (0) branch4042
    branch4043)) (Tr.node (0) (Tr.node (0) branch3895 branch3896) (Tr.node (0) branch3897
    branch4044))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4046 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-735294117647058823529411765) .nil (Tr.node (0) (Tr.node
    (-325945241199478487614080834) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-652741514360313315926892950) (Tr.node (209380234505862646566164154) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1032282282282282282282282283`. -/
def branch4047 : Tr ℤ :=
  (Tr.node (-1032282282282282282282282283) (Tr.node (651041666666666666666666667) (Tr.node
    (-505050505050505050505050505) .nil .nil) (Tr.node (0) (Tr.node (186011904761904761904761904)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4048 : Tr ℤ :=
  (Tr.node (0) (Tr.node (890313390313390313390313390) (Tr.node (-580046403712296983758700696)
    .nil .nil) (Tr.node (0) (Tr.node (350140056022408963585434173) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (538793103448275862068965517) (Tr.node (-306748466257668711656441717) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-277777777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4049 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1019813519813519813519813520) (Tr.node (-462962962962962962962962962)
    (Tr.node (-274423710208562019758507135) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node (0)
    (Tr.node (306372549019607843137254901) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4050 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-651041666666666666666666666) (Tr.node (-497017892644135188866799204)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-666666666666666666666666666) (Tr.node (-281848928974069898534385569) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4051 : Tr ℤ :=
  (Tr.node (0) (Tr.node (736531986531986531986531987) .nil (Tr.node (0) (Tr.node
    (314070351758793969849246231) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (730994152046783625730994152) (Tr.node (227686703096539162112932604) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-440917107583774250440917107) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1068913480885311871227364187`. -/
def branch4052 : Tr ℤ :=
  (Tr.node (-1068913480885311871227364187) (Tr.node (-771604938271604938271604938) (Tr.node
    (514403292181069958847736625) .nil .nil) (Tr.node (0) (Tr.node (-351617440225035161744022503)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-764525993883792048929663608) (Tr.node
    (-224014336917562724014336917) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4053 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) (Tr.node
    (263713080168776371308016877) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-712927756653992395437262357) (Tr.node (241779497098646034816247582) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4054 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2269177614395497813720790522) (Tr.node (2220332577475434618291761151)
    (Tr.node (-1204648526077097505668934242) branch4046 branch3899) (Tr.node (0) branch3900
    branch3901)) (Tr.node (0) (Tr.node (1752645502645502645502645504) branch4047 branch4048)
    (Tr.node (0) branch3903 branch4049))) (Tr.node (0) (Tr.node (2896237990810359231411862991)
    (Tr.node (1870173745173745173745173746) branch4050 branch4051) (Tr.node (0) branch3904
    branch3905)) (Tr.node (0) (Tr.node (1845134755291005291005291009) branch3637 branch3906)
    (Tr.node (0) branch4052 branch4053))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-931571815718157181571815720`. -/
def branch4055 : Tr ℤ :=
  (Tr.node (-931571815718157181571815720) (Tr.node (694444444444444444444444444) (Tr.node
    (-493096646942800788954635108) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) (Tr.node (245098039215686274509803921) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-393700787401574803149606299) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4056 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-940860215053763440860215054) (Tr.node (578703703703703703703703703)
    (Tr.node (-270855904658721560130010834) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-244140625000000000000000000) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-595238095238095238095238095) .nil .nil) (Tr.node (0) (Tr.node (385802469135802469135802469)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4057 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-852826510721247563352826511) (Tr.node (438596491228070175438596491)
    .nil .nil) (Tr.node (0) (Tr.node (-366032210834553440702781844) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (520833333333333333333333333) (Tr.node (-217013888888888888888888888) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4058 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604939) (Tr.node (260416666666666666666666666)
    .nil .nil) (Tr.node (0) (Tr.node (-331125827814569536423841059) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-673854447439353099730458221) (Tr.node (-192901234567901234567901234) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1129518072289156626506024098`. -/
def branch4059 : Tr ℤ :=
  (Tr.node (-1129518072289156626506024098) (Tr.node (886524822695035460992907801) (Tr.node
    (-535331905781584582441113490) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (612745098039215686274509803) (Tr.node (283446712018140589569160997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-288018433179723502304147465) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4060 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-992063492063492063492063493) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (593354430379746835443037974) (Tr.node (238095238095238095238095238) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (429553264604810996563573883) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4061 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-874681933842239185750636133) (Tr.node (-496031746031746031746031746)
    (Tr.node (231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (291375291375291375291375291) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-324254215304798962386511024) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4062 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2674899335490566889747954369) (Tr.node (-1717739564961787184009406235)
    (Tr.node (1632771164021164021164021166) branch4055 branch3910) (Tr.node (0) branch3911
    branch4056)) (Tr.node (0) (Tr.node (0) branch3912 branch4057) (Tr.node (0) branch3914
    branch3778))) (Tr.node (0) (Tr.node (0) (Tr.node (1727843915343915343915343917) branch4058
    branch3150) (Tr.node (0) branch4059 branch4060)) (Tr.node (0) (Tr.node
    (-1637613378684807256235827667) branch3916 branch3917) (Tr.node (0) branch3918 branch4061))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-916666666666666666666666667`. -/
def branch4063 : Tr ℤ :=
  (Tr.node (-916666666666666666666666667) (Tr.node (739644970414201183431952662) (Tr.node
    (-365497076023391812865497076) .nil .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-656167979002624671916010498) (Tr.node (-279955207166853303471444568) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1215277777777777777777777777`. -/
def branch4064 : Tr ℤ :=
  (Tr.node (-1215277777777777777777777777) (Tr.node (-791139240506329113924050633) .nil (Tr.node
    (0) (Tr.node (277777777777777777777777777) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-684931506849315068493150684) (Tr.node (-186011904761904761904761904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4065 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1034278959810874704491725769) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (-476190476190476190476190476) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-979344729344729344729344729`. -/
def branch4066 : Tr ℤ :=
  (Tr.node (-979344729344729344729344729) (Tr.node (694444444444444444444444444) (Tr.node
    (-499001996007984031936127744) .nil .nil) (Tr.node (0) (Tr.node (247524752475247524752475247)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-434027777777777777777777777) (Tr.node
    (-282485875706214689265536723) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4067 : Tr ℤ :=
  (Tr.node (0) (Tr.node (860881542699724517906336088) (Tr.node (-572082379862700228832951945)
    .nil .nil) (Tr.node (0) (Tr.node (338753387533875338753387533) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-595238095238095238095238095) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4068 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-617283950617283950617283950)
    (Tr.node (257731958762886597938144329) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (263713080168776371308016877) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-469043151969981238273921200) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4069 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-883838383838383838383838385) .nil (Tr.node (0) (Tr.node
    (-369276218611521418020679468) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-639931740614334470989761092) (Tr.node (-219298245614035087719298245) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4070 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (534188034188034188034188034) (Tr.node
    (207986688851913477537437603) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-387596899224806201550387596) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (625000000000000000000000000) (Tr.node (295508274231678486997635933) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3676117476377603173318457718`. -/
def branch4071 : Tr ℤ :=
  (Tr.node (-3676117476377603173318457718) (Tr.node (3754909787076650709483582311) (Tr.node
    (2301036155202821869488536157) (Tr.node (0) branch4063 branch3921) (Tr.node (0) branch3922
    branch3923)) (Tr.node (0) (Tr.node (-1331569664902998236331569669) branch4064 branch3924)
    (Tr.node (0) branch3925 branch4065))) (Tr.node (0) (Tr.node (-1801830514236529274123259088)
    (Tr.node (-1366427073974243785564540285) branch4066 branch4067) (Tr.node (0) branch3521
    branch4068)) (Tr.node (0) (Tr.node (0) branch3654 branch4069) (Tr.node (0) branch3926
    branch4070))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4072 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-788288288288288288288288289) (Tr.node (541125541125541125541125541)
    .nil .nil) (Tr.node (0) (Tr.node (268817204301075268817204301) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-303030303030303030303030303) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4073 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-375939849624060150375939849) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-667259786476868327402135232) (Tr.node (-205592105263157894736842105) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (438596491228070175438596491) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4074 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-588235294117647058823529411) .nil .nil) (Tr.node (0)
    (Tr.node (320512820512820512820512820) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-631313131313131313131313131) (Tr.node (257201646090534979423868312) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4075 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1064476885644768856447688564) (Tr.node (-636132315521628498727735368)
    (Tr.node (-217013888888888888888888888) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-239463601532567049808429118) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (706214689265536723163841807) (Tr.node (297619047619047619047619047) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-479846449136276391554702495) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `909391534391534391534391535`. -/
def branch4076 : Tr ℤ :=
  (Tr.node (909391534391534391534391535) (Tr.node (0) (Tr.node (-503018108651911468812877263)
    .nil .nil) (Tr.node (0) (Tr.node (-332005312084993359893758300) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (262605042016806722689075630) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4077 : Tr ℤ :=
  (Tr.node (0) (Tr.node (714869281045751633986928105) (Tr.node (432525951557093425605536332) .nil
    .nil) (Tr.node (0) (Tr.node (-277777777777777777777777777) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (578703703703703703703703704) .nil .nil) (Tr.node (0) (Tr.node
    (-445632798573975044563279857) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1041666666666666666666666668`. -/
def branch4078 : Tr ℤ :=
  (Tr.node (1041666666666666666666666668) (Tr.node (744047619047619047619047619) .nil .nil)
    (Tr.node (0) (Tr.node (555555555555555555555555555) (Tr.node (-212585034013605442176870748)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-421585160202360876897133220) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4079 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1073883161512027491408934708) (Tr.node (543478260869565217391304347)
    (Tr.node (205254515599343185550082101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-686813186813186813186813187) (Tr.node (307125307125307125307125307) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4080 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1001602564102564102564102565) (Tr.node (0) (Tr.node
    (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (356125356125356125356125356) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (669642857142857142857142857) .nil .nil) (Tr.node (0) (Tr.node (425170068027210884353741496)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4081 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4642223383061651199976139465) (Tr.node (0) (Tr.node
    (-1514202172096908939014202172) branch3657 branch4072) (Tr.node (0) branch3928 branch4073))
    (Tr.node (0) (Tr.node (-1652027680991095625241966707) branch3930 branch4074) (Tr.node (0)
    branch3931 branch4075))) (Tr.node (0) (Tr.node (-2055583663555799778709995432) (Tr.node
    (-2190806878306878306878306879) branch4076 branch4077) (Tr.node (0) branch4078 branch4079))
    (Tr.node (0) (Tr.node (-1736862674362674362674362678) branch3933 branch3796) (Tr.node (0)
    branch3934 branch4080))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-898692810457516339869281046`. -/
def branch4082 : Tr ℤ :=
  (Tr.node (-898692810457516339869281046) (Tr.node (-733855185909980430528375734) (Tr.node
    (406504065040650406504065040) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-422297297297297297297297297) (Tr.node (-279173646007816862088218872) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-390930414386239249413604378) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1157407407407407407407407408`. -/
def branch4083 : Tr ℤ :=
  (Tr.node (1157407407407407407407407408) (Tr.node (-694444444444444444444444444) (Tr.node
    (440140845070422535211267605) .nil .nil) (Tr.node (0) (Tr.node (276854928017718715393133997)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (626566416040100250626566416) (Tr.node
    (-284252416145537237066515065) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4084 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-830959164292497625830959164) .nil (Tr.node (0) (Tr.node
    (-363636363636363636363636363) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-617792421746293245469522241) (Tr.node (229779411764705882352941176) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-446827524575513851653261840) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4085 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-794732061762034514078110808) (Tr.node (496031746031746031746031746)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-496031746031746031746031746) (Tr.node
    (292397660818713450292397660) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-440528634361233480176211453) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4086 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-670840787119856887298747764) (Tr.node (-196540880503144654088050314) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-466853408029878618113912231) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4087 : Tr ℤ :=
  (Tr.node (0) (Tr.node (930059523809523809523809524) (Tr.node (-590318772136953955135773317)
    .nil .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-634517766497461928934010152) (Tr.node (-309597523219814241486068111) .nil
    .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4088 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1076260762607626076260762608) (Tr.node (530785562632696390658174097)
    (Tr.node (-276701715550636413945766463) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (281531531531531531531531531) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (459558823529411764705882352) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3297294096780062643487809824`. -/
def branch4089 : Tr ℤ :=
  (Tr.node (-3297294096780062643487809824) (Tr.node (-2187306813792382552993758428) (Tr.node (0)
    (Tr.node (1343419312169312169312169314) branch4082 branch3533) (Tr.node (0) branch3936
    branch3798)) (Tr.node (0) (Tr.node (0) branch4083 branch4084) (Tr.node (0) branch3937
    branch3801))) (Tr.node (0) (Tr.node (2871354819340016708437761072) (Tr.node
    (1653439153439153439153439154) branch3668 branch4085) (Tr.node (0) branch3938 branch4086))
    (Tr.node (0) (Tr.node (-1451049829214386176411492870) branch3940 branch4087) (Tr.node (0)
    branch3805 branch4088))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `848765432098765432098765433`. -/
def branch4090 : Tr ℤ :=
  (Tr.node (848765432098765432098765433) (Tr.node (-612745098039215686274509803) (Tr.node
    (-492610837438423645320197044) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (626566416040100250626566416) (Tr.node
    (-217013888888888888888888888) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4091 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) (Tr.node
    (202922077922077922077922077) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (351617440225035161744022503) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (600961538461538461538461539) (Tr.node (-314267756128221244500314267) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4092 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1045400238948626045400238949) (Tr.node (-434027777777777777777777777)
    (Tr.node (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-700934579439252336448598131) (Tr.node (240384615384615384615384615) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063493`. -/
def branch4093 : Tr ℤ :=
  (Tr.node (-992063492063492063492063493) (Tr.node (669642857142857142857142857) (Tr.node
    (-500500500500500500500500500) .nil .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-282965478211658177702320316) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (368188512518409425625920471) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4094 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555555) (Tr.node (-574052812858783008036739380)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-609756097560975609756097561) (Tr.node (292397660818713450292397660) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (332446808510638297872340425) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4095 : Tr ℤ :=
  (Tr.node (0) (Tr.node (911458333333333333333333334) (Tr.node (-619578686493184634448574969)
    (Tr.node (238549618320610687022900763) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (679347826086956521739130434) (Tr.node (306372549019607843137254901) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4096 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-645161290322580645161290322) (Tr.node
    (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (372023809523809523809523809) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (672043010752688172043010753) (Tr.node (269687162891046386192017259) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4097 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1686507936507936507936507938) (Tr.node
    (1729910714285714285714285716) branch4090 branch3944) (Tr.node (0) branch3945 branch4091))
    (Tr.node (0) (Tr.node (-1557083561393906221492428391) branch3673 branch3809) (Tr.node (0)
    branch3947 branch4092))) (Tr.node (0) (Tr.node (2770178088845852003746740591) (Tr.node
    (1645565633660871756109851350) branch4093 branch4094) (Tr.node (0) branch3948 branch4095))
    (Tr.node (0) (Tr.node (2116402116402116402116402121) branch3949 branch3950) (Tr.node (0)
    branch3951 branch4096))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1054067460317460317460317461`. -/
def branch4098 : Tr ℤ :=
  (Tr.node (1054067460317460317460317461) (Tr.node (-739644970414201183431952662) (Tr.node
    (-318877551020408163265306122) .nil .nil) (Tr.node (0) (Tr.node
    (-326583932070542129327237099) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (-392156862745098039215686274) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4099 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (544662309368191721132897603) .nil .nil) (Tr.node (0)
    (Tr.node (-364697301239970824215900802) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (516528925619834710743801653) (Tr.node (-307314074984634296250768285) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4100 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1096491228070175438596491228) (Tr.node (548245614035087719298245614)
    (Tr.node (-274876305662451896646509070) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-262605042016806722689075630) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node (434027777777777777777777777)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1072303921568627450980392158`. -/
def branch4101 : Tr ℤ :=
  (Tr.node (1072303921568627450980392158) (Tr.node (0) (Tr.node (414593698175787728026533996)
    .nil .nil) (Tr.node (0) (Tr.node (305250305250305250305250305) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-669344042838018741633199464) (Tr.node (-282326369282891022021456804) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4102 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666667) (Tr.node (-616522811344019728729963008)
    (Tr.node (204248366013071895424836601) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-675675675675675675675675675) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1091983556012332990750256939`. -/
def branch4103 : Tr ℤ :=
  (Tr.node (-1091983556012332990750256939) (Tr.node (946969696969696969696969696) .nil (Tr.node
    (0) (Tr.node (-352360817477096546863988724) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-768049155145929339477726574) (Tr.node (280583613916947250280583613) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4104 : Tr ℤ :=
  (Tr.node (0) (Tr.node (992063492063492063492063493) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (370370370370370370370370370) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (242248062015503875968992248) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-483091787439613526570048309) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5852930071376119951588609633`. -/
def branch4105 : Tr ℤ :=
  (Tr.node (5852930071376119951588609633) (Tr.node (-2696630646927205845057082896) (Tr.node (0)
    (Tr.node (0) branch4098 branch3953) (Tr.node (0) branch3954 branch3955)) (Tr.node (0)
    (Tr.node (-1316937031222745508459794177) branch3682 branch4099) (Tr.node (0) branch3956
    branch4100))) (Tr.node (0) (Tr.node (2880333198315654456005333202) (Tr.node
    (1729221781305114638447971784) branch4101 branch3556) (Tr.node (0) branch3957 branch4102))
    (Tr.node (0) (Tr.node (-1528439153439153439153439155) branch3959 branch3960) (Tr.node (0)
    branch4103 branch4104))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1062925170068027210884353742`. -/
def branch4106 : Tr ℤ :=
  (Tr.node (1062925170068027210884353742) (Tr.node (-751503006012024048096192385) (Tr.node
    (473484848484848484848484848) .nil .nil) (Tr.node (0) (Tr.node (173611111111111111111111111)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (-281056773468240584598088813) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4107 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-950054288816503800217155266) (Tr.node (-610500610500610500610500610)
    (Tr.node (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (297619047619047619047619047) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (405844155844155844155844155) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4108 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-860373647984267453294001967) .nil .nil) (Tr.node (0) (Tr.node
    (595238095238095238095238095) (Tr.node (-212585034013605442176870748) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-451671183378500451671183378) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4109 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    .nil) (Tr.node (0) (Tr.node (-706214689265536723163841808) (Tr.node
    (-321543408360128617363344051) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4110 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-821596244131455399061032865) (Tr.node (-576701268742791234140715109)
    .nil .nil) (Tr.node (0) (Tr.node (271739130434782608695652173) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-548245614035087719298245614) (Tr.node (267094017094017094017094017) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4111 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-685557586837294332723948812) .nil .nil) (Tr.node (0) (Tr.node (450450450450450450450450450)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4112 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795717592592592592592592595) (Tr.node (612745098039215686274509803)
    (Tr.node (268528464017185821697099892) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node (0)
    (Tr.node (305250305250305250305250305) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-486854917234664070107108081) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4113 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3509911391038693402762969473) (Tr.node (-2023031434796140678493619672)
    (Tr.node (-1501035196687370600414078677) branch4106 branch3964) (Tr.node (0) branch3691
    branch4107)) (Tr.node (0) (Tr.node (-2423666225749559082892416227) branch3965 branch4108)
    (Tr.node (0) branch3967 branch4109))) (Tr.node (0) (Tr.node (3042306616182712673940744119)
    (Tr.node (-1463043129709796376463043133) branch3827 branch4110) (Tr.node (0) branch3968
    branch4111)) (Tr.node (0) (Tr.node (2331349206349206349206349208) branch3969 branch3970)
    (Tr.node (0) branch3971 branch4112))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1021241830065359477124183007`. -/
def branch4114 : Tr ℤ :=
  (Tr.node (1021241830065359477124183007) (Tr.node (0) (Tr.node (452079566003616636528028933)
    .nil .nil) (Tr.node (0) (Tr.node (271444082519001085776330076) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (595238095238095238095238095) .nil .nil) (Tr.node (0) (Tr.node
    (-274122807017543859649122807) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4115 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-786163522012578616352201258) (Tr.node (378787878787878787878787878)
    .nil .nil) (Tr.node (0) (Tr.node (-333111259160559626915389740) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (566893424036281179138321995) (Tr.node (213310580204778156996587030) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4116 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1023391812865497076023391813) (Tr.node (0) (Tr.node
    (251004016064257028112449799) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (651041666666666666666666667) (Tr.node (-208333333333333333333333333) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (394944707740916271721958925) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868055555555555555555555556`. -/
def branch4117 : Tr ℤ :=
  (Tr.node (868055555555555555555555556) (Tr.node (631313131313131313131313131) .nil .nil)
    (Tr.node (0) (Tr.node (500000000000000000000000000) (Tr.node (234741784037558685446009389)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-396510705789056304520222045) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4118 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-968992248062015503875968993) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (282805429864253393665158371) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) (Tr.node (303030303030303030303030303) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-467726847521047708138447146) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4119 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (443262411347517730496453900)
    .nil .nil) (Tr.node (0) (Tr.node (-368459837877671333824613117) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (578703703703703703703703704) .nil .nil) (Tr.node (0) (Tr.node
    (434027777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1076494427558257345491388047`. -/
def branch4120 : Tr ℤ :=
  (Tr.node (-1076494427558257345491388047) (Tr.node (864055299539170506912442396) (Tr.node
    (520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node (263713080168776371308016877)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (402576489533011272141706924) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4121 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3518599480637893201560434164) (Tr.node (0) (Tr.node
    (1647534013605442176870748300) branch4114 branch3198) (Tr.node (0) branch3973 branch3974))
    (Tr.node (0) (Tr.node (1599484823169033695349484824) branch4115 branch3975) (Tr.node (0)
    branch3976 branch4116))) (Tr.node (0) (Tr.node (-1934233732479346514434233738) (Tr.node
    (1619853670634920634920634922) branch4117 branch3835) (Tr.node (0) branch3978 branch4118))
    (Tr.node (0) (Tr.node (0) branch3705 branch4119) (Tr.node (0) branch4120 branch3837))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1079776422764227642276422765`. -/
def branch4122 : Tr ℤ :=
  (Tr.node (1079776422764227642276422765) (Tr.node (-558035714285714285714285715) .nil (Tr.node
    (0) (Tr.node (-327868852459016393442622950) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (617283950617283950617283950) (Tr.node (210437710437710437710437710) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4123 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-943905070118662351672060411) (Tr.node (456204379562043795620437956)
    (Tr.node (-217013888888888888888888888) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-283446712018140589569160997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-663716814159292035398230089) .nil .nil) (Tr.node (0) (Tr.node
    (-464252553389043639740018570) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4124 : Tr ℤ :=
  (Tr.node (0) (Tr.node (913742690058479532163742690) (Tr.node (-434027777777777777777777777)
    .nil .nil) (Tr.node (0) (Tr.node (-366300366300366300366300366) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-628140703517587939698492462) (Tr.node (269396551724137931034482758) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (337837837837837837837837837) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1000727802037845705967976711`. -/
def branch4125 : Tr ℤ :=
  (Tr.node (-1000727802037845705967976711) (Tr.node (-694444444444444444444444444) (Tr.node
    (-501504513540621865596790371) .nil .nil) (Tr.node (0) (Tr.node (289351851851851851851851851)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-674763832658569500674763832) (Tr.node
    (-283286118980169971671388101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4126 : Tr ℤ :=
  (Tr.node (0) (Tr.node (759548611111111111111111112) .nil (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (410509031198686371100164203) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1302083333333333333333333335`. -/
def branch4127 : Tr ℤ :=
  (Tr.node (1302083333333333333333333335) (Tr.node (0) (Tr.node (445632798573975044563279857)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-496031746031746031746031746) (Tr.node
    (277777777777777777777777777) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-420521446593776282590412111) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4128 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-621118012422360248447204968) (Tr.node
    (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-379650721336370539104024297) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-683060109289617486338797814) (Tr.node (-243664717348927875243664717) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4129 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-878033205619412515964240104) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (339673913043478260869565217) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-725338491295938104448742746) (Tr.node (-223214285714285714285714285) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4130 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2761905811096624943386058702) (Tr.node (-3299127810846560846560846565)
    (Tr.node (-1475376475376475376475376476) branch4122 branch3982) (Tr.node (0) branch3983
    branch4123)) (Tr.node (0) (Tr.node (0) branch3985 branch4124) (Tr.node (0) branch3987
    branch3840))) (Tr.node (0) (Tr.node (-1763789592736961158013789596) (Tr.node
    (1830940709617180205415499536) branch4125 branch4126) (Tr.node (0) branch4127 branch4128))
    (Tr.node (0) (Tr.node (-1661346905912123303427651256) branch3714 branch3844) (Tr.node (0)
    branch3989 branch4129))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1012731481481481481481481483`. -/
def branch4131 : Tr ℤ :=
  (Tr.node (1012731481481481481481481483) (Tr.node (-742574257425742574257425743) (Tr.node
    (462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (245098039215686274509803921)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (326797385620915032679738562) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4132 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (566893424036281179138321995) (Tr.node
    (-270416441319632233639805300) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (657894736842105263157894736) .nil .nil) (Tr.node (0) (Tr.node (-462534690101757631822386679)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1056067588325652841781874041`. -/
def branch4133 : Tr ℤ :=
  (Tr.node (-1056067588325652841781874041) (Tr.node (0) (Tr.node (462962962962962962962962962)
    .nil .nil) (Tr.node (0) (Tr.node (321750321750321750321750321) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (651041666666666666666666666) (Tr.node (237416904083570750237416904) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4134 : Tr ℤ :=
  (Tr.node (0) (Tr.node (771604938271604938271604939) (Tr.node (437062937062937062937062937) .nil
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-623960066555740432612312812) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4135 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-964506172839506172839506173) (Tr.node (524109014675052410901467505)
    (Tr.node (-179597701149425287356321839) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-383141762452107279693486590) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (657894736842105263157894737) (Tr.node (-320307495195387572069186418) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4136 : Tr ℤ :=
  (Tr.node (0) (Tr.node (701121794871794871794871795) (Tr.node (476190476190476190476190476) .nil
    .nil) (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (286368843069873997709049255) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (424448217317487266553480475) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4137 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-982042648709315375982042650) (Tr.node (0) (Tr.node
    (227066303360581289736603088) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (237642585551330798479087452) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-469483568075117370892018779) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4138 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) (Tr.node (307503075030750307503075030) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (558035714285714285714285715) (Tr.node
    (-310752019888129272840273461) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4139 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-643500643500643500643500643) (Tr.node
    (256937307297019527235354573) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (290697674418604651162790697) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (718390804597701149425287356) (Tr.node (-323624595469255663430420711) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4491097135298407641408592503`. -/
def branch4140 : Tr ℤ :=
  (Tr.node (-4491097135298407641408592503) (Tr.node (0) (Tr.node (-1444583681425786688944583683)
    (Tr.node (-1426603699330972058244785520) branch4131 branch3991) (Tr.node (0) branch3992
    branch4132)) (Tr.node (0) (Tr.node (1866732804232804232804232806) branch4133 branch4134)
    (Tr.node (0) branch3994 branch4135))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1554232804232804232804232806) branch3847 branch4136) (Tr.node (0) branch3995 branch4137))
    (Tr.node (0) (Tr.node (1968143738977072310405643743) branch3997 branch4138) (Tr.node (0)
    branch3998 branch4139))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `861528822055137844611528822`. -/
def branch4141 : Tr ℤ :=
  (Tr.node (861528822055137844611528822) (Tr.node (753012048192771084337349397) (Tr.node
    (-495540138751238850346878097) .nil .nil) (Tr.node (0) (Tr.node
    (-328731097961867192636423405) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) (Tr.node (-231481481481481481481481481) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4142 : Tr ℤ :=
  (Tr.node (0) (Tr.node (714869281045751633986928105) (Tr.node (425170068027210884353741496) .nil
    .nil) (Tr.node (0) (Tr.node (298685782556750298685782556) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-800000000000000000000000000) (Tr.node (-197784810126582278481012658) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-439753737906772207563764291) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4143 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1136363636363636363636363637) (Tr.node (477099236641221374045801526)
    (Tr.node (-276395798783858485351022664) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-385505011565150346954510408) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (616776315789473684210526316) .nil .nil) (Tr.node (0) (Tr.node (-480307396733909702209414024)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1018518518518518518518518520`. -/
def branch4144 : Tr ℤ :=
  (Tr.node (-1018518518518518518518518520) (Tr.node (0) (Tr.node (418760469011725293132328308)
    .nil .nil) (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (508130081300813008130081300) (Tr.node (248015873015873015873015873) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4145 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (-446428571428571428571428571)
    .nil .nil) (Tr.node (0) (Tr.node (-363108206245461147421931735) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-615763546798029556650246306) (Tr.node (254841997961264016309887869) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1446759259259259259259259260`. -/
def branch4146 : Tr ℤ :=
  (Tr.node (1446759259259259259259259260) (Tr.node (0) (Tr.node (403225806451612903225806451)
    .nil .nil) (Tr.node (0) (Tr.node (334224598930481283422459893) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (617283950617283950617283950) .nil .nil) (Tr.node (0) (Tr.node
    (400641025641025641025641025) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4147 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1009227220299884659746251442) (Tr.node (-624219725343320848938826466)
    (Tr.node (264550264550264550264550264) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node (0)
    (Tr.node (-318674314850223072020395156) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-473036896877956480605487228) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4148 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (617283950617283950617283950) (Tr.node
    (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (360750360750360750360750360) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4149 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4453346143403161541486480979) (Tr.node (-1837075682403287129388096094)
    (Tr.node (0) branch4141 branch4142) (Tr.node (0) branch3727 branch4001)) (Tr.node (0)
    (Tr.node (1899388227513227513227513230) branch4002 branch4003) (Tr.node (0) branch4004
    branch4143))) (Tr.node (0) (Tr.node (3376534469892865882840820187) (Tr.node
    (-1235477008672884961544755361) branch4144 branch4145) (Tr.node (0) branch4146 branch4147))
    (Tr.node (0) (Tr.node (2308802308802308802308802312) branch4005 branch4006) (Tr.node (0)
    branch4007 branch4148))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5822012956864036241124258484`. -/
def branch4150 : Tr ℤ :=
  (Tr.node (5822012956864036241124258484) (Tr.node (-7847908754431532705127457385) (Tr.node
    (-6163340484479633782095490123) (Tr.node (6854180676478058190881481998) branch4016
    branch4027) (Tr.node (0) branch4036 branch4045)) (Tr.node (0) (Tr.node
    (-5781920915290177033335317363) branch4054 branch4062) (Tr.node (0) branch4071 branch4081)))
    (Tr.node (0) (Tr.node (-7192986208083476276698232997) (Tr.node
    (-3927137103148224313040404475) branch4089 branch4097) (Tr.node (0) branch4105 branch4113))
    (Tr.node (0) (Tr.node (0) branch4121 branch4130) (Tr.node (0) branch4140 branch4149))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4151 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444445) (Tr.node (0) (Tr.node
    (238095238095238095238095238) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (295508274231678486997635933) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-585937500000000000000000000) (Tr.node (225225225225225225225225225) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4152 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-600961538461538461538461538) (Tr.node
    (201938610662358642972536348) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-372023809523809523809523809) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-651041666666666666666666667) (Tr.node (272925764192139737991266375) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4153 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-568181818181818181818181818) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (568181818181818181818181818) (Tr.node (252525252525252525252525252) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (329815303430079155672823218) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4154 : Tr ℤ :=
  (Tr.node (0) (Tr.node (784050179211469534050179212) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-367647058823529411764705882) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (-452898550724637681159420289) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1275510204081632653061224490`. -/
def branch4155 : Tr ℤ :=
  (Tr.node (1275510204081632653061224490) (Tr.node (868055555555555555555555556) (Tr.node
    (-548245614035087719298245614) .nil .nil) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4156 : Tr ℤ :=
  (Tr.node (0) (Tr.node (972985347985347985347985349) (Tr.node (-637755102040816326530612244)
    (Tr.node (-172176308539944903581267217) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-385802469135802469135802469) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (589622641509433962264150943) (Tr.node (308641975308641975308641975) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3286525715731308728269821707`. -/
def branch4157 : Tr ℤ :=
  (Tr.node (-3286525715731308728269821707) (Tr.node (0) (Tr.node (-1530722966269841269841269844)
    (Tr.node (-1667217813051146384479717814) branch4010 branch4151) (Tr.node (0) branch3863
    branch4152)) (Tr.node (0) (Tr.node (-1248346560846560846560846564) branch3736 branch4011)
    (Tr.node (0) branch3865 branch4012))) (Tr.node (0) (Tr.node (2735397521581732108047897525)
    (Tr.node (-1293225623582766439909297053) branch4013 branch4153) (Tr.node (0) branch3867
    branch4014)) (Tr.node (0) (Tr.node (1881246325690770135214579662) branch3868 branch4154)
    (Tr.node (0) branch4155 branch4156))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4158 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-775709219858156028368794327) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (592417061611374407582938388) (Tr.node (-236742424242424242424242424) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-437062937062937062937062937) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4159 : Tr ℤ :=
  (Tr.node (0) (Tr.node (905797101449275362318840580) (Tr.node (555555555555555555555555555)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (304136253041362530413625304) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (568181818181818181818181818) (Tr.node (289351851851851851851851851) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4160 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-810185185185185185185185185) (Tr.node (-372023809523809523809523809)
    (Tr.node (248015873015873015873015873) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-361271676300578034682080924) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-608766233766233766233766234) (Tr.node (228519195612431444241316270) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4161 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969697) (Tr.node (563063063063063063063063063)
    (Tr.node (-268240343347639484978540772) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (641025641025641025641025641) (Tr.node (258799171842650103519668737) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (398089171974522292993630573) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1116071428571428571428571432`. -/
def branch4162 : Tr ℤ :=
  (Tr.node (-1116071428571428571428571432) (Tr.node (0) (Tr.node (510204081632653061224489795)
    (Tr.node (-161498708010335917312661498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-411184210526315789473684211) (Tr.node (-299043062200956937799043062) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4163 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2467648625273920723170032402) (Tr.node (2385521094402673350041771095)
    (Tr.node (-1438492063492063492063492065) branch4017 branch4158) (Tr.node (0) branch3873
    branch4018)) (Tr.node (0) (Tr.node (0) branch4019 branch4159) (Tr.node (0) branch3876
    branch4021))) (Tr.node (0) (Tr.node (-1631505373281689071162755376) (Tr.node (0) branch4022
    branch4160) (Tr.node (0) branch4024 branch3878)) (Tr.node (0) (Tr.node
    (2285879629629629629629629630) branch3879 branch4161) (Tr.node (0) branch4162 branch4026))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4164 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-723379629629629629629629630) (Tr.node (-560538116591928251121076233)
    (Tr.node (195618153364632237871674491) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (310945273631840796019900497) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (558035714285714285714285715) (Tr.node (-301204819277108433734939759) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4165 : Tr ℤ :=
  (Tr.node (0) (Tr.node (892857142857142857142857143) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (336927223719676549865229110) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703704) (Tr.node (162760416666666666666666666) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (425170068027210884353741496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1201923076923076923076923078`. -/
def branch4166 : Tr ℤ :=
  (Tr.node (-1201923076923076923076923078) (Tr.node (-910194174757281553398058252) (Tr.node
    (-541125541125541125541125541) (Tr.node (-198412698412698412698412698) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node (277777777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (369822485207100591715976331) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4167 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-801282051282051282051282052) (Tr.node (534188034188034188034188034)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (287356321839080459770114942) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (422297297297297297297297297) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4168 : Tr ℤ :=
  (Tr.node (0) (Tr.node (822368421052631578947368421) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-766871165644171779141104294) (Tr.node (223613595706618962432915921) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4169 : Tr ℤ :=
  (Tr.node (0) (Tr.node (964506172839506172839506173) (Tr.node (-641025641025641025641025641)
    (Tr.node (-277161862527716186252771618) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (714285714285714285714285714) (Tr.node (268817204301075268817204301) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (454545454545454545454545454) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3318689408560342353647206836`. -/
def branch4170 : Tr ℤ :=
  (Tr.node (-3318689408560342353647206836) (Tr.node (3721841004007867640700513526) (Tr.node
    (2180472883597883597883597886) (Tr.node (1488095238095238095238095239) branch4028 branch4164)
    (Tr.node (0) branch3617 branch3753)) (Tr.node (0) (Tr.node (1806515616999487967229902717)
    branch4029 branch4165) (Tr.node (0) branch4166 branch4031))) (Tr.node (0) (Tr.node
    (2692332947267157793473582953) (Tr.node (1570767195767195767195767198) branch4032 branch4167)
    (Tr.node (0) branch3884 branch4034)) (Tr.node (0) (Tr.node (-1508328111946532999164578112)
    branch3622 branch3886) (Tr.node (0) branch4168 branch4169))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4171 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-784050179211469534050179212) (Tr.node (-390625000000000000000000000)
    (Tr.node (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-358166189111747851002865329) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (420875420875420875420875420)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1306216931216931216931216932`. -/
def branch4172 : Tr ℤ :=
  (Tr.node (1306216931216931216931216932) (Tr.node (925925925925925925925925925) (Tr.node
    (-545851528384279475982532751) .nil .nil) (Tr.node (0) (Tr.node (291375291375291375291375291)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-757575757575757575757575757) (Tr.node
    (-234962406015037593984962406) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4173 : Tr ℤ :=
  (Tr.node (0) (Tr.node (763888888888888888888888890) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-704887218045112781954887218) (Tr.node (-224014336917562724014336917) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-478927203065134099616858237) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4174 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) (Tr.node
    (-182215743440233236151603498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-612745098039215686274509804) (Tr.node (-305623471882640586797066014) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4175 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-900205761316872427983539095) (Tr.node (448028673835125448028673835)
    (Tr.node (-268817204301075268817204301) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (604838709677419354838709678) (Tr.node (233644859813084112149532710) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (438596491228070175438596491) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1149891774891774891774891777`. -/
def branch4176 : Tr ℤ :=
  (Tr.node (-1149891774891774891774891777) (Tr.node (0) (Tr.node (484496124031007751937984496)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-432525951557093425605536332) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4177 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4341027673839151571161183161) (Tr.node (-1731090546880020564231090550)
    (Tr.node (-1984126984126984126984126985) branch4037 branch4171) (Tr.node (0) branch3890
    branch4038)) (Tr.node (0) (Tr.node (-1364677815570672713529856388) branch3891 branch3892)
    (Tr.node (0) branch4172 branch4173))) (Tr.node (0) (Tr.node (-1748483336568131889769316673)
    (Tr.node (-1198412698412698412698412700) branch4040 branch4174) (Tr.node (0) branch4042
    branch4043)) (Tr.node (0) (Tr.node (0) branch3895 branch4175) (Tr.node (0) branch4176
    branch4044))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4178 : Tr ℤ :=
  (Tr.node (0) (Tr.node (662878787878787878787878788) (Tr.node (-559284116331096196868008948)
    (Tr.node (-198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (266524520255863539445628997) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-300842358604091456077015643) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4179 : Tr ℤ :=
  (Tr.node (0) (Tr.node (976562500000000000000000000) (Tr.node (-390625000000000000000000000)
    (Tr.node (246548323471400394477317554) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-372578241430700447093889716) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (616776315789473684210526316) .nil .nil) (Tr.node (0) (Tr.node (425170068027210884353741496)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4180 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-905797101449275362318840579) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (686813186813186813186813186) (Tr.node (221238938053097345132743362) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4181 : Tr ℤ :=
  (Tr.node (0) (Tr.node (736531986531986531986531987) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (314070351758793969849246231) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (548245614035087719298245614) (Tr.node (227686703096539162112932604) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-440917107583774250440917107) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1077586206896551724137931036`. -/
def branch4182 : Tr ℤ :=
  (Tr.node (-1077586206896551724137931036) (Tr.node (-872093023255813953488372093) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (545851528384279475982532751) (Tr.node (270562770562770562770562770) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4183 : Tr ℤ :=
  (Tr.node (0) (Tr.node (810185185185185185185185185) (Tr.node (555555555555555555555555555)
    (Tr.node (-267379679144385026737967914) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-453720508166969147005444646) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1068913480885311871227364187`. -/
def branch4184 : Tr ℤ :=
  (Tr.node (-1068913480885311871227364187) (Tr.node (-771604938271604938271604938) (Tr.node
    (514403292181069958847736625) (Tr.node (193798449612403100775193798) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-351617440225035161744022503) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-764525993883792048929663608) (Tr.node (-224014336917562724014336917) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4185 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2467590312808196226419203220) (Tr.node (2034320672713529856386999247)
    (Tr.node (-1369992441421012849584278157) branch4046 branch4178) (Tr.node (0) branch3900
    branch4179)) (Tr.node (0) (Tr.node (1752645502645502645502645504) branch4047 branch4048)
    (Tr.node (0) branch4180 branch4049))) (Tr.node (0) (Tr.node (2683652956796753789234992243)
    (Tr.node (1682486057486057486057486059) branch4050 branch4181) (Tr.node (0) branch4182
    branch3905)) (Tr.node (0) (Tr.node (1845134755291005291005291009) branch3637 branch4183)
    (Tr.node (0) branch4184 branch4053))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4186 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) (Tr.node
    (-183823529411764705882352941) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-270562770562770562770562770) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-595238095238095238095238095) (Tr.node (-302297460701330108827085852) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328083989501312335958005249) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4187 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-852826510721247563352826511) (Tr.node (438596491228070175438596491)
    (Tr.node (221631205673758865248226950) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-366032210834553440702781844) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-217013888888888888888888888) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1116071428571428571428571429`. -/
def branch4188 : Tr ℤ :=
  (Tr.node (1116071428571428571428571429) (Tr.node (-923645320197044334975369458) (Tr.node
    (452898550724637681159420289) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-296559905100830367734282325) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-425894378194207836456558773) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4189 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-959429824561403508771929825) (Tr.node (-632911392405063291139240506)
    .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (637755102040816326530612245) (Tr.node (-231481481481481481481481481) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4190 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-744047619047619047619047619) (Tr.node (548245614035087719298245614)
    (Tr.node (230627306273062730627306273) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (609756097560975609756097560) .nil .nil) (Tr.node (0) (Tr.node (-444049733570159857904085257)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4191 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-813802083333333333333333334) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-370370370370370370370370370) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-644329896907216494845360825) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1537698412698412698412698414`. -/
def branch4192 : Tr ℤ :=
  (Tr.node (1537698412698412698412698414) (Tr.node (694444444444444444444444445) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-580495356037151702786377709) .nil .nil) (Tr.node (0) (Tr.node (359195402298850574712643678)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4193 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2611768022359253758434823056) (Tr.node (-1910640799529688418577307469)
    (Tr.node (1632771164021164021164021166) branch4055 branch4186) (Tr.node (0) branch3911
    branch4056)) (Tr.node (0) (Tr.node (0) branch3912 branch4187) (Tr.node (0) branch4188
    branch4189))) (Tr.node (0) (Tr.node (0) (Tr.node (1519510582010582010582010584) branch4058
    branch4190) (Tr.node (0) branch4059 branch4060)) (Tr.node (0) (Tr.node
    (-1637613378684807256235827667) branch3916 branch4191) (Tr.node (0) branch4192 branch4061))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4194 : Tr ℤ :=
  (Tr.node (0) (Tr.node (822368421052631578947368421) (Tr.node (420875420875420875420875420)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-356633380884450784593437945) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (515109890109890109890109890) (Tr.node (165343915343915343915343915) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (416666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4195 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-842967244701348747591522159) (Tr.node (0) (Tr.node
    (257201646090534979423868312) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (621890547263681592039800995) (Tr.node (-307503075030750307503075030) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (420875420875420875420875420) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1217532467532467532467532469`. -/
def branch4196 : Tr ℤ :=
  (Tr.node (-1217532467532467532467532469) (Tr.node (0) (Tr.node (510204081632653061224489795)
    (Tr.node (192604006163328197226502311) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (336021505376344086021505376) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-263713080168776371308016877) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4197 : Tr ℤ :=
  (Tr.node (0) (Tr.node (860881542699724517906336088) (Tr.node (-572082379862700228832951945)
    (Tr.node (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (338753387533875338753387533) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-446428571428571428571428572) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1370614035087719298245614035`. -/
def branch4198 : Tr ℤ :=
  (Tr.node (1370614035087719298245614035) (Tr.node (822368421052631578947368421) .nil (Tr.node
    (0) (Tr.node (318877551020408163265306122) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node (-325520833333333333333333333)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4199 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-883838383838383838383838385) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-369276218611521418020679468) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-639931740614334470989761092) (Tr.node (-219298245614035087719298245) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4200 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-951776649746192893401015228) (Tr.node (-551876379690949227373068432)
    (Tr.node (243664717348927875243664717) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (576036866359447004608294930) (Tr.node (-298685782556750298685782556) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (408496732026143790849673202) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3615352261200623290456221915`. -/
def branch4201 : Tr ℤ :=
  (Tr.node (-3615352261200623290456221915) (Tr.node (3567222099388963021795894624) (Tr.node
    (2445712081128747795414462082) (Tr.node (0) branch4063 branch4194) (Tr.node (0) branch3922
    branch3923)) (Tr.node (0) (Tr.node (-1505180776014109347442680780) branch4064 branch4195)
    (Tr.node (0) branch4196 branch4065))) (Tr.node (0) (Tr.node (-1801830514236529274123259088)
    (Tr.node (-1366427073974243785564540285) branch4066 branch4197) (Tr.node (0) branch4198
    branch4068)) (Tr.node (0) (Tr.node (0) branch3654 branch4199) (Tr.node (0) branch4200
    branch4070))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4202 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-788288288288288288288288289) (Tr.node (541125541125541125541125541)
    (Tr.node (253036437246963562753036437) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-303030303030303030303030303) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4203 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-588235294117647058823529411) (Tr.node
    (200000000000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (320512820512820512820512820) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-631313131313131313131313131) (Tr.node (257201646090534979423868312) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1412172011661807580174927115`. -/
def branch4204 : Tr ℤ :=
  (Tr.node (1412172011661807580174927115) (Tr.node (844594594594594594594594595) .nil (Tr.node
    (0) (Tr.node (-350631136044880785413744740) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (631313131313131313131313131) (Tr.node (-208333333333333333333333333) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-427350427350427350427350427) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4205 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-836374695863746958637469586) (Tr.node (-636132315521628498727735368)
    (Tr.node (-217013888888888888888888888) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-239463601532567049808429118) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (706214689265536723163841807) (Tr.node (297619047619047619047619047) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-479846449136276391554702495) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4206 : Tr ℤ :=
  (Tr.node (0) (Tr.node (714869281045751633986928105) (Tr.node (432525951557093425605536332)
    (Tr.node (-264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-277777777777777777777777777) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703704) .nil .nil) (Tr.node (0) (Tr.node (-445632798573975044563279857)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4207 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-905797101449275362318840580) (Tr.node (-599520383693045563549160671)
    (Tr.node (224014336917562724014336917) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (434027777777777777777777777) (Tr.node (-312109862671660424469413233) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-458715596330275229357798165) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1546835839598997493734335839`. -/
def branch4208 : Tr ℤ :=
  (Tr.node (1546835839598997493734335839) (Tr.node (807493540051679586563307494) (Tr.node
    (462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (-354609929078014184397163120)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-584112149532710280373831776) (Tr.node
    (-300120048019207683073229291) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (324675324675324675324675324) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4209 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4396989612608582501293405695) (Tr.node (0) (Tr.node
    (-1270537454747981063770537455) branch3657 branch4202) (Tr.node (0) branch3928 branch4073))
    (Tr.node (0) (Tr.node (-1397962640340689121176926057) branch3930 branch4203) (Tr.node (0)
    branch4204 branch4205))) (Tr.node (0) (Tr.node (-2239407192967564484592348373) (Tr.node
    (-2041997354497354497354497356) branch4076 branch4206) (Tr.node (0) branch4078 branch4079))
    (Tr.node (0) (Tr.node (-1484337421837421837421837426) branch3933 branch4207) (Tr.node (0)
    branch4208 branch4080))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4210 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-558659217877094972067039106) (Tr.node
    (195312500000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (340136054421768707482993197) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-586854460093896713615023474) .nil .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4211 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (548245614035087719298245614) (Tr.node
    (-269541778975741239892183288) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (651041666666666666666666666) (Tr.node (297619047619047619047619047) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (440917107583774250440917107) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4212 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-794732061762034514078110808) (Tr.node (496031746031746031746031746)
    (Tr.node (218722659667541557305336832) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (292397660818713450292397660) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-440528634361233480176211453) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1071428571428571428571428572`. -/
def branch4213 : Tr ℤ :=
  (Tr.node (-1071428571428571428571428572) (Tr.node (-744047619047619047619047619) (Tr.node
    (-396825396825396825396825396) .nil .nil) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-727802037845705967976710334) (Tr.node (267094017094017094017094017) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4214 : Tr ℤ :=
  (Tr.node (0) (Tr.node (930059523809523809523809524) (Tr.node (-590318772136953955135773317)
    (Tr.node (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-634517766497461928934010152) (Tr.node (-309597523219814241486068111) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1500496031746031746031746033`. -/
def branch4215 : Tr ℤ :=
  (Tr.node (-1500496031746031746031746033) (Tr.node (-939849624060150375939849624) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (292397660818713450292397660) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) .nil .nil) (Tr.node (0) (Tr.node
    (-428449014567266495287060839) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4216 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-845633456334563345633456335) (Tr.node (530785562632696390658174097)
    (Tr.node (-276701715550636413945766463) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (281531531531531531531531531) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (459558823529411764705882352) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3442496116982082845508011844`. -/
def branch4217 : Tr ℤ :=
  (Tr.node (-3442496116982082845508011844) (Tr.node (-2187306813792382552993758428) (Tr.node (0)
    (Tr.node (1488095238095238095238095239) branch4082 branch4210) (Tr.node (0) branch3936
    branch4211)) (Tr.node (0) (Tr.node (0) branch4083 branch4084) (Tr.node (0) branch3937
    branch3801))) (Tr.node (0) (Tr.node (2685342914578111946532999168) (Tr.node
    (1653439153439153439153439154) branch3668 branch4212) (Tr.node (0) branch4213 branch4086))
    (Tr.node (0) (Tr.node (-1451049829214386176411492870) branch3940 branch4214) (Tr.node (0)
    branch4215 branch4216))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4218 : Tr ℤ :=
  (Tr.node (0) (Tr.node (675154320987654320987654322) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-357398141529664045746962115) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (546647230320699708454810496) (Tr.node (226449275362318840579710144) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (363901018922852983988355167) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1420454545454545454545454546`. -/
def branch4219 : Tr ℤ :=
  (Tr.node (1420454545454545454545454546) (Tr.node (919117647058823529411764705) (Tr.node
    (496031746031746031746031746) (Tr.node (137061403508771929824561403) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-296384113811499703615886188) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4220 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-821385902031063321385902032) (Tr.node (-434027777777777777777777777)
    (Tr.node (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-700934579439252336448598131) (Tr.node (240384615384615384615384615) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1124338624338624338624338627`. -/
def branch4221 : Tr ℤ :=
  (Tr.node (-1124338624338624338624338627) (Tr.node (868055555555555555555555556) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703703) (Tr.node (276854928017718715393133997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (376506024096385542168674698) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4222 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1875901875901875901875901877) (Tr.node
    (1729910714285714285714285716) branch4090 branch4218) (Tr.node (0) branch3945 branch4091))
    (Tr.node (0) (Tr.node (-1557083561393906221492428391) branch3673 branch3809) (Tr.node (0)
    branch4219 branch4220))) (Tr.node (0) (Tr.node (2770178088845852003746740591) (Tr.node
    (1447152935248173343411438652) branch4093 branch4094) (Tr.node (0) branch3948 branch4095))
    (Tr.node (0) (Tr.node (2116402116402116402116402121) branch3949 branch3950) (Tr.node (0)
    branch4221 branch4096))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4223 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-769569041336851363236587512) (Tr.node (517598343685300207039337474)
    (Tr.node (228102189781021897810218978) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (192901234567901234567901234) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (289351851851851851851851851) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-435919790758500435919790758) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4224 : Tr ℤ :=
  (Tr.node (0) (Tr.node (852826510721247563352826511) (Tr.node (-416666666666666666666666666)
    (Tr.node (-270124257158292814694759589) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-373412994772218073188946975) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (571646341463414634146341464) (Tr.node (234962406015037593984962406) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (384024577572964669738863287) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4225 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (544662309368191721132897603) (Tr.node
    (-165343915343915343915343915) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-364697301239970824215900802) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (516528925619834710743801653) (Tr.node (-307314074984634296250768285) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1502403846153846153846153847`. -/
def branch4226 : Tr ℤ :=
  (Tr.node (1502403846153846153846153847) (Tr.node (-912408759124087591240875912) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (328947368421052631578947368) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (710227272727272727272727272) .nil .nil) (Tr.node (0) (Tr.node (-424088210347752332485156912)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4227 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-263296471827277514481305950) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-605815831987075928917609047) .nil .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4228 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-881168177240684793554884190) (Tr.node (493096646942800788954635108)
    (Tr.node (-267809319764327798607391537) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) (Tr.node (-310366232153941651148355058) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4229 : Tr ℤ :=
  (Tr.node (0) (Tr.node (779478458049886621315192745) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (370370370370370370370370370) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (242248062015503875968992248) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-483091787439613526570048309) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5644677067070484067005356629`. -/
def branch4230 : Tr ℤ :=
  (Tr.node (5644677067070484067005356629) (Tr.node (-2189178750586420615382964334) (Tr.node (0)
    (Tr.node (0) branch4098 branch4223) (Tr.node (0) branch3954 branch4224)) (Tr.node (0)
    (Tr.node (-1488640327926042211756497473) branch3682 branch4225) (Tr.node (0) branch4226
    branch4100))) (Tr.node (0) (Tr.node (2880333198315654456005333202) (Tr.node
    (1729221781305114638447971784) branch4101 branch4227) (Tr.node (0) branch3957 branch4102))
    (Tr.node (0) (Tr.node (-1528439153439153439153439155) branch3959 branch4228) (Tr.node (0)
    branch4103 branch4229))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4231 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-744047619047619047619047619) (Tr.node (470809792843691148775894538)
    (Tr.node (-186011904761904761904761904) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-358422939068100358422939068) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-302846759539672925499697153) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4232 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-860373647984267453294001967) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (595238095238095238095238095) (Tr.node (-212585034013605442176870748) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-451671183378500451671183378) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1032555879494655004859086493`. -/
def branch4233 : Tr ℤ :=
  (Tr.node (-1032555879494655004859086493) (Tr.node (-651041666666666666666666667) (Tr.node
    (520833333333333333333333333) (Tr.node (-257864878803506962351727694) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (568181818181818181818181818) (Tr.node (247279920870425321463897131)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-426985482493595217762596071) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4234 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-821596244131455399061032865) (Tr.node (-576701268742791234140715109)
    (Tr.node (250000000000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (271739130434782608695652173) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-548245614035087719298245614) (Tr.node (267094017094017094017094017) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4235 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-753660637381567614125753661) (Tr.node (416666666666666666666666666)
    (Tr.node (216450216450216450216450216) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-279017857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (484496124031007751937984496) (Tr.node (-204248366013071895424836601) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-432900432900432900432900432) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4236 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2861815614266446042280314874) (Tr.node (-1765033498779628810588562913)
    (Tr.node (-1259489302967563837129054523) branch4106 branch4231) (Tr.node (0) branch3691
    branch4107)) (Tr.node (0) (Tr.node (-2278990299823633156966490302) branch3965 branch4232)
    (Tr.node (0) branch4233 branch4109))) (Tr.node (0) (Tr.node (3186982542108638599866670044)
    (Tr.node (-1210517877184543851210517881) branch3827 branch4234) (Tr.node (0) branch3968
    branch4111)) (Tr.node (0) (Tr.node (2123015873015873015873015875) branch3969 branch3970)
    (Tr.node (0) branch4235 branch4112))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4237 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-765529308836395450568678916) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (551470588235294117647058823) .nil .nil) (Tr.node (0) (Tr.node (-435161009573542210617928633)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4238 : Tr ℤ :=
  (Tr.node (0) (Tr.node (982704402515723270440251572) (Tr.node (-603136308805790108564535585)
    (Tr.node (148809523809523809523809523) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (325520833333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (543478260869565217391304348) (Tr.node (300480769230769230769230769) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4239 : Tr ℤ :=
  (Tr.node (0) (Tr.node (771604938271604938271604939) (Tr.node (-580720092915214866434378629)
    (Tr.node (-265251989389920424403183023) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-558035714285714285714285714) (Tr.node (-306936771025168815224063842) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4240 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-570125427594070695553021664) (Tr.node
    (-171703296703296703296703296) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-359971202303815694744420446) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (563063063063063063063063063) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1374421296296296296296296298`. -/
def branch4241 : Tr ℤ :=
  (Tr.node (-1374421296296296296296296298) (Tr.node (-874125874125874125874125874) .nil (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0)
    (Tr.node (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-417710944026733500417710944) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4242 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (443262411347517730496453900)
    (Tr.node (257997936016511867905056759) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-368459837877671333824613117) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703704) .nil .nil) (Tr.node (0) (Tr.node (434027777777777777777777777)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1076494427558257345491388047`. -/
def branch4243 : Tr ℤ :=
  (Tr.node (-1076494427558257345491388047) (Tr.node (864055299539170506912442396) (Tr.node
    (520833333333333333333333333) (Tr.node (215331610680447889750215331) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (402576489533011272141706924) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4244 : Tr ℤ :=
  (Tr.node (0) (Tr.node (983796296296296296296296296) (Tr.node (558035714285714285714285714) .nil
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-714285714285714285714285714) (Tr.node (304878048780487804878048780) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (361271676300578034682080924) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4245 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3483585475035652305201890746) (Tr.node (0) (Tr.node
    (1647534013605442176870748300) branch4114 branch4237) (Tr.node (0) branch3973 branch4238))
    (Tr.node (0) (Tr.node (1736546226677805625174046227) branch4115 branch4239) (Tr.node (0)
    branch3976 branch4116))) (Tr.node (0) (Tr.node (-1681708479954093989181708486) (Tr.node
    (1619853670634920634920634922) branch4117 branch4240) (Tr.node (0) branch4241 branch4118))
    (Tr.node (0) (Tr.node (0) branch3705 branch4242) (Tr.node (0) branch4243 branch4244))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4246 : Tr ℤ :=
  (Tr.node (0) (Tr.node (833333333333333333333333334) (Tr.node (537634408602150537634408602)
    (Tr.node (239463601532567049808429118) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (595238095238095238095238095) (Tr.node (251762336354481369587109768) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-438212094653812445223488168) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4247 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-925925925925925925925925926) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-349895031490552834149755073) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-756429652042360060514372163) (Tr.node (222419928825622775800711743) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4248 : Tr ℤ :=
  (Tr.node (0) (Tr.node (759548611111111111111111112) (Tr.node (0) (Tr.node
    (219876868953386103781882145) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (410509031198686371100164203) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1451352145796590241034685481`. -/
def branch4249 : Tr ℤ :=
  (Tr.node (1451352145796590241034685481) (Tr.node (-685307017543859649122807018) (Tr.node
    (-554938956714761376248612652) (Tr.node (194704049844236760124610591) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-581395348837209302325581395) (Tr.node (289351851851851851851851851)
    .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4250 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3358915448284833560166104052) (Tr.node (-3162066407337788916736285162)
    (Tr.node (-1475376475376475376475376476) branch4122 branch4246) (Tr.node (0) branch3983
    branch4123)) (Tr.node (0) (Tr.node (0) branch3985 branch4124) (Tr.node (0) branch4247
    branch3840))) (Tr.node (0) (Tr.node (-1701227030174398595451227033) (Tr.node
    (1647117180205415499533146595) branch4125 branch4248) (Tr.node (0) branch4127 branch4128))
    (Tr.node (0) (Tr.node (-1661346905912123303427651256) branch3714 branch3844) (Tr.node (0)
    branch4249 branch4129))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4251 : Tr ℤ :=
  (Tr.node (0) (Tr.node (826719576719576719576719577) (Tr.node (-562429696287964004499437570)
    .nil .nil) (Tr.node (0) (Tr.node (-356887937187723054960742326) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-434027777777777777777777778) (Tr.node (-301750150875075437537718768) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-284090909090909090909090909) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4252 : Tr ℤ :=
  (Tr.node (0) (Tr.node (771604938271604938271604939) (Tr.node (437062937062937062937062937)
    (Tr.node (-265816055289739500265816055) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-623960066555740432612312812) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1456093189964157706093189965`. -/
def branch4253 : Tr ℤ :=
  (Tr.node (1456093189964157706093189965) (Tr.node (852272727272727272727272727) (Tr.node
    (473484848484848484848484848) (Tr.node (-257069408740359897172236503) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-217013888888888888888888888) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (563063063063063063063063063) (Tr.node (270562770562770562770562770) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (392464678178963893249607535) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4254 : Tr ℤ :=
  (Tr.node (0) (Tr.node (701121794871794871794871795) (Tr.node (476190476190476190476190476)
    (Tr.node (-263574064312071692145492883) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (286368843069873997709049255) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (424448217317487266553480475) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1109467455621301775147928995`. -/
def branch4255 : Tr ℤ :=
  (Tr.node (-1109467455621301775147928995) (Tr.node (880281690140845070422535211) (Tr.node
    (-533617929562433297758804695) .nil .nil) (Tr.node (0) (Tr.node
    (-345065562456866804692891649) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-734214390602055800293685756) (Tr.node (256147540983606557377049180) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4256 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (307503075030750307503075030) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (558035714285714285714285715) (Tr.node (-310752019888129272840273461) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-315656565656565656565656565) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1674107142857142857142857144`. -/
def branch4257 : Tr ℤ :=
  (Tr.node (-1674107142857142857142857144) (Tr.node (791139240506329113924050633) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-352858151023288637967537050) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-577812018489984591679506933) (Tr.node (-186011904761904761904761904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3945558338901487674694575446`. -/
def branch4258 : Tr ℤ :=
  (Tr.node (-3945558338901487674694575446) (Tr.node (0) (Tr.node (-1627332219437482595377332221)
    (Tr.node (-1426603699330972058244785520) branch4131 branch4251) (Tr.node (0) branch3992
    branch4132)) (Tr.node (0) (Tr.node (1866732804232804232804232806) branch4133 branch4252)
    (Tr.node (0) branch4253 branch4135))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1554232804232804232804232806) branch3847 branch4254) (Tr.node (0) branch4255 branch4137))
    (Tr.node (0) (Tr.node (1968143738977072310405643743) branch3997 branch4256) (Tr.node (0)
    branch4257 branch4139))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4259 : Tr ℤ :=
  (Tr.node (0) (Tr.node (714869281045751633986928105) (Tr.node (425170068027210884353741496)
    (Tr.node (242954324586977648202137998) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (298685782556750298685782556) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-600000000000000000000000000) (Tr.node (-197784810126582278481012658) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-439753737906772207563764291) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1059322033898305084745762714`. -/
def branch4260 : Tr ℤ :=
  (Tr.node (-1059322033898305084745762714) (Tr.node (718390804597701149425287357) (Tr.node
    (-529100529100529100529100529) .nil .nil) (Tr.node (0) (Tr.node (257201646090534979423868312)
    .nil .nil) .nil)) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4261 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-865479723046488625123639961) (Tr.node (-588928150765606595995288574)
    (Tr.node (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (275330396475770925110132158) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (298685782556750298685782556) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4262 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (700280112044817927170868347) (Tr.node (-297441998810232004759071980) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4263 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969698) (Tr.node (477099236641221374045801526)
    (Tr.node (-276395798783858485351022664) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-385505011565150346954510408) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (616776315789473684210526316) .nil .nil) (Tr.node (0) (Tr.node (-480307396733909702209414024)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4264 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (-446428571428571428571428571)
    (Tr.node (198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-363108206245461147421931735) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-615763546798029556650246306) (Tr.node (254841997961264016309887869) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4265 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-908618899273104880581516097) (Tr.node (0) (Tr.node
    (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-371747211895910780669144981) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-649913344887348353552859618) (Tr.node (-212585034013605442176870748) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (400641025641025641025641025) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1338132152085640457733480990`. -/
def branch4266 : Tr ℤ :=
  (Tr.node (-1338132152085640457733480990) (Tr.node (-757575757575757575757575758) (Tr.node
    (508130081300813008130081300) (Tr.node (248015873015873015873015873) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-504032258064516129032258064) (Tr.node (-300300300300300300300300300)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (360750360750360750360750360) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4267 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4415273531317391560979658366) (Tr.node (-2019291425843520365539699592)
    (Tr.node (0) branch4141 branch4259) (Tr.node (0) branch4260 branch4001)) (Tr.node (0)
    (Tr.node (1899388227513227513227513230) branch4002 branch4261) (Tr.node (0) branch4262
    branch4263))) (Tr.node (0) (Tr.node (3326931295289691279666217012) (Tr.node
    (-1235477008672884961544755361) branch4144 branch4264) (Tr.node (0) branch4146 branch4147))
    (Tr.node (0) (Tr.node (2119408369408369408369408373) branch4005 branch4265) (Tr.node (0)
    branch4266 branch4148))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5700459664132948997298270270`. -/
def branch4268 : Tr ℤ :=
  (Tr.node (5700459664132948997298270270) (Tr.node (-7435513354991154554889806055) (Tr.node
    (-6492063197122401718244380213) (Tr.node (6957884906368028594927773436) branch4157
    branch4163) (Tr.node (0) branch4170 branch4177)) (Tr.node (0) (Tr.node
    (-4860481467854895899930350797) branch4185 branch4193) (Tr.node (0) branch4201 branch4209)))
    (Tr.node (0) (Tr.node (-6552375650637829736239613737) (Tr.node
    (-4128586730618259946341343898) branch4217 branch4222) (Tr.node (0) branch4230 branch4236))
    (Tr.node (0) (Tr.node (0) branch4245 branch4250) (Tr.node (0) branch4258 branch4267))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1193576388888888888888888890`. -/
def branch4269 : Tr ℤ :=
  (Tr.node (-1193576388888888888888888890) (Tr.node (694444444444444444444444444) (Tr.node
    (490196078431372549019607843) (Tr.node (-252016129032258064516129032) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-459558823529411764705882352) (Tr.node (240847784200385356454720616)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1180555555555555555555555556`. -/
def branch4270 : Tr ℤ :=
  (Tr.node (1180555555555555555555555556) (Tr.node (679347826086956521739130435) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-679347826086956521739130434) .nil .nil) (Tr.node (0) (Tr.node (333333333333333333333333333)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1273148148148148148148148149`. -/
def branch4271 : Tr ℤ :=
  (Tr.node (1273148148148148148148148149) (Tr.node (899280575539568345323741007) (Tr.node
    (-385802469135802469135802469) (Tr.node (192012288786482334869431643) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-294811320754716981132075471) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-954861111111111111111111112`. -/
def branch4272 : Tr ℤ :=
  (Tr.node (-954861111111111111111111112) (Tr.node (-756048387096774193548387097) (Tr.node
    (-372023809523809523809523809) (Tr.node (231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (272331154684095860566448801) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4273 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-365497076023391812865497076)
    (Tr.node (211505922165820642978003384) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-190548780487804878048780487) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-416666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1240079365079365079365079365`. -/
def branch4274 : Tr ℤ :=
  (Tr.node (1240079365079365079365079365) (Tr.node (0) (Tr.node (-512295081967213114754098360)
    (Tr.node (-177556818181818181818181818) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-694444444444444444444444444) (Tr.node (262054507337526205450733752) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (304136253041362530413625304) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1275510204081632653061224490`. -/
def branch4275 : Tr ℤ :=
  (Tr.node (1275510204081632653061224490) (Tr.node (675154320987654320987654322) (Tr.node
    (-548245614035087719298245614) .nil .nil) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2983199484670702667663761101`. -/
def branch4276 : Tr ℤ :=
  (Tr.node (-2983199484670702667663761101) (Tr.node (0) (Tr.node (-1286582341269841269841269844)
    (Tr.node (-1667217813051146384479717814) branch4010 branch4151) (Tr.node (0) branch4269
    branch4152)) (Tr.node (0) (Tr.node (-1411106977513227513227513230) branch4270 branch4011)
    (Tr.node (0) branch4271 branch4012))) (Tr.node (0) (Tr.node (2546003582187792714108503586)
    (Tr.node (-1293225623582766439909297053) branch4272 branch4153) (Tr.node (0) branch4273
    branch4014)) (Tr.node (0) (Tr.node (1881246325690770135214579662) branch4274 branch4154)
    (Tr.node (0) branch4275 branch4156))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4277 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444444) (Tr.node (368731563421828908554572271)
    (Tr.node (-245098039215686274509803921) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-393081761006289308176100628) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1019021739130434782608695655`. -/
def branch4278 : Tr ℤ :=
  (Tr.node (-1019021739130434782608695655) (Tr.node (850340136054421768707482993) (Tr.node
    (478927203065134099616858237) .nil .nil) (Tr.node (0) (Tr.node (-341530054644808743169398907)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (661375661375661375661375661) (Tr.node
    (274725274725274725274725274) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (217013888888888888888888888) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1060956790123456790123456791`. -/
def branch4279 : Tr ℤ :=
  (Tr.node (-1060956790123456790123456791) (Tr.node (744047619047619047619047619) (Tr.node
    (443262411347517730496453900) (Tr.node (-187687687687687687687687687) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (250501002004008016032064128) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-425170068027210884353741496) (Tr.node (274122807017543859649122807) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (386996904024767801857585139) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1356792717086834733893557425`. -/
def branch4280 : Tr ℤ :=
  (Tr.node (1356792717086834733893557425) (Tr.node (762195121951219512195121951) (Tr.node
    (407166123778501628664495114) .nil .nil) (Tr.node (0) (Tr.node (304878048780487804878048780)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-564759036144578313253012048) .nil .nil) (Tr.node
    (0) (Tr.node (-425170068027210884353741496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4281 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047621) (Tr.node (-631313131313131313131313131)
    (Tr.node (-275330396475770925110132158) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-320512820512820512820512820) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-987787356321839080459770115`. -/
def branch4282 : Tr ℤ :=
  (Tr.node (-987787356321839080459770115) (Tr.node (0) (Tr.node (-500000000000000000000000000)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-672043010752688172043010752) (Tr.node (-204248366013071895424836601) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1327614379084967320261437910`. -/
def branch4283 : Tr ℤ :=
  (Tr.node (1327614379084967320261437910) (Tr.node (0) (Tr.node (-534188034188034188034188034)
    (Tr.node (-255102040816326530612244897) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-293427230046948356807511737) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-419463087248322147651006711) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch4284 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-822368421052631578947368421) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (308641975308641975308641975) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-702247191011235955056179775) (Tr.node (-198412698412698412698412698) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-408496732026143790849673202) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1269257703081232492997198882`. -/
def branch4285 : Tr ℤ :=
  (Tr.node (-1269257703081232492997198882) (Tr.node (0) (Tr.node (510204081632653061224489795)
    (Tr.node (-161498708010335917312661498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-411184210526315789473684211) (Tr.node (-299043062200956937799043062) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4286 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2586145097937060052976028874) (Tr.node (2385521094402673350041771095)
    (Tr.node (-1207010582010582010582010584) branch4277 branch4158) (Tr.node (0) branch4278
    branch4018)) (Tr.node (0) (Tr.node (0) branch4279 branch4159) (Tr.node (0) branch4280
    branch4281))) (Tr.node (0) (Tr.node (-1805116484392800182273866487) (Tr.node (0) branch4282
    branch4160) (Tr.node (0) branch4283 branch3878)) (Tr.node (0) (Tr.node
    (2285879629629629629629629630) branch4284 branch4161) (Tr.node (0) branch4285 branch4026))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-909391534391534391534391535`. -/
def branch4287 : Tr ℤ :=
  (Tr.node (-909391534391534391534391535) (Tr.node (-520833333333333333333333333) (Tr.node
    (-490196078431372549019607843) (Tr.node (237191650853889943074003795) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (244618395303326810176125244) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (490196078431372549019607843) .nil .nil) (Tr.node (0) (Tr.node (-391849529780564263322884012)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4288 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-844594594594594594594594595) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-714285714285714285714285714) .nil .nil) (Tr.node (0) (Tr.node
    (-412541254125412541254125412) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-972985347985347985347985350`. -/
def branch4289 : Tr ℤ :=
  (Tr.node (-972985347985347985347985350) (Tr.node (-910194174757281553398058252) (Tr.node
    (-541125541125541125541125541) (Tr.node (-198412698412698412698412698) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node (277777777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (369822485207100591715976331) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1120780590717299578059071730`. -/
def branch4290 : Tr ℤ :=
  (Tr.node (1120780590717299578059071730) (Tr.node (-762195121951219512195121951) (Tr.node (0)
    (Tr.node (205254515599343185550082101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (288018433179723502304147465) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (211505922165820642978003384) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4291 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-531914893617021276595744680) (Tr.node
    (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-344352617079889807162534435) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-730994152046783625730994152) (Tr.node (243664717348927875243664717) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (313283208020050125313283208) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1005116959064327485380116959`. -/
def branch4292 : Tr ℤ :=
  (Tr.node (1005116959064327485380116959) (Tr.node (-815217391304347826086956522) (Tr.node
    (490196078431372549019607843) (Tr.node (231910946196660482374768089) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) .nil)) (Tr.node (0) .nil
    (Tr.node (0) (Tr.node (338753387533875338753387533) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4293 : Tr ℤ :=
  (Tr.node (0) (Tr.node (639619883040935672514619883) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-575153374233128834355828221) (Tr.node (223613595706618962432915921) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3252836918138886414949888829`. -/
def branch4294 : Tr ℤ :=
  (Tr.node (-3252836918138886414949888829) (Tr.node (3341252081752278718444924605) (Tr.node
    (2325148809523809523809523811) (Tr.node (1488095238095238095238095239) branch4287 branch4164)
    (Tr.node (0) branch4288 branch3753)) (Tr.node (0) (Tr.node (1806515616999487967229902717)
    branch4029 branch4165) (Tr.node (0) branch4289 branch4031))) (Tr.node (0) (Tr.node
    (2518721836156046682362471842) (Tr.node (1381373256373256373256373259) branch4290 branch4167)
    (Tr.node (0) branch4291 branch4034)) (Tr.node (0) (Tr.node (-1508328111946532999164578112)
    branch4292 branch3886) (Tr.node (0) branch4293 branch4169))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-939207650273224043715846995`. -/
def branch4295 : Tr ℤ :=
  (Tr.node (-939207650273224043715846995) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (299760191846522781774580335) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-661375661375661375661375661) (Tr.node (-280898876404494382022471910) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1041666666666666666666666668`. -/
def branch4296 : Tr ℤ :=
  (Tr.node (-1041666666666666666666666668) (Tr.node (787815126050420168067226891) (Tr.node
    (438596491228070175438596491) (Tr.node (-253549695740365111561866125) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-223214285714285714285714285) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (541125541125541125541125541) (Tr.node (281531531531531531531531531) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4297 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-578703703703703703703703704) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (316455696202531645569620253) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-690607734806629834254143646) (Tr.node (-178062678062678062678062678) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (353107344632768361581920903) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1306216931216931216931216932`. -/
def branch4298 : Tr ℤ :=
  (Tr.node (1306216931216931216931216932) (Tr.node (771604938271604938271604938) (Tr.node
    (-545851528384279475982532751) .nil .nil) (Tr.node (0) (Tr.node (291375291375291375291375291)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-568181818181818181818181818) (Tr.node
    (-234962406015037593984962406) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1116071428571428571428571429`. -/
def branch4299 : Tr ℤ :=
  (Tr.node (-1116071428571428571428571429) (Tr.node (-774793388429752066115702479) (Tr.node
    (457875457875457875457875457) (Tr.node (216262975778546712802768166) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node (-283446712018140589569160997)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-399361022364217252396166134) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1420454545454545454545454546`. -/
def branch4300 : Tr ℤ :=
  (Tr.node (1420454545454545454545454546) (Tr.node (-892857142857142857142857143) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-346260387811634349030470914) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (483247422680412371134020618) (Tr.node (-200320512820512820512820512) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4301 : Tr ℤ :=
  (Tr.node (0) (Tr.node (707304526748971193415637861) (Tr.node (-621890547263681592039800995)
    (Tr.node (-210437710437710437710437710) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (284738041002277904328018223) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-563063063063063063063063063) (Tr.node (277777777777777777777777777) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (435540069686411149825783972) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1307720057720057720057720059`. -/
def branch4302 : Tr ℤ :=
  (Tr.node (-1307720057720057720057720059) (Tr.node (0) (Tr.node (484496124031007751937984496)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-432525951557093425605536332) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4303 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3994254349124650386071762779) (Tr.node (-1902793843583317267527793846)
    (Tr.node (-1839451058201058201058201060) branch4295 branch4171) (Tr.node (0) branch4296
    branch4038)) (Tr.node (0) (Tr.node (-1364677815570672713529856388) branch4297 branch3892)
    (Tr.node (0) branch4298 branch4173))) (Tr.node (0) (Tr.node (-2114995682247144235448329018)
    (Tr.node (-1198412698412698412698412700) branch4299 branch4174) (Tr.node (0) branch4300
    branch4301)) (Tr.node (0) (Tr.node (0) branch3895 branch4175) (Tr.node (0) branch4302
    branch4044))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4304 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-735294117647058823529411765) (Tr.node (0) (Tr.node
    (-244379276637341153470185728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-325945241199478487614080834) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-652741514360313315926892950) (Tr.node (209380234505862646566164154) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1206140350877192982456140352`. -/
def branch4305 : Tr ℤ :=
  (Tr.node (-1206140350877192982456140352) (Tr.node (0) (Tr.node (434027777777777777777777777)
    (Tr.node (189107413010590015128593040) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-340136054421768707482993197) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (672043010752688172043010752) (Tr.node (-231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1032282282282282282282282283`. -/
def branch4306 : Tr ℤ :=
  (Tr.node (-1032282282282282282282282283) (Tr.node (651041666666666666666666667) (Tr.node
    (-505050505050505050505050505) (Tr.node (-248262164846077457795431976) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-219298245614035087719298245) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4307 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-905797101449275362318840579) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (515109890109890109890109890) (Tr.node (221238938053097345132743362) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4308 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-801282051282051282051282052) (Tr.node (-462962962962962962962962962)
    (Tr.node (-274423710208562019758507135) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node (0)
    (Tr.node (306372549019607843137254901) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1077586206896551724137931036`. -/
def branch4309 : Tr ℤ :=
  (Tr.node (-1077586206896551724137931036) (Tr.node (-872093023255813953488372093) (Tr.node
    (462962962962962962962962962) (Tr.node (-254323499491353001017293997) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (545851528384279475982532751) (Tr.node (270562770562770562770562770)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1283212560386473429951690822`. -/
def branch4310 : Tr ℤ :=
  (Tr.node (1283212560386473429951690822) (Tr.node (744047619047619047619047619) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-336473755047106325706594885) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node
    (-406504065040650406504065040) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1068913480885311871227364187`. -/
def branch4311 : Tr ℤ :=
  (Tr.node (-1068913480885311871227364187) (Tr.node (-771604938271604938271604938) (Tr.node
    (514403292181069958847736625) (Tr.node (193798449612403100775193798) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-351617440225035161744022503) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-573394495412844036697247706) (Tr.node (-224014336917562724014336917) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4312 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2396103384703621063020510410) (Tr.node (2034320672713529856386999247)
    (Tr.node (-1369992441421012849584278157) branch4304 branch4178) (Tr.node (0) branch4305
    branch4179)) (Tr.node (0) (Tr.node (1897321428571428571428571429) branch4306 branch4048)
    (Tr.node (0) branch4307 branch4308))) (Tr.node (0) (Tr.node (2480730878874675867157070166)
    (Tr.node (1682486057486057486057486059) branch4050 branch4181) (Tr.node (0) branch4309
    branch3905)) (Tr.node (0) (Tr.node (1845134755291005291005291009) branch4310 branch4183)
    (Tr.node (0) branch4311 branch4053))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4313 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (675675675675675675675675675) (Tr.node (-181159420289855072463768115) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-414593698175787728026533996) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1176075268817204301075268818`. -/
def branch4314 : Tr ℤ :=
  (Tr.node (1176075268817204301075268818) (Tr.node (796178343949044585987261146) (Tr.node
    (469924812030075187969924812) (Tr.node (-162760416666666666666666666) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (320512820512820512820512820) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-688705234159779614325068870) (Tr.node (-285714285714285714285714285) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1116071428571428571428571429`. -/
def branch4315 : Tr ℤ :=
  (Tr.node (1116071428571428571428571429) (Tr.node (-718390804597701149425287357) (Tr.node
    (452898550724637681159420289) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-296559905100830367734282325) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-425894378194207836456558773) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4316 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604939) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-331125827814569536423841059) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-673854447439353099730458221) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1129518072289156626506024098`. -/
def branch4317 : Tr ℤ :=
  (Tr.node (-1129518072289156626506024098) (Tr.node (886524822695035460992907801) (Tr.node
    (-535331905781584582441113490) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (459558823529411764705882353) (Tr.node (283446712018140589569160997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-288018433179723502304147465) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1302083333333333333333333334`. -/
def branch4318 : Tr ℤ :=
  (Tr.node (1302083333333333333333333334) (Tr.node (-825991189427312775330396476) (Tr.node
    (-517598343685300207039337474) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) (Tr.node (-288350634371395617070357554) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (357142857142857142857142857) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4319 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3181640857857089256270320890) (Tr.node (-1666976082180760543333642752)
    (Tr.node (1439869929453262786596119932) branch4055 branch4186) (Tr.node (0) branch4313
    branch4056)) (Tr.node (0) (Tr.node (0) branch4314 branch4187) (Tr.node (0) branch4315
    branch4189))) (Tr.node (0) (Tr.node (0) (Tr.node (1519510582010582010582010584) branch4316
    branch4190) (Tr.node (0) branch4317 branch4060)) (Tr.node (0) (Tr.node
    (-1399518140589569160997732429) branch4318 branch4191) (Tr.node (0) branch4192 branch4061))))

end TernaryGoldbach.MinorArcs.SmallG2
