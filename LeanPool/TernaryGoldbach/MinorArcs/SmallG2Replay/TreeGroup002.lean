/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup000
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup001
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-11718750000000000000000000001`. -/
def branch1080 : Tr ℤ :=
  (Tr.node (-11718750000000000000000000001) (Tr.node (0) (Tr.node (-5859375000000000000000000000)
    (Tr.node (-2314814814814814814814814814) .nil .nil) (Tr.node (0) branch1079 .nil)) (Tr.node
    (0) (Tr.node (-5208333333333333333333333333) .nil .nil) (Tr.node (0) branch631 .nil)))
    (Tr.node (0) (Tr.node (6250000000000000000000000000) (Tr.node (-4464285714285714285714285714)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (4629629629629629629629629629) .nil .nil) (Tr.node (0)
    branch723 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1562500000000000000000000000`. -/
def branch1081 : Tr ℤ :=
  (Tr.node (-1562500000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1082 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-9548611111111111111111111112) (Tr.node (6578947368421052631578947368)
    (Tr.node (-4166666666666666666666666666) .nil .nil) (Tr.node (0) branch995 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch810 .nil))) (Tr.node (0) (Tr.node (-7291666666666666666666666667)
    .nil (Tr.node (0) branch810 .nil)) (Tr.node (0) (Tr.node (5952380952380952380952380952)
    branch1081 .nil) (Tr.node (0) branch625 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-12070105820105820105820105822`. -/
def branch1083 : Tr ℤ :=
  (Tr.node (-12070105820105820105820105822) (Tr.node (8680555555555555555555555555) (Tr.node
    (5208333333333333333333333333) (Tr.node (3571428571428571428571428571) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (4032258064516129032258064516) .nil .nil) (Tr.node (0) branch812
    .nil))) (Tr.node (0) (Tr.node (8333333333333333333333333333) (Tr.node
    (3787878787878787878787878787) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-6578947368421052631578947368) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1084 : Tr ℤ :=
  (Tr.node (0) (Tr.node (12648809523809523809523809524) (Tr.node (-7211538461538461538461538462)
    (Tr.node (-2604166666666666666666666666) .nil .nil) (Tr.node (0) branch998 .nil)) (Tr.node
    (0) (Tr.node (-5952380952380952380952380952) .nil .nil) (Tr.node (0) branch631 .nil)))
    (Tr.node (0) (Tr.node (-8101851851851851851851851852) (Tr.node
    (-5000000000000000000000000000) .nil .nil) (Tr.node (0) branch908 .nil)) (Tr.node (0)
    (Tr.node (0) branch830 .nil) (Tr.node (0) branch628 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2631578947368421052631578947`. -/
def branch1085 : Tr ℤ :=
  (Tr.node (-2631578947368421052631578947) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1086 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-9722222222222222222222222223) (Tr.node (5952380952380952380952380952)
    (Tr.node (-3968253968253968253968253968) .nil .nil) (Tr.node (0) branch1085 .nil)) (Tr.node
    (0) (Tr.node (4629629629629629629629629629) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (6696428571428571428571428571) (Tr.node (3378378378378378378378378378) .nil .nil) (Tr.node
    (0) branch910 .nil)) (Tr.node (0) (Tr.node (5208333333333333333333333333) .nil .nil) (Tr.node
    (0) branch727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2083333333333333333333333333`. -/
def branch1087 : Tr ℤ :=
  (Tr.node (2083333333333333333333333333) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1088 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-10416666666666666666666666669) (Tr.node (-6944444444444444444444444445)
    (Tr.node (3472222222222222222222222222) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch723 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (4166666666666666666666666666) .nil
    .nil) (Tr.node (0) branch912 .nil)) (Tr.node (0) (Tr.node (-7142857142857142857142857142)
    branch1087 .nil) (Tr.node (0) branch631 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-16046626984126984126984126986`. -/
def branch1089 : Tr ℤ :=
  (Tr.node (-16046626984126984126984126986) (Tr.node (9837962962962962962962962963) (Tr.node
    (5208333333333333333333333333) .nil (Tr.node (0) branch830 .nil)) (Tr.node (0) (Tr.node
    (-5555555555555555555555555555) .nil .nil) (Tr.node (0) branch816 .nil))) (Tr.node (0)
    (Tr.node (-8928571428571428571428571428) (Tr.node (-4716981132075471698113207547) .nil .nil)
    (Tr.node (0) branch914 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1090 : Tr ℤ :=
  (Tr.node (0) (Tr.node (13888888888888888888888888889) (Tr.node (0) (Tr.node
    (-4385964912280701754385964912) .nil .nil) (Tr.node (0) branch830 .nil)) (Tr.node (0)
    (Tr.node (-6097560975609756097560975609) .nil .nil) (Tr.node (0) branch731 .nil))) (Tr.node
    (0) (Tr.node (-8578431372549019607843137256) (Tr.node (-2976190476190476190476190476) .nil
    .nil) (Tr.node (0) branch631 .nil)) (Tr.node (0) (Tr.node (-5681818181818181818181818182)
    .nil .nil) (Tr.node (0) branch634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1953125000000000000000000000`. -/
def branch1091 : Tr ℤ :=
  (Tr.node (1953125000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-10119047619047619047619047622`. -/
def branch1092 : Tr ℤ :=
  (Tr.node (-10119047619047619047619047622) (Tr.node (-9408602150537634408602150538) (Tr.node (0)
    (Tr.node (3472222222222222222222222222) .nil .nil) (Tr.node (0) branch1091 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch819 .nil))) (Tr.node (0) (Tr.node (7812500000000000000000000000)
    (Tr.node (3968253968253968253968253968) .nil .nil) (Tr.node (0) branch917 .nil)) (Tr.node (0)
    (Tr.node (-6329113924050632911392405063) .nil .nil) (Tr.node (0) branch733 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2512562814070351758793969849`. -/
def branch1093 : Tr ℤ :=
  (Tr.node (-2512562814070351758793969849) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1094 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-6818181818181818181818181818) (Tr.node
    (3125000000000000000000000000) .nil .nil) (Tr.node (0) branch1002 .nil)) (Tr.node (0)
    (Tr.node (-5747126436781609195402298850) .nil .nil) (Tr.node (0) branch821 .nil))) (Tr.node
    (0) (Tr.node (6076388888888888888888888889) (Tr.node (3968253968253968253968253968) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (5208333333333333333333333333) branch1093 .nil) (Tr.node
    (0) branch637 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `17906746031746031746031746033`. -/
def branch1095 : Tr ℤ :=
  (Tr.node (17906746031746031746031746033) (Tr.node (-8487654320987654320987654322) (Tr.node (0)
    .nil (Tr.node (0) branch1004 .nil)) (Tr.node (0) (Tr.node (-5494505494505494505494505494)
    .nil .nil) (Tr.node (0) branch823 .nil))) (Tr.node (0) (Tr.node
    (6944444444444444444444444445) (Tr.node (3472222222222222222222222222) .nil .nil) (Tr.node
    (0) branch920 .nil)) (Tr.node (0) (Tr.node (-6666666666666666666666666666) .nil .nil)
    (Tr.node (0) branch735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2564102564102564102564102564`. -/
def branch1096 : Tr ℤ :=
  (Tr.node (-2564102564102564102564102564) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1097 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-12061403508771929824561403509) (Tr.node (-7352941176470588235294117647)
    (Tr.node (-4347826086956521739130434782) .nil .nil) (Tr.node (0) branch923 .nil)) (Tr.node
    (0) (Tr.node (-3472222222222222222222222222) .nil .nil) (Tr.node (0) branch737 .nil)))
    (Tr.node (0) (Tr.node (8680555555555555555555555555) (Tr.node (-5050505050505050505050505050)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (4687500000000000000000000000) branch1096 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2380952380952380952380952380`. -/
def branch1098 : Tr ℤ :=
  (Tr.node (2380952380952380952380952380) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1099 : Tr ℤ :=
  (Tr.node (0) (Tr.node (8854166666666666666666666667) (Tr.node (0) (Tr.node
    (2976190476190476190476190476) .nil .nil) (Tr.node (0) branch1098 .nil)) (Tr.node (0)
    (Tr.node (4385964912280701754385964912) .nil .nil) (Tr.node (0) branch826 .nil))) (Tr.node
    (0) (Tr.node (-8333333333333333333333333334) (Tr.node (3906250000000000000000000000) .nil
    .nil) (Tr.node (0) branch923 .nil)) (Tr.node (0) .nil (Tr.node (0) branch739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1893939393939393939393939393`. -/
def branch1100 : Tr ℤ :=
  (Tr.node (1893939393939393939393939393) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1101 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-10912698412698412698412698413) (Tr.node (-5208333333333333333333333333)
    (Tr.node (-4273504273504273504273504273) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-7882882882882882882882882883) (Tr.node (3676470588235294117647058823) .nil .nil) (Tr.node
    (0) branch920 .nil)) (Tr.node (0) (Tr.node (-7246376811594202898550724637) branch1100 .nil)
    (Tr.node (0) branch642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-15823412698412698412698412701`. -/
def branch1102 : Tr ℤ :=
  (Tr.node (-15823412698412698412698412701) (Tr.node (0) (Tr.node (-6578947368421052631578947368)
    (Tr.node (-4132231404958677685950413223) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) .nil .nil) (Tr.node (0) branch828 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (4166666666666666666666666666) .nil .nil) (Tr.node (0) branch926 .nil))
    (Tr.node (0) (Tr.node (5555555555555555555555555555) .nil .nil) (Tr.node (0) branch644
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1103 : Tr ℤ :=
  (Tr.node (0) (Tr.node (14756944444444444444444444445) (Tr.node (-7653061224489795918367346939)
    .nil (Tr.node (0) branch1009 .nil)) (Tr.node (0) (Tr.node (5208333333333333333333333333) .nil
    .nil) .nil)) (Tr.node (0) (Tr.node (8928571428571428571428571428) (Tr.node
    (-5154639175257731958762886597) .nil .nil) (Tr.node (0) branch830 .nil)) (Tr.node (0)
    (Tr.node (5681818181818181818181818181) branch923 .nil) (Tr.node (0) branch646 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `31649735913191457796558622907`. -/
def branch1104 : Tr ℤ :=
  (Tr.node (31649735913191457796558622907) (Tr.node (-37677884648535971459028627577) (Tr.node
    (-28149544473557631452368294478) (Tr.node (23875661375661375661375661377) branch1080
    branch1082) (Tr.node (0) branch1083 branch1084)) (Tr.node (0) (Tr.node
    (-22404100529100529100529100533) branch1086 branch1088) (Tr.node (0) branch1089 branch1090)))
    (Tr.node (0) (Tr.node (-29331136092138455732450206308) (Tr.node
    (-19097222222222222222222222225) branch1092 branch1094) (Tr.node (0) branch1095 branch1097))
    (Tr.node (0) (Tr.node (0) branch1099 branch1101) (Tr.node (0) branch1102 branch1103))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1105 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-189255685036742757021627008060925544630593854202463485924) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1666982411558144708125745790667122649469802548203761793200`. -/
def branch1106 : Tr ℤ :=
  (Tr.node (1666982411558144708125745790667122649469802548203761793200) (Tr.node
    (-457920952243202322648869014525000000000000000000000000000) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch1107 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) branch649 branch1105) (Tr.node
    (0) branch390 branch833)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) branch472 branch11) (Tr.node (0)
    branch310 branch744))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) branch558 branch1012) (Tr.node
    (0) branch13 branch834)) (Tr.node (0) (Tr.node
    (-2752845016995371534470705548375000000000000000000000000000) branch13 branch929) (Tr.node
    (0) branch1106 branch650))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1108 : Tr ℤ :=
  (Tr.node (0) (Tr.node (286832682098714887110919691412923784790141248625845157476) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1109 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) branch560 branch11) (Tr.node (0)
    branch392 branch836)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) branch474 branch11) (Tr.node (0)
    branch312 branch11))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) branch561 branch1014) (Tr.node
    (0) branch313 branch746)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch393 branch931) (Tr.node
    (0) branch1108 branch652))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1110 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-194818660391700160004126128941146440176740924967843394576) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1014692952826689749524137579149665417089368658628532061916`. -/
def branch1111 : Tr ℤ :=
  (Tr.node (-1014692952826689749524137579149665417089368658628532061916) (Tr.node
    (310128895080834438699178329383712710120399823141464800624) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch1112 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) branch654 branch1110) (Tr.node
    (0) branch395 branch11)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) branch476 branch933) (Tr.node
    (0) branch315 branch748))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) branch563 branch11) (Tr.node
    (0) branch13 branch749)) (Tr.node (0) (Tr.node (0) branch477 branch934) (Tr.node (0)
    branch1111 branch655))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1206070319473031229133577465955150543810272634662399829150`. -/
def branch1113 : Tr ℤ :=
  (Tr.node (-1206070319473031229133577465955150543810272634662399829150) (Tr.node (0) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1114 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) branch13 branch1017) (Tr.node
    (0) branch397 branch839)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) branch479 branch936) (Tr.node
    (0) branch13 branch11))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) branch565
    branch1018) (Tr.node (0) branch317 branch751)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch398 branch840) (Tr.node
    (0) branch1113 branch657))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1115 : Tr ℤ :=
  (Tr.node (0) (Tr.node (320933263943476463853808408308593750000000000000000000000) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1637037895552352848059940227280646241351316084390830492114`. -/
def branch1116 : Tr ℤ :=
  (Tr.node (1637037895552352848059940227280646241351316084390830492114) (Tr.node
    (-179521601644531706308304486193462159420745440520479627688) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch1117 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) branch659
    branch1115) (Tr.node (0) branch13 branch842)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) branch481 branch938) (Tr.node
    (0) branch319 branch753))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) branch567 branch1020) (Tr.node
    (0) branch320 branch843)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) branch482 branch11) (Tr.node (0)
    branch1116 branch660))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1912835845455582654367091741437500000000000000000000000000`. -/
def branch1118 : Tr ℤ :=
  (Tr.node (1912835845455582654367091741437500000000000000000000000000) (Tr.node
    (-164086224355265802924997988608821166410404752498384695840) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1119 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) branch13
    branch1022) (Tr.node (0) branch401 branch845)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) branch484 branch940) (Tr.node
    (0) branch242 branch755))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) branch569 branch1023) (Tr.node
    (0) branch322 branch756)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch402 branch11) (Tr.node (0)
    branch1118 branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1120 : Tr ℤ :=
  (Tr.node (0) (Tr.node (326727465222120250585743746207404252006389995003797739560) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1134418601586412831380295002589016825363920672111121834964`. -/
def branch1121 : Tr ℤ :=
  (Tr.node (-1134418601586412831380295002589016825363920672111121834964) (Tr.node
    (292926544008416755449331986881223585686976804448646485950) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1122 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) branch571 branch1120) (Tr.node (0) branch404 branch847)) (Tr.node (0) (Tr.node
    (-2295591808169901093544801169377044081918300989064551988306) branch486 branch942) (Tr.node
    (0) branch13 branch758))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) branch572 branch11) (Tr.node
    (0) branch13 branch11)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) branch487 branch943) (Tr.node
    (0) branch1121 branch663))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1985961010195161237118381142634476159986442236400407660874`. -/
def branch1123 : Tr ℤ :=
  (Tr.node (1985961010195161237118381142634476159986442236400407660874) (Tr.node
    (-495779071603650089005208287732159028306255283192555558472) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1124 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) branch574
    branch11) (Tr.node (0) branch406 branch849)) (Tr.node (0) (Tr.node (0) branch489 branch945)
    (Tr.node (0) branch247 branch665))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) branch13 branch1026) (Tr.node
    (0) branch325 branch11)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch407 branch850) (Tr.node
    (0) branch1123 branch666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1125 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch13
    branch11)) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch13 branch11)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch13 branch11))
    (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11 branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1126 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch13
    branch11)) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11 branch11)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch13 branch11))
    (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11 branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1127 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch1107 branch1109)
    (Tr.node (0) branch1112 branch1114)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch1117 branch1119)
    (Tr.node (0) branch1122 branch1124))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch1125
    branch1125) (Tr.node (0) branch1125 branch1125)) (Tr.node (0) (Tr.node (0) branch1125
    branch1125) (Tr.node (0) branch1125 branch1126))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1128 : Tr ℤ :=
  (Tr.node (0) (Tr.node (723184122607043270590263957215702296803241368660082059194107) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720049494847044149524163331714955230976283641909069970219316`. -/
def branch1129 : Tr ℤ :=
  (Tr.node (720049494847044149524163331714955230976283641909069970219316) (Tr.node
    (719645486185977853302241614523758402574105223442962631368161) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch1130 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) branch671 branch1128) (Tr.node
    (0) branch412 branch855)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch494 branch1031) (Tr.node
    (0) branch329 branch763))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch578 branch1032) (Tr.node
    (0) branch330 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch495 branch949) (Tr.node
    (0) branch1129 branch672))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `713802497560951519578067100980698672207764865083070716871291`. -/
def branch1131 : Tr ℤ :=
  (Tr.node (713802497560951519578067100980698672207764865083070716871291) (Tr.node
    (721564828892298842099322643310615648832366534296388154996820) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1132 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch580 branch1034) (Tr.node
    (0) branch414 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch497 branch951) (Tr.node
    (0) branch332 branch765))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch581 branch1035) (Tr.node
    (0) branch333 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch415 branch952) (Tr.node
    (0) branch1131 branch674))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1133 : Tr ℤ :=
  (Tr.node (0) (Tr.node (722179498902155751084934528628867543714063378535062604271009) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `726146900683847664489679603755784019792544679780057786704914`. -/
def branch1134 : Tr ℤ :=
  (Tr.node (726146900683847664489679603755784019792544679780057786704914) (Tr.node
    (719310115864716354954937775450990593245612229876014818097357) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch1135 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) branch676 branch1133) (Tr.node
    (0) branch417 branch860)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) branch499 branch954) (Tr.node
    (0) branch335 branch768))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) branch583 branch1037) (Tr.node
    (0) branch336 branch769)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) branch500 branch955) (Tr.node
    (0) branch1134 branch677))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `722478717025729192019110493121013919817530018707873464481057`. -/
def branch1136 : Tr ℤ :=
  (Tr.node (722478717025729192019110493121013919817530018707873464481057) (Tr.node
    (719309761160045067294743873883396782002352291160527195979471) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1137 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) branch585 branch1039) (Tr.node
    (0) branch419 branch862)) (Tr.node (0) (Tr.node
    (728534927587637588744262877996533512693957752664803257011241) branch502 branch957) (Tr.node
    (0) branch259 branch679))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) branch586 branch1040) (Tr.node
    (0) branch338 branch771)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) branch420 branch863) (Tr.node
    (0) branch1136 branch680))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1138 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720762412234638760083578012422196642713407210556059979599092) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `722135703688677258007290777177438430227135739682766530326438`. -/
def branch1139 : Tr ℤ :=
  (Tr.node (722135703688677258007290777177438430227135739682766530326438) (Tr.node
    (721649485950729253979108060385452042924982416425418771719039) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch1140 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) branch682 branch1138) (Tr.node
    (0) branch422 branch865)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) branch504 branch959) (Tr.node
    (0) branch340 branch773))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) branch588 branch1042) (Tr.node
    (0) branch341 branch866)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) branch505 branch960) (Tr.node
    (0) branch1139 branch683))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720096589271709897003111192691518337110763101414640381774290`. -/
def branch1141 : Tr ℤ :=
  (Tr.node (720096589271709897003111192691518337110763101414640381774290) (Tr.node
    (721716369023093400463541240933348372146995870983864286862037) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1142 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) branch590 branch1044) (Tr.node
    (0) branch424 branch868)) (Tr.node (0) (Tr.node
    (721731954950920116609129998128224027051346377209828185241702) branch507 branch962) (Tr.node
    (0) branch264 branch775))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) branch591 branch1045) (Tr.node
    (0) branch343 branch776)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) branch425 branch869) (Tr.node
    (0) branch1141 branch685))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1143 : Tr ℤ :=
  (Tr.node (0) (Tr.node (719735795135106817999556069005829798333659644525993508351601) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719967349032357807476613813277379728375101674337966894306399`. -/
def branch1144 : Tr ℤ :=
  (Tr.node (719967349032357807476613813277379728375101674337966894306399) (Tr.node
    (720183467365439658114271978737598336231694361698442973549898) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch1145 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) branch593 branch1143) (Tr.node
    (0) branch427 branch871)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) branch509 branch964) (Tr.node
    (0) branch345 branch778))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) branch594 branch1047) (Tr.node
    (0) branch346 branch779)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) branch510 branch965) (Tr.node
    (0) branch1144 branch687))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `716051199558942681263511246159488154330805940197497696371276`. -/
def branch1146 : Tr ℤ :=
  (Tr.node (716051199558942681263511246159488154330805940197497696371276) (Tr.node
    (720818960971856343242584902643313569745295929412930921284135) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1147 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) branch596 branch1049) (Tr.node
    (0) branch429 branch873)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch512 branch967) (Tr.node
    (0) branch269 branch689))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) branch513 branch1050) (Tr.node
    (0) branch348 branch781)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch430 branch874) (Tr.node
    (0) branch1146 branch690))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch1148 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch580 branch1034) (Tr.node
    (0) branch414 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch497 branch951) (Tr.node
    (0) branch332 branch765))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch581 branch1035) (Tr.node
    (0) branch333 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch415 branch952) (Tr.node
    (0) branch1131 branch674))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720578798994376509107034332439238517559636854954708872285266`. -/
def branch1149 : Tr ℤ :=
  (Tr.node (720578798994376509107034332439238517559636854954708872285266) (Tr.node
    (723184122607043270590263957215702296803241368660082059194107) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1150 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch578 branch1032) (Tr.node
    (0) branch330 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch495 branch949) (Tr.node
    (0) branch1129 branch672))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch494 branch1031) (Tr.node
    (0) branch329 branch763)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) branch412 branch855) (Tr.node
    (0) branch1149 branch694))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1151 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch1130 branch1132)
    (Tr.node (0) branch1135 branch1137)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1140 branch1142)
    (Tr.node (0) branch1145 branch1147))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1140 branch1142)
    (Tr.node (0) branch1145 branch1147)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch1135 branch1137)
    (Tr.node (0) branch1148 branch1150))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1152 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-607258114686388595625587902603354236361306442023181685559846) .nil
    .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `524034135356946103328987275392642162875125948429886795793096`. -/
def branch1153 : Tr ℤ :=
  (Tr.node (524034135356946103328987275392642162875125948429886795793096) (Tr.node
    (769186079276464954328652381151858096077235606073495433251246) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch1154 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) branch697 branch1152) (Tr.node
    (0) branch435 branch880)) (Tr.node (0) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch519 branch1055)
    (Tr.node (0) branch353 branch786))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch601 branch1056)
    (Tr.node (0) branch354 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch520 branch972) (Tr.node
    (0) branch1153 branch698))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1363669825824135843141982487854317743230336037444621903113268`. -/
def branch1155 : Tr ℤ :=
  (Tr.node (1363669825824135843141982487854317743230336037444621903113268) (Tr.node
    (10471174446412942792622125911428787220593765335287308665290) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1156 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch603 branch1058) (Tr.node
    (0) branch437 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch522 branch974) (Tr.node
    (0) branch356 branch788))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch604 branch1059) (Tr.node
    (0) branch357 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch438 branch975) (Tr.node
    (0) branch1155 branch700))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1157 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-219653062379434643081703721432302001204823888182725200668738) .nil
    .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-339872505315615723775061973289183458719384586926788448890340`. -/
def branch1158 : Tr ℤ :=
  (Tr.node (-339872505315615723775061973289183458719384586926788448890340) (Tr.node
    (898320097287776996854543601317291118787199666186865021059110) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch1159 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) branch702 branch1157)
    (Tr.node (0) branch440 branch885)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) branch524 branch977) (Tr.node
    (0) branch359 branch791))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) branch606 branch1061) (Tr.node
    (0) branch360 branch792)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) branch525 branch978) (Tr.node
    (0) branch1158 branch703))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `197144453587188653633123149770750481325574132682717141208488`. -/
def branch1160 : Tr ℤ :=
  (Tr.node (197144453587188653633123149770750481325574132682717141208488) (Tr.node
    (887389442031542225045326237854102537466875671810248102683692) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1161 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) branch608 branch1063)
    (Tr.node (0) branch442 branch887)) (Tr.node (0) (Tr.node
    (-192708189477219846866290616355736666872308910674907894395364) branch527 branch980) (Tr.node
    (0) branch282 branch705))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) branch609 branch1064)
    (Tr.node (0) branch362 branch794)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) branch443 branch888) (Tr.node
    (0) branch1160 branch706))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1162 : Tr ℤ :=
  (Tr.node (0) (Tr.node (320256957944538928435128953309311280045176111817274799331262) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `225706271003411590241762574257544670003275966791278700474684`. -/
def branch1163 : Tr ℤ :=
  (Tr.node (225706271003411590241762574257544670003275966791278700474684) (Tr.node
    (-30409826859343915741059517663904403922764393926504566748754) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch1164 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) branch708 branch1162)
    (Tr.node (0) branch445 branch890)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) branch529 branch982) (Tr.node
    (0) branch364 branch796))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) branch611 branch1066)
    (Tr.node (0) branch365 branch891)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) branch530 branch983) (Tr.node
    (0) branch1163 branch709))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `513967444871754890761030106893662981325574132682717141208488`. -/
def branch1165 : Tr ℤ :=
  (Tr.node (513967444871754890761030106893662981325574132682717141208488) (Tr.node
    (-48781016694259377616849544577066028799476879467880250634548) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1166 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) branch613 branch1068) (Tr.node
    (0) branch447 branch893)) (Tr.node (0) (Tr.node
    (385544484643765284620004172450569612749658002997973206015376) branch532 branch985) (Tr.node
    (0) branch287 branch798))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) branch614 branch1069) (Tr.node
    (0) branch367 branch799)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) branch448 branch894) (Tr.node
    (0) branch1165 branch711))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1167 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706510665332110996276732475699003497968191301254462152786958) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `519085174241474401041082903209013048305193169523845594503336`. -/
def branch1168 : Tr ℤ :=
  (Tr.node (519085174241474401041082903209013048305193169523845594503336) (Tr.node
    (553346254502072248917533303107232639284757596327743617305590) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch1169 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) branch616 branch1167) (Tr.node
    (0) branch450 branch896)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) branch534 branch987) (Tr.node
    (0) branch369 branch801))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) branch617 branch1071) (Tr.node
    (0) branch370 branch802)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) branch535 branch988) (Tr.node
    (0) branch1168 branch713))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1039149241736221562616624501730625760086428417541942763589838`. -/
def branch1170 : Tr ℤ :=
  (Tr.node (1039149241736221562616624501730625760086428417541942763589838) (Tr.node
    (303329114860578433230848107766305680947687668130006409779066) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1171 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) branch619 branch1073)
    (Tr.node (0) branch452 branch898)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) branch537 branch990) (Tr.node
    (0) branch292 branch715))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) branch538 branch1074) (Tr.node
    (0) branch372 branch804)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch453 branch899) (Tr.node
    (0) branch1170 branch716))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch1172 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch603 branch1058) (Tr.node
    (0) branch437 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch522 branch974) (Tr.node
    (0) branch356 branch788))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch604 branch1059) (Tr.node
    (0) branch357 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch438 branch975) (Tr.node
    (0) branch1155 branch700))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `455088914565257770802146371642828903567240413861701070685212`. -/
def branch1173 : Tr ℤ :=
  (Tr.node (455088914565257770802146371642828903567240413861701070685212) (Tr.node
    (-607258114686388595625587902603354236361306442023181685559846) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1174 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch601 branch1056)
    (Tr.node (0) branch354 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch520 branch972) (Tr.node
    (0) branch1153 branch698))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch519 branch1055)
    (Tr.node (0) branch353 branch786)) (Tr.node (0) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) branch435 branch880) (Tr.node
    (0) branch1173 branch720))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1175 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch1154 branch1156)
    (Tr.node (0) branch1159 branch1161)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1164 branch1166)
    (Tr.node (0) branch1169 branch1171))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1164 branch1166)
    (Tr.node (0) branch1169 branch1171)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch1159 branch1161)
    (Tr.node (0) branch1172 branch1174))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1984126984126984126984126984`. -/
def branch1176 : Tr ℤ :=
  (Tr.node (1984126984126984126984126984) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-9486607142857142857142857144`. -/
def branch1177 : Tr ℤ :=
  (Tr.node (-9486607142857142857142857144) (Tr.node (0) (Tr.node (-5859375000000000000000000000)
    (Tr.node (-2314814814814814814814814814) .nil .nil) (Tr.node (0) branch1079 .nil)) (Tr.node
    (0) (Tr.node (-5208333333333333333333333333) .nil .nil) (Tr.node (0) branch631 .nil)))
    (Tr.node (0) (Tr.node (6250000000000000000000000000) (Tr.node (-4464285714285714285714285714)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (4629629629629629629629629629) branch1176 .nil)
    (Tr.node (0) branch723 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-12070105820105820105820105822`. -/
def branch1178 : Tr ℤ :=
  (Tr.node (-12070105820105820105820105822) (Tr.node (8680555555555555555555555555) (Tr.node
    (5208333333333333333333333333) (Tr.node (3571428571428571428571428571) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (4032258064516129032258064516) .nil .nil) (Tr.node (0) branch812
    .nil))) (Tr.node (0) (Tr.node (8333333333333333333333333333) (Tr.node
    (3787878787878787878787878787) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-6578947368421052631578947368) branch914 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1811594202898550724637681159`. -/
def branch1179 : Tr ℤ :=
  (Tr.node (1811594202898550724637681159) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1180 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7638888888888888888888888890) (Tr.node (5952380952380952380952380952)
    (Tr.node (-3968253968253968253968253968) .nil .nil) (Tr.node (0) branch1085 .nil)) (Tr.node
    (0) (Tr.node (4629629629629629629629629629) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (6696428571428571428571428571) (Tr.node (3378378378378378378378378378) .nil .nil) (Tr.node
    (0) branch910 .nil)) (Tr.node (0) (Tr.node (5208333333333333333333333333) branch1179 .nil)
    (Tr.node (0) branch727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1181 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-10416666666666666666666666669) (Tr.node (-6944444444444444444444444445)
    (Tr.node (3472222222222222222222222222) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch723 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (4166666666666666666666666666) .nil
    .nil) (Tr.node (0) branch912 .nil)) (Tr.node (0) (Tr.node (-5357142857142857142857142857)
    branch1087 .nil) (Tr.node (0) branch631 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2232142857142857142857142857`. -/
def branch1182 : Tr ℤ :=
  (Tr.node (2232142857142857142857142857) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-16046626984126984126984126986`. -/
def branch1183 : Tr ℤ :=
  (Tr.node (-16046626984126984126984126986) (Tr.node (9837962962962962962962962963) (Tr.node
    (5208333333333333333333333333) .nil (Tr.node (0) branch830 .nil)) (Tr.node (0) (Tr.node
    (-5555555555555555555555555555) .nil .nil) (Tr.node (0) branch816 .nil))) (Tr.node (0)
    (Tr.node (-6944444444444444444444444444) (Tr.node (-4716981132075471698113207547) .nil .nil)
    (Tr.node (0) branch914 .nil)) (Tr.node (0) (Tr.node (0) branch1182 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2380952380952380952380952380`. -/
def branch1184 : Tr ℤ :=
  (Tr.node (-2380952380952380952380952380) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1185 : Tr ℤ :=
  (Tr.node (0) (Tr.node (13888888888888888888888888889) (Tr.node (0) (Tr.node
    (-4385964912280701754385964912) .nil .nil) (Tr.node (0) branch830 .nil)) (Tr.node (0)
    (Tr.node (-6097560975609756097560975609) branch1184 .nil) (Tr.node (0) branch731 .nil)))
    (Tr.node (0) (Tr.node (-8578431372549019607843137256) (Tr.node
    (-2976190476190476190476190476) .nil .nil) (Tr.node (0) branch631 .nil)) (Tr.node (0)
    (Tr.node (-5681818181818181818181818182) .nil .nil) (Tr.node (0) branch634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-10119047619047619047619047622`. -/
def branch1186 : Tr ℤ :=
  (Tr.node (-10119047619047619047619047622) (Tr.node (-9408602150537634408602150538) (Tr.node (0)
    (Tr.node (3472222222222222222222222222) .nil .nil) (Tr.node (0) branch1091 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch819 .nil))) (Tr.node (0) (Tr.node (7812500000000000000000000000)
    (Tr.node (3968253968253968253968253968) .nil .nil) (Tr.node (0) branch917 .nil)) (Tr.node (0)
    (Tr.node (-6329113924050632911392405063) branch1087 .nil) (Tr.node (0) branch733 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2369668246445497630331753554`. -/
def branch1187 : Tr ℤ :=
  (Tr.node (-2369668246445497630331753554) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1188 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-9868421052631578947368421053) (Tr.node (-7352941176470588235294117647)
    (Tr.node (-4347826086956521739130434782) .nil .nil) (Tr.node (0) branch923 .nil)) (Tr.node
    (0) (Tr.node (-3472222222222222222222222222) branch1187 .nil) (Tr.node (0) branch737 .nil)))
    (Tr.node (0) (Tr.node (8680555555555555555555555555) (Tr.node (-5050505050505050505050505050)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (4687500000000000000000000000) branch1096 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2439024390243902439024390243`. -/
def branch1189 : Tr ℤ :=
  (Tr.node (-2439024390243902439024390243) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1190 : Tr ℤ :=
  (Tr.node (0) (Tr.node (8854166666666666666666666667) (Tr.node (0) (Tr.node
    (2976190476190476190476190476) .nil .nil) (Tr.node (0) branch1098 .nil)) (Tr.node (0)
    (Tr.node (4385964912280701754385964912) .nil .nil) (Tr.node (0) branch826 .nil))) (Tr.node
    (0) (Tr.node (-8333333333333333333333333334) (Tr.node (3906250000000000000000000000) .nil
    .nil) (Tr.node (0) branch923 .nil)) (Tr.node (0) (Tr.node (0) branch1189 .nil) (Tr.node (0)
    branch739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1191 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-10912698412698412698412698413) (Tr.node (-5208333333333333333333333333)
    (Tr.node (-4273504273504273504273504273) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-7882882882882882882882882883) (Tr.node (3676470588235294117647058823) .nil .nil) (Tr.node
    (0) branch920 .nil)) (Tr.node (0) (Tr.node (-5434782608695652173913043478) branch1100 .nil)
    (Tr.node (0) branch642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2487562189054726368159203980`. -/
def branch1192 : Tr ℤ :=
  (Tr.node (-2487562189054726368159203980) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-15823412698412698412698412701`. -/
def branch1193 : Tr ℤ :=
  (Tr.node (-15823412698412698412698412701) (Tr.node (0) (Tr.node (-6578947368421052631578947368)
    (Tr.node (-4132231404958677685950413223) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) .nil .nil) (Tr.node (0) branch828 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (4166666666666666666666666666) .nil .nil) (Tr.node (0) branch926 .nil))
    (Tr.node (0) (Tr.node (5555555555555555555555555555) branch1192 .nil) (Tr.node (0) branch644
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1785714285714285714285714285`. -/
def branch1194 : Tr ℤ :=
  (Tr.node (1785714285714285714285714285) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1195 : Tr ℤ :=
  (Tr.node (0) (Tr.node (14756944444444444444444444445) (Tr.node (-7653061224489795918367346939)
    .nil (Tr.node (0) branch1009 .nil)) (Tr.node (0) (Tr.node (5208333333333333333333333333)
    branch1194 .nil) .nil)) (Tr.node (0) (Tr.node (8928571428571428571428571428) (Tr.node
    (-5154639175257731958762886597) .nil .nil) (Tr.node (0) branch830 .nil)) (Tr.node (0)
    (Tr.node (5681818181818181818181818181) branch923 .nil) (Tr.node (0) branch646 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `34062422825851312325953303824`. -/
def branch1196 : Tr ℤ :=
  (Tr.node (34062422825851312325953303824) (Tr.node (-34080576159923135020105232133) (Tr.node
    (-26066211140224298119034961145) (Tr.node (23875661375661375661375661377) branch1177
    branch1082) (Tr.node (0) branch1178 branch1084)) (Tr.node (0) (Tr.node
    (-20211118072960178223336118077) branch1180 branch1181) (Tr.node (0) branch1183 branch1185)))
    (Tr.node (0) (Tr.node (-27347009108011471605466079324) (Tr.node
    (-16865079365079365079365079368) branch1186 branch1094) (Tr.node (0) branch1095 branch1188))
    (Tr.node (0) (Tr.node (0) branch1190 branch1191) (Tr.node (0) branch1193 branch1195))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1407244120743912478325395349410466651430679754799598084306`. -/
def branch1197 : Tr ℤ :=
  (Tr.node (1407244120743912478325395349410466651430679754799598084306) (Tr.node
    (290884562317927799092360897699637356265620874826342870800) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch1198 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) branch649 branch1105) (Tr.node
    (0) branch390 branch833)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) branch472 branch11) (Tr.node (0)
    branch1197 branch744))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) branch558 branch1012) (Tr.node
    (0) branch13 branch834)) (Tr.node (0) (Tr.node
    (-2752845016995371534470705548375000000000000000000000000000) branch13 branch929) (Tr.node
    (0) branch1106 branch650))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-972832272758083081746333902319317681911903735399813577616`. -/
def branch1199 : Tr ℤ :=
  (Tr.node (-972832272758083081746333902319317681911903735399813577616) (Tr.node
    (288858862364701962703276604481513032808659074386990297312) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-791710768281035079122180031068378129877632802555228097056`. -/
def branch1200 : Tr ℤ :=
  (Tr.node (-791710768281035079122180031068378129877632802555228097056) (Tr.node (0) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1201 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) branch560 branch11) (Tr.node (0)
    branch392 branch836)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) branch474 branch11) (Tr.node (0)
    branch1199 branch11))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) branch561 branch1014) (Tr.node
    (0) branch1200 branch746)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch393 branch931) (Tr.node
    (0) branch1108 branch652))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1502943353905727868101626935632978292016700083108162542780`. -/
def branch1202 : Tr ℤ :=
  (Tr.node (1502943353905727868101626935632978292016700083108162542780) (Tr.node
    (275625130823573229590596036932431781243133909285706357098) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch1203 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) branch654 branch1110) (Tr.node
    (0) branch395 branch11)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) branch476 branch933) (Tr.node
    (0) branch1202 branch748))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) branch563 branch11) (Tr.node
    (0) branch13 branch749)) (Tr.node (0) (Tr.node (0) branch477 branch934) (Tr.node (0)
    branch1111 branch655))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1204 : Tr ℤ :=
  (Tr.node (0) (Tr.node (267759580117673900225989469415899101158183156099822388242) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-927725460163889328854223419945937652695775284197686052010`. -/
def branch1205 : Tr ℤ :=
  (Tr.node (-927725460163889328854223419945937652695775284197686052010) (Tr.node
    (-184824016444043766231742903535594202946192017316826648080) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1206 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) branch13 branch1017) (Tr.node
    (0) branch397 branch839)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) branch479 branch936) (Tr.node
    (0) branch1204 branch11))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) branch565
    branch1018) (Tr.node (0) branch1205 branch751)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch398 branch840) (Tr.node
    (0) branch1113 branch657))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-918539730310463226765515981552683881266478185239672340796`. -/
def branch1207 : Tr ℤ :=
  (Tr.node (-918539730310463226765515981552683881266478185239672340796) (Tr.node
    (295131814774393505869388966023612242969430372394231098762) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch1208 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) branch659
    branch1115) (Tr.node (0) branch13 branch842)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) branch481 branch938) (Tr.node
    (0) branch1207 branch753))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) branch567 branch1020) (Tr.node
    (0) branch320 branch843)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) branch482 branch11) (Tr.node (0)
    branch1116 branch660))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1074692258617079745058507243185864107471625358827482609004`. -/
def branch1209 : Tr ℤ :=
  (Tr.node (-1074692258617079745058507243185864107471625358827482609004) (Tr.node (0) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1974150425052707877907809578311154372796626695813900186980`. -/
def branch1210 : Tr ℤ :=
  (Tr.node (-1974150425052707877907809578311154372796626695813900186980) (Tr.node
    (-172663938731264502162488423555812306600346333124490842824) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1211 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) branch13
    branch1022) (Tr.node (0) branch401 branch845)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) branch484 branch940) (Tr.node
    (0) branch1209 branch755))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) branch569 branch1023) (Tr.node
    (0) branch1210 branch756)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch402 branch11) (Tr.node (0)
    branch1118 branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1212 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-163840483109365558285119727939379021249534743434505700640) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1213 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) branch571 branch1120) (Tr.node (0) branch404 branch847)) (Tr.node (0) (Tr.node
    (-2295591808169901093544801169377044081918300989064551988306) branch486 branch942) (Tr.node
    (0) branch1212 branch758))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) branch572 branch11) (Tr.node
    (0) branch11 branch11)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) branch487 branch943) (Tr.node
    (0) branch1121 branch663))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1767674177889306607066686664978788137766624894848886889040`. -/
def branch1214 : Tr ℤ :=
  (Tr.node (1767674177889306607066686664978788137766624894848886889040) (Tr.node
    (-157461372702445063664470760725044828673991749692227139720) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1466208618916443828184675626260329315056014261662847426580`. -/
def branch1215 : Tr ℤ :=
  (Tr.node (1466208618916443828184675626260329315056014261662847426580) (Tr.node
    (285844559842962388521121782146376461777100758877265572810) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1216 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) branch574
    branch11) (Tr.node (0) branch406 branch849)) (Tr.node (0) (Tr.node (0) branch489 branch945)
    (Tr.node (0) branch1214 branch665))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) branch13 branch1026) (Tr.node
    (0) branch1215 branch11)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch407 branch850) (Tr.node
    (0) branch1123 branch666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1217 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch13
    branch11)) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11 branch11)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11 branch11))
    (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11 branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1218 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch1198 branch1201)
    (Tr.node (0) branch1203 branch1206)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch1208 branch1211)
    (Tr.node (0) branch1213 branch1216))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch1126
    branch1217) (Tr.node (0) branch1126 branch1217)) (Tr.node (0) (Tr.node (0) branch1126
    branch1217) (Tr.node (0) branch1217 branch1217))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `717938660283493073355273809375199760001554586520914601203292`. -/
def branch1219 : Tr ℤ :=
  (Tr.node (717938660283493073355273809375199760001554586520914601203292) (Tr.node
    (719362076712268859801304160928809664067665635853408775447589) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch1220 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) branch671 branch1128) (Tr.node
    (0) branch412 branch855)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch494 branch1031) (Tr.node
    (0) branch1219 branch763))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch578 branch1032) (Tr.node
    (0) branch330 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch495 branch949) (Tr.node
    (0) branch1129 branch672))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `723092962371175354880839517438865913225152483778065603784846`. -/
def branch1221 : Tr ℤ :=
  (Tr.node (723092962371175354880839517438865913225152483778065603784846) (Tr.node
    (719656795002414402621571388270230296849583246979418643235264) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720488543391261342745821087423766001619532811048295588003532`. -/
def branch1222 : Tr ℤ :=
  (Tr.node (720488543391261342745821087423766001619532811048295588003532) (Tr.node
    (721178027657200806719008767576265128165771822470349500316220) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1223 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch580 branch1034) (Tr.node
    (0) branch414 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch497 branch951) (Tr.node
    (0) branch1221 branch765))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch581 branch1035) (Tr.node
    (0) branch1222 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch415 branch952) (Tr.node
    (0) branch1131 branch674))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `716008014325214174653840810295825804943282122829622793921984`. -/
def branch1224 : Tr ℤ :=
  (Tr.node (716008014325214174653840810295825804943282122829622793921984) (Tr.node
    (720618882879162147255138793145841411705272736263471603034972) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch1225 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) branch676 branch1133) (Tr.node
    (0) branch417 branch860)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) branch499 branch954) (Tr.node
    (0) branch1224 branch768))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) branch583 branch1037) (Tr.node
    (0) branch336 branch769)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) branch500 branch955) (Tr.node
    (0) branch1134 branch677))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `711806560950285972616751430009767779311615883088746964596561`. -/
def branch1226 : Tr ℤ :=
  (Tr.node (711806560950285972616751430009767779311615883088746964596561) (Tr.node
    (722060845594655061696977687787018897250630711819635099705142) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `721257325804304585577167517048809092592480911249238595782463`. -/
def branch1227 : Tr ℤ :=
  (Tr.node (721257325804304585577167517048809092592480911249238595782463) (Tr.node
    (720312460348874859130186058841850626305339044322840276935243) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1228 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) branch585 branch1039) (Tr.node
    (0) branch419 branch862)) (Tr.node (0) (Tr.node
    (728534927587637588744262877996533512693957752664803257011241) branch502 branch957) (Tr.node
    (0) branch1226 branch679))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) branch586 branch1040) (Tr.node
    (0) branch1227 branch771)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) branch420 branch863) (Tr.node
    (0) branch1136 branch680))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `721458901346496068114973383486247643355009275217631529224500`. -/
def branch1229 : Tr ℤ :=
  (Tr.node (721458901346496068114973383486247643355009275217631529224500) (Tr.node
    (720138429410789981542914194891688137755048254993290158594293) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch1230 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) branch682 branch1138) (Tr.node
    (0) branch422 branch865)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) branch504 branch959) (Tr.node
    (0) branch1229 branch773))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) branch588 branch1042) (Tr.node
    (0) branch341 branch866)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) branch505 branch960) (Tr.node
    (0) branch1139 branch683))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `717443278087642047234109030149132250774614056387637602792926`. -/
def branch1231 : Tr ℤ :=
  (Tr.node (717443278087642047234109030149132250774614056387637602792926) (Tr.node
    (719962815024402269221962990550079008949631299709111878070809) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `715292230207446569441709734520702643222464336066419678376038`. -/
def branch1232 : Tr ℤ :=
  (Tr.node (715292230207446569441709734520702643222464336066419678376038) (Tr.node
    (722515093322257608879805043102380324687574802502779919109046) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1233 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) branch590 branch1044) (Tr.node
    (0) branch424 branch868)) (Tr.node (0) (Tr.node
    (721731954950920116609129998128224027051346377209828185241702) branch507 branch962) (Tr.node
    (0) branch1231 branch775))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) branch591 branch1045) (Tr.node
    (0) branch1232 branch776)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) branch425 branch869) (Tr.node
    (0) branch1141 branch685))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `718567130943146644430388440912674681489975100165869470088882`. -/
def branch1234 : Tr ℤ :=
  (Tr.node (718567130943146644430388440912674681489975100165869470088882) (Tr.node
    (721937942294366161757662796659650331031267697566057487167875) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `722284824033695831334155829604684006691384036745675131536921`. -/
def branch1235 : Tr ℤ :=
  (Tr.node (722284824033695831334155829604684006691384036745675131536921) (Tr.node
    (719817433129857312291982191602603231037249547379354485962312) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch1236 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) branch593 branch1143) (Tr.node
    (0) branch427 branch871)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) branch509 branch964) (Tr.node
    (0) branch1234 branch778))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) branch594 branch1047) (Tr.node
    (0) branch1235 branch779)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) branch510 branch965) (Tr.node
    (0) branch1144 branch687))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `717036152787020666494302450417919990195969624585345604052344`. -/
def branch1237 : Tr ℤ :=
  (Tr.node (717036152787020666494302450417919990195969624585345604052344) (Tr.node
    (721981790399310320956781632541088220588323999773070902981558) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `716050081939315100672892906112926809386280981011963889196437`. -/
def branch1238 : Tr ℤ :=
  (Tr.node (716050081939315100672892906112926809386280981011963889196437) (Tr.node
    (718110649520450167812885582174980492584657551375956626256355) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1239 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) branch596 branch1049) (Tr.node
    (0) branch429 branch873)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch512 branch967) (Tr.node
    (0) branch1237 branch689))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) branch513 branch1050) (Tr.node
    (0) branch1238 branch781)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch430 branch874) (Tr.node
    (0) branch1146 branch690))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch1240 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) branch593 branch1143) (Tr.node
    (0) branch427 branch871)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) branch509 branch964) (Tr.node
    (0) branch1234 branch778))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) branch594 branch1047) (Tr.node
    (0) branch346 branch779)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) branch510 branch965) (Tr.node
    (0) branch1144 branch687))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch1241 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch580 branch1034) (Tr.node
    (0) branch414 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch497 branch951) (Tr.node
    (0) branch1221 branch765))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch581 branch1035) (Tr.node
    (0) branch1222 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch415 branch952) (Tr.node
    (0) branch1131 branch674))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1242 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch578 branch1032) (Tr.node
    (0) branch330 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch495 branch949) (Tr.node
    (0) branch1129 branch672))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch494 branch1031) (Tr.node
    (0) branch1219 branch763)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) branch412 branch855) (Tr.node
    (0) branch1149 branch694))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1243 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch1220 branch1223)
    (Tr.node (0) branch1225 branch1228)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1230 branch1233)
    (Tr.node (0) branch1236 branch1239))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1230 branch1233)
    (Tr.node (0) branch1240 branch1239)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch1225 branch1228)
    (Tr.node (0) branch1241 branch1242))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `829789904724910977694544808825256940780311860525450023194100`. -/
def branch1244 : Tr ℤ :=
  (Tr.node (829789904724910977694544808825256940780311860525450023194100) (Tr.node
    (904479205472208001092331987414159548471707221744980346712546) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch1245 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) branch697 branch1152) (Tr.node
    (0) branch435 branch880)) (Tr.node (0) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch519 branch1055)
    (Tr.node (0) branch1244 branch786))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch601 branch1056)
    (Tr.node (0) branch354 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch520 branch972) (Tr.node
    (0) branch1153 branch698))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `36745553780766570016229061946037798002628102880586648965560`. -/
def branch1246 : Tr ℤ :=
  (Tr.node (36745553780766570016229061946037798002628102880586648965560) (Tr.node
    (774721375907657565299429400951618964090220708681758576645950) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `401526739928784060725046833828373120971073301982581947043794`. -/
def branch1247 : Tr ℤ :=
  (Tr.node (401526739928784060725046833828373120971073301982581947043794) (Tr.node
    (142035901875546567741211778206063137721939264061754719196548) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1248 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch603 branch1058) (Tr.node
    (0) branch437 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch522 branch974) (Tr.node
    (0) branch1246 branch788))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch604 branch1059) (Tr.node
    (0) branch1247 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch438 branch975) (Tr.node
    (0) branch1155 branch700))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1125860838048692084300126516064872118222179282664829910317150`. -/
def branch1249 : Tr ℤ :=
  (Tr.node (1125860838048692084300126516064872118222179282664829910317150) (Tr.node
    (383865553148238039175408813854290826765209514109269786830500) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch1250 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) branch702 branch1157)
    (Tr.node (0) branch440 branch885)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) branch524 branch977) (Tr.node
    (0) branch1249 branch791))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) branch606 branch1061) (Tr.node
    (0) branch360 branch792)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) branch525 branch978) (Tr.node
    (0) branch1158 branch703))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1729718734060351142658815063461127076020658460369919890003948`. -/
def branch1251 : Tr ℤ :=
  (Tr.node (1729718734060351142658815063461127076020658460369919890003948) (Tr.node
    (-199531153993785093440905107907461622534098657065292763325432) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `285070268144278540161108651502389827228773718790737482775374`. -/
def branch1252 : Tr ℤ :=
  (Tr.node (285070268144278540161108651502389827228773718790737482775374) (Tr.node
    (503765607350656898313979604342338027920532904098276925002620) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1253 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) branch608 branch1063)
    (Tr.node (0) branch442 branch887)) (Tr.node (0) (Tr.node
    (-192708189477219846866290616355736666872308910674907894395364) branch527 branch980) (Tr.node
    (0) branch1251 branch705))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) branch609 branch1064)
    (Tr.node (0) branch1252 branch794)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) branch443 branch888) (Tr.node
    (0) branch1160 branch706))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270071575707434810902312525168643487581016357747458467822122`. -/
def branch1254 : Tr ℤ :=
  (Tr.node (270071575707434810902312525168643487581016357747458467822122) (Tr.node
    (582292835585942478324167892819592968207920278694206340830706) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch1255 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) branch708 branch1162)
    (Tr.node (0) branch445 branch890)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) branch529 branch982) (Tr.node
    (0) branch1254 branch796))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) branch611 branch1066)
    (Tr.node (0) branch365 branch891)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) branch530 branch983) (Tr.node
    (0) branch1163 branch709))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `889847880594296024672532642695820828033930638835214798745544`. -/
def branch1256 : Tr ℤ :=
  (Tr.node (889847880594296024672532642695820828033930638835214798745544) (Tr.node
    (650171226958595858940047273053193139370663247696611998579348) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1269311041625851202511642768639953973281508623955858854835442`. -/
def branch1257 : Tr ℤ :=
  (Tr.node (1269311041625851202511642768639953973281508623955858854835442) (Tr.node
    (-423542874443480746275612769340664991000721289656312430168476) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1258 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) branch613 branch1068) (Tr.node
    (0) branch447 branch893)) (Tr.node (0) (Tr.node
    (385544484643765284620004172450569612749658002997973206015376) branch532 branch985) (Tr.node
    (0) branch1256 branch798))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) branch614 branch1069) (Tr.node
    (0) branch1257 branch799)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) branch448 branch894) (Tr.node
    (0) branch1165 branch711))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `729197762269159268935243770453296253484767795546595104448050`. -/
def branch1259 : Tr ℤ :=
  (Tr.node (729197762269159268935243770453296253484767795546595104448050) (Tr.node
    (-158267866500611921361956630321175016218719581253528591792290) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `97955311357355489296475405253230263828216159125439089900922`. -/
def branch1260 : Tr ℤ :=
  (Tr.node (97955311357355489296475405253230263828216159125439089900922) (Tr.node
    (720288575996531699227506567012369417343906177734635819607288) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch1261 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) branch616 branch1167) (Tr.node
    (0) branch450 branch896)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) branch534 branch987) (Tr.node
    (0) branch1259 branch801))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) branch617 branch1071) (Tr.node
    (0) branch1260 branch802)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) branch535 branch988) (Tr.node
    (0) branch1168 branch713))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `960968734060351142658815063462752076020658460369919890003948`. -/
def branch1262 : Tr ℤ :=
  (Tr.node (960968734060351142658815063462752076020658460369919890003948) (Tr.node
    (-167671910269854575141894843797398927624493702299921483721034) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1133851018137564579557870234051201989839362347466514656297744`. -/
def branch1263 : Tr ℤ :=
  (Tr.node (1133851018137564579557870234051201989839362347466514656297744) (Tr.node
    (1426324344460602560262879327760924056886078448842526559457100) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1264 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) branch619 branch1073)
    (Tr.node (0) branch452 branch898)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) branch537 branch990) (Tr.node
    (0) branch1262 branch715))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) branch538 branch1074) (Tr.node
    (0) branch1263 branch804)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch453 branch899) (Tr.node
    (0) branch1170 branch716))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch1265 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) branch616 branch1167) (Tr.node
    (0) branch450 branch896)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) branch534 branch987) (Tr.node
    (0) branch1259 branch801))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) branch617 branch1071) (Tr.node
    (0) branch370 branch802)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) branch535 branch988) (Tr.node
    (0) branch1168 branch713))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch1266 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch603 branch1058) (Tr.node
    (0) branch437 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch522 branch974) (Tr.node
    (0) branch1246 branch788))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch604 branch1059) (Tr.node
    (0) branch1247 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch438 branch975) (Tr.node
    (0) branch1155 branch700))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1267 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch601 branch1056)
    (Tr.node (0) branch354 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch520 branch972) (Tr.node
    (0) branch1153 branch698))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch519 branch1055)
    (Tr.node (0) branch1244 branch786)) (Tr.node (0) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) branch435 branch880) (Tr.node
    (0) branch1173 branch720))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1268 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch1245 branch1248)
    (Tr.node (0) branch1250 branch1253)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1255 branch1258)
    (Tr.node (0) branch1261 branch1264))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1255 branch1258)
    (Tr.node (0) branch1265 branch1264)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch1250 branch1253)
    (Tr.node (0) branch1266 branch1267))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1666666666666666666666666666`. -/
def branch1269 : Tr ℤ :=
  (Tr.node (1666666666666666666666666666) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-9486607142857142857142857144`. -/
def branch1270 : Tr ℤ :=
  (Tr.node (-9486607142857142857142857144) (Tr.node (0) (Tr.node (-5859375000000000000000000000)
    (Tr.node (-2314814814814814814814814814) .nil .nil) (Tr.node (0) branch1079 .nil)) (Tr.node
    (0) (Tr.node (-5208333333333333333333333333) branch1269 .nil) (Tr.node (0) branch631 .nil)))
    (Tr.node (0) (Tr.node (6250000000000000000000000000) (Tr.node (-4464285714285714285714285714)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (4629629629629629629629629629) branch1176 .nil)
    (Tr.node (0) branch723 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2314814814814814814814814814`. -/
def branch1271 : Tr ℤ :=
  (Tr.node (-2314814814814814814814814814) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1272 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-9548611111111111111111111112) (Tr.node (6578947368421052631578947368)
    (Tr.node (-4166666666666666666666666666) .nil .nil) (Tr.node (0) branch995 .nil)) (Tr.node
    (0) (Tr.node (0) branch1271 .nil) (Tr.node (0) branch810 .nil))) (Tr.node (0) (Tr.node
    (-7291666666666666666666666667) .nil (Tr.node (0) branch810 .nil)) (Tr.node (0) (Tr.node
    (4464285714285714285714285714) branch1081 .nil) (Tr.node (0) branch625 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2272727272727272727272727272`. -/
def branch1273 : Tr ℤ :=
  (Tr.node (-2272727272727272727272727272) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-9986772486772486772486772489`. -/
def branch1274 : Tr ℤ :=
  (Tr.node (-9986772486772486772486772489) (Tr.node (8680555555555555555555555555) (Tr.node
    (5208333333333333333333333333) (Tr.node (3571428571428571428571428571) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (4032258064516129032258064516) branch1273 .nil) (Tr.node (0) branch812
    .nil))) (Tr.node (0) (Tr.node (6944444444444444444444444445) (Tr.node
    (3787878787878787878787878787) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-6578947368421052631578947368) branch914 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1275 : Tr ℤ :=
  (Tr.node (0) (Tr.node (11160714285714285714285714286) (Tr.node (-7211538461538461538461538462)
    (Tr.node (-2604166666666666666666666666) .nil .nil) (Tr.node (0) branch998 .nil)) (Tr.node
    (0) (Tr.node (-5952380952380952380952380952) .nil .nil) (Tr.node (0) branch631 .nil)))
    (Tr.node (0) (Tr.node (-8101851851851851851851851852) (Tr.node
    (-5000000000000000000000000000) .nil .nil) (Tr.node (0) branch908 .nil)) (Tr.node (0)
    (Tr.node (0) branch830 .nil) (Tr.node (0) branch628 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2252252252252252252252252252`. -/
def branch1276 : Tr ℤ :=
  (Tr.node (-2252252252252252252252252252) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1277 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7638888888888888888888888890) (Tr.node (5952380952380952380952380952)
    (Tr.node (-3968253968253968253968253968) .nil .nil) (Tr.node (0) branch1085 .nil)) (Tr.node
    (0) (Tr.node (4629629629629629629629629629) branch1276 .nil) .nil)) (Tr.node (0) (Tr.node
    (6696428571428571428571428571) (Tr.node (3378378378378378378378378378) .nil .nil) (Tr.node
    (0) branch910 .nil)) (Tr.node (0) (Tr.node (5208333333333333333333333333) branch1179 .nil)
    (Tr.node (0) branch727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2016129032258064516129032258`. -/
def branch1278 : Tr ℤ :=
  (Tr.node (2016129032258064516129032258) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1279 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-10416666666666666666666666669) (Tr.node (-6944444444444444444444444445)
    (Tr.node (3472222222222222222222222222) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch1278
    .nil) (Tr.node (0) branch723 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) .nil .nil) (Tr.node (0) branch912 .nil)) (Tr.node (0) (Tr.node
    (-5357142857142857142857142857) branch1087 .nil) (Tr.node (0) branch631 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1388888888888888888888888888`. -/
def branch1280 : Tr ℤ :=
  (Tr.node (-1388888888888888888888888888) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-13963293650793650793650793653`. -/
def branch1281 : Tr ℤ :=
  (Tr.node (-13963293650793650793650793653) (Tr.node (9837962962962962962962962963) (Tr.node
    (5208333333333333333333333333) .nil (Tr.node (0) branch830 .nil)) (Tr.node (0) (Tr.node
    (-5555555555555555555555555555) branch1280 .nil) (Tr.node (0) branch816 .nil))) (Tr.node (0)
    (Tr.node (-6944444444444444444444444444) (Tr.node (-4716981132075471698113207547) .nil .nil)
    (Tr.node (0) branch914 .nil)) (Tr.node (0) (Tr.node (0) branch1182 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1851851851851851851851851851`. -/
def branch1282 : Tr ℤ :=
  (Tr.node (1851851851851851851851851851) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-11507936507936507936507936510`. -/
def branch1283 : Tr ℤ :=
  (Tr.node (-11507936507936507936507936510) (Tr.node (-7392473118279569892473118280) (Tr.node (0)
    (Tr.node (3472222222222222222222222222) .nil .nil) (Tr.node (0) branch1091 .nil)) (Tr.node
    (0) (Tr.node (0) branch1282 .nil) (Tr.node (0) branch819 .nil))) (Tr.node (0) (Tr.node
    (7812500000000000000000000000) (Tr.node (3968253968253968253968253968) .nil .nil) (Tr.node
    (0) branch917 .nil)) (Tr.node (0) (Tr.node (-6329113924050632911392405063) branch1087 .nil)
    (Tr.node (0) branch733 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1488095238095238095238095238`. -/
def branch1284 : Tr ℤ :=
  (Tr.node (-1488095238095238095238095238) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1285 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-6818181818181818181818181818) (Tr.node
    (3125000000000000000000000000) .nil .nil) (Tr.node (0) branch1002 .nil)) (Tr.node (0)
    (Tr.node (-5747126436781609195402298850) branch1284 .nil) (Tr.node (0) branch821 .nil)))
    (Tr.node (0) (Tr.node (6076388888888888888888888889) (Tr.node (3968253968253968253968253968)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (5208333333333333333333333333) branch1093 .nil)
    (Tr.node (0) branch637 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `17906746031746031746031746033`. -/
def branch1286 : Tr ℤ :=
  (Tr.node (17906746031746031746031746033) (Tr.node (-8487654320987654320987654322) (Tr.node (0)
    .nil (Tr.node (0) branch1004 .nil)) (Tr.node (0) (Tr.node (-5494505494505494505494505494)
    branch1087 .nil) (Tr.node (0) branch823 .nil))) (Tr.node (0) (Tr.node
    (6944444444444444444444444445) (Tr.node (3472222222222222222222222222) .nil .nil) (Tr.node
    (0) branch920 .nil)) (Tr.node (0) (Tr.node (-5000000000000000000000000000) .nil .nil)
    (Tr.node (0) branch735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1287 : Tr ℤ :=
  (Tr.node (0) (Tr.node (8854166666666666666666666667) (Tr.node (0) (Tr.node
    (2976190476190476190476190476) .nil .nil) (Tr.node (0) branch1098 .nil)) (Tr.node (0)
    (Tr.node (4385964912280701754385964912) .nil .nil) (Tr.node (0) branch826 .nil))) (Tr.node
    (0) (Tr.node (-6481481481481481481481481483) (Tr.node (3906250000000000000000000000) .nil
    .nil) (Tr.node (0) branch923 .nil)) (Tr.node (0) (Tr.node (0) branch1189 .nil) (Tr.node (0)
    branch739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2304147465437788018433179723`. -/
def branch1288 : Tr ℤ :=
  (Tr.node (-2304147465437788018433179723) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-15823412698412698412698412701`. -/
def branch1289 : Tr ℤ :=
  (Tr.node (-15823412698412698412698412701) (Tr.node (0) (Tr.node (-6578947368421052631578947368)
    (Tr.node (-4132231404958677685950413223) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) branch1288 .nil) (Tr.node (0) branch828 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (4166666666666666666666666666) .nil .nil) (Tr.node (0) branch926 .nil))
    (Tr.node (0) (Tr.node (4166666666666666666666666667) branch1192 .nil) (Tr.node (0) branch644
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2222222222222222222222222222`. -/
def branch1290 : Tr ℤ :=
  (Tr.node (-2222222222222222222222222222) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1291 : Tr ℤ :=
  (Tr.node (0) (Tr.node (13268849206349206349206349207) (Tr.node (-7653061224489795918367346939)
    .nil (Tr.node (0) branch1009 .nil)) (Tr.node (0) (Tr.node (5208333333333333333333333333)
    branch1194 .nil) .nil)) (Tr.node (0) (Tr.node (8928571428571428571428571428) (Tr.node
    (-5154639175257731958762886597) branch1290 .nil) (Tr.node (0) branch830 .nil)) (Tr.node (0)
    (Tr.node (5681818181818181818181818181) branch923 .nil) (Tr.node (0) branch646 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `27437255555522751674812007523`. -/
def branch1292 : Tr ℤ :=
  (Tr.node (27437255555522751674812007523) (Tr.node (-35290893620240595337565549593) (Tr.node
    (-24050082107966233602905928887) (Tr.node (22486772486772486772486772489) branch1270
    branch1272) (Tr.node (0) branch1274 branch1275)) (Tr.node (0) (Tr.node
    (-21699213311055416318574213315) branch1277 branch1279) (Tr.node (0) branch1281 branch1185)))
    (Tr.node (0) (Tr.node (-26884046145048508642503116361) (Tr.node
    (-18353174603174603174603174606) branch1283 branch1285) (Tr.node (0) branch1286 branch1188))
    (Tr.node (0) (Tr.node (0) branch1287 branch1191) (Tr.node (0) branch1289 branch1291))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-635090160098713146789569869605187563087015691938800861676`. -/
def branch1293 : Tr ℤ :=
  (Tr.node (-635090160098713146789569869605187563087015691938800861676) (Tr.node
    (238723460215507453004221486584510615913797018798311405328) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1294 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-160141002870435827531686300147334070693310292412550126032) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch1295 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) branch649 branch1105) (Tr.node
    (0) branch1293 branch833)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) branch472 branch11) (Tr.node (0)
    branch1197 branch744))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) branch558 branch1012) (Tr.node
    (0) branch1294 branch834)) (Tr.node (0) (Tr.node
    (-2752845016995371534470705548375000000000000000000000000000) branch13 branch929) (Tr.node
    (0) branch1106 branch650))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1015758731438617023129226243322334430271383610098574437632`. -/
def branch1296 : Tr ℤ :=
  (Tr.node (1015758731438617023129226243322334430271383610098574437632) (Tr.node
    (-139390630837299910718366776100849543586609483115577177088) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1297 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) branch560 branch11) (Tr.node (0)
    branch1296 branch836)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) branch474 branch11) (Tr.node (0)
    branch1199 branch11))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) branch561 branch1014) (Tr.node
    (0) branch1200 branch746)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch393 branch931) (Tr.node
    (0) branch1108 branch652))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1088113652010143608433762282602016543326620469253008329546`. -/
def branch1298 : Tr ℤ :=
  (Tr.node (1088113652010143608433762282602016543326620469253008329546) (Tr.node
    (-127897349150804989327783619264954776174389120474567513920) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1299 : Tr ℤ :=
  (Tr.node (0) (Tr.node (280392081115375987312864578648285517920437000664052849612) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch1300 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) branch654 branch1110) (Tr.node
    (0) branch1298 branch11)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) branch476 branch933) (Tr.node
    (0) branch1202 branch748))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) branch563 branch11) (Tr.node
    (0) branch1299 branch749)) (Tr.node (0) (Tr.node (0) branch477 branch934) (Tr.node (0)
    branch1111 branch655))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-655231820145678352628612327467810151318765498070472100580`. -/
def branch1301 : Tr ℤ :=
  (Tr.node (-655231820145678352628612327467810151318765498070472100580) (Tr.node
    (-391029924248303511756359029996963070703307974698152442864) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1302 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) branch13 branch1017) (Tr.node
    (0) branch1301 branch839)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) branch479 branch936) (Tr.node
    (0) branch1204 branch11))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) branch565
    branch1018) (Tr.node (0) branch1205 branch751)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch398 branch840) (Tr.node
    (0) branch1113 branch657))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1303 : Tr ℤ :=
  (Tr.node (0) (Tr.node (234111816998000552615570417573790045662401227278319089348) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-695992225094551658221962547769481237260659776706539377400`. -/
def branch1304 : Tr ℤ :=
  (Tr.node (-695992225094551658221962547769481237260659776706539377400) (Tr.node
    (-418432917787818380356575596940482198023484385561941066556) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch1305 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) branch659
    branch1115) (Tr.node (0) branch1303 branch842)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) branch481 branch938) (Tr.node
    (0) branch1207 branch753))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) branch567 branch1020) (Tr.node
    (0) branch1304 branch843)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) branch482 branch11) (Tr.node (0)
    branch1116 branch660))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-586981409423686771219995098000942765278075762102705505924`. -/
def branch1306 : Tr ℤ :=
  (Tr.node (-586981409423686771219995098000942765278075762102705505924) (Tr.node
    (236247242729606046906298292574700441163263032494992273182) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1307 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) branch13
    branch1022) (Tr.node (0) branch1306 branch845)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) branch484 branch940) (Tr.node
    (0) branch1209 branch755))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) branch569 branch1023) (Tr.node
    (0) branch1210 branch756)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch402 branch11) (Tr.node (0)
    branch1118 branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1082829372241006940772128074983330499123943976843215382144`. -/
def branch1308 : Tr ℤ :=
  (Tr.node (1082829372241006940772128074983330499123943976843215382144) (Tr.node (0) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1309 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) branch571 branch1120) (Tr.node (0) branch1308 branch847)) (Tr.node (0) (Tr.node
    (-2295591808169901093544801169377044081918300989064551988306) branch486 branch942) (Tr.node
    (0) branch1212 branch758))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) branch572 branch11) (Tr.node
    (0) branch11 branch11)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) branch487 branch943) (Tr.node
    (0) branch1121 branch663))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1146181484642097595555904365041610962457264384711055301564`. -/
def branch1310 : Tr ℤ :=
  (Tr.node (1146181484642097595555904365041610962457264384711055301564) (Tr.node
    (-148735676521655870654513483976792212380030172271048779380) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-574848680784980708850158496318057952468267531607827854682`. -/
def branch1311 : Tr ℤ :=
  (Tr.node (-574848680784980708850158496318057952468267531607827854682) (Tr.node
    (-131819901234422106209041021075706898765446678267984786780) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1312 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) branch574
    branch11) (Tr.node (0) branch1310 branch849)) (Tr.node (0) (Tr.node (0) branch489 branch945)
    (Tr.node (0) branch1214 branch665))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) branch13 branch1026) (Tr.node
    (0) branch1215 branch11)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch1311 branch850) (Tr.node
    (0) branch1123 branch666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1313 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11
    branch11)) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11 branch11)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11 branch11))
    (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11 branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1314 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11
    branch11)) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11 branch11)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11 branch11))
    (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1315 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch1295 branch1297)
    (Tr.node (0) branch1300 branch1302)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch1305 branch1307)
    (Tr.node (0) branch1309 branch1312))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch1313
    branch1313) (Tr.node (0) branch1313 branch1314)) (Tr.node (0) (Tr.node (0) branch1313
    branch1313) (Tr.node (0) branch1313 branch1314))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719823818312398684546233357799827293913273220573645752041932`. -/
def branch1316 : Tr ℤ :=
  (Tr.node (719823818312398684546233357799827293913273220573645752041932) (Tr.node
    (720389621911889806655057696629846887233530762571829147696993) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719952515127220710251555498352417381852505330568445769367149`. -/
def branch1317 : Tr ℤ :=
  (Tr.node (719952515127220710251555498352417381852505330568445769367149) (Tr.node
    (719660033327716001166919111463274226612341982514039030718843) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch1318 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) branch671 branch1128) (Tr.node
    (0) branch1316 branch855)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch494 branch1031) (Tr.node
    (0) branch1219 branch763))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch578 branch1032) (Tr.node
    (0) branch1317 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch495 branch949) (Tr.node
    (0) branch1129 branch672))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `723276395888409460879397167782697617217559508457508391587518`. -/
def branch1319 : Tr ℤ :=
  (Tr.node (723276395888409460879397167782697617217559508457508391587518) (Tr.node
    (722028260019601065402626581514751738465010200871471382142628) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1320 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch580 branch1034) (Tr.node
    (0) branch1319 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch497 branch951) (Tr.node
    (0) branch1221 branch765))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch581 branch1035) (Tr.node
    (0) branch1222 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch415 branch952) (Tr.node
    (0) branch1131 branch674))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719290766695716877457005309452852787440514367958983262009124`. -/
def branch1321 : Tr ℤ :=
  (Tr.node (719290766695716877457005309452852787440514367958983262009124) (Tr.node
    (722414501734653819940947329091264489165307815149798020588894) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `718761183018278500127350938589285761077348949026376885922885`. -/
def branch1322 : Tr ℤ :=
  (Tr.node (718761183018278500127350938589285761077348949026376885922885) (Tr.node
    (719424090399225606300844068215470540247836933787444202982040) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch1323 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) branch676 branch1133) (Tr.node
    (0) branch1321 branch860)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) branch499 branch954) (Tr.node
    (0) branch1224 branch768))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) branch583 branch1037) (Tr.node
    (0) branch1322 branch769)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) branch500 branch955) (Tr.node
    (0) branch1134 branch677))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `721513201667628216934139151007384069523971250911365998889370`. -/
def branch1324 : Tr ℤ :=
  (Tr.node (721513201667628216934139151007384069523971250911365998889370) (Tr.node
    (719812959475850016859487551565075855656943027447857284348682) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1325 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) branch585 branch1039) (Tr.node
    (0) branch1324 branch862)) (Tr.node (0) (Tr.node
    (728534927587637588744262877996533512693957752664803257011241) branch502 branch957) (Tr.node
    (0) branch1226 branch679))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) branch586 branch1040) (Tr.node
    (0) branch1227 branch771)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) branch420 branch863) (Tr.node
    (0) branch1136 branch680))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `715223306378256559996687849135401067863794791239406542432404`. -/
def branch1326 : Tr ℤ :=
  (Tr.node (715223306378256559996687849135401067863794791239406542432404) (Tr.node
    (721627697437208851510808995454749387248519140448926350628895) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `723845537613993197024042270839204141111764589827705028626409`. -/
def branch1327 : Tr ℤ :=
  (Tr.node (723845537613993197024042270839204141111764589827705028626409) (Tr.node
    (717499988715737249059415994979198822864009770764688239777590) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch1328 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) branch682 branch1138) (Tr.node
    (0) branch1326 branch865)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) branch504 branch959) (Tr.node
    (0) branch1229 branch773))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) branch588 branch1042) (Tr.node
    (0) branch1327 branch866)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) branch505 branch960) (Tr.node
    (0) branch1139 branch683))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `726451082136657568836952305080653844990737374044290917692838`. -/
def branch1329 : Tr ℤ :=
  (Tr.node (726451082136657568836952305080653844990737374044290917692838) (Tr.node
    (719889746322420142078720802504975594842309794409256663192154) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1330 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) branch590 branch1044) (Tr.node
    (0) branch1329 branch868)) (Tr.node (0) (Tr.node
    (721731954950920116609129998128224027051346377209828185241702) branch507 branch962) (Tr.node
    (0) branch1231 branch775))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) branch591 branch1045) (Tr.node
    (0) branch1232 branch776)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) branch425 branch869) (Tr.node
    (0) branch1141 branch685))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720835777000360102266645847597455203175149437216125862428128`. -/
def branch1331 : Tr ℤ :=
  (Tr.node (720835777000360102266645847597455203175149437216125862428128) (Tr.node
    (720285062740689500776776241378701001503558953705938502324033) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch1332 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) branch593 branch1143) (Tr.node
    (0) branch1331 branch871)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) branch509 branch964) (Tr.node
    (0) branch1234 branch778))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) branch594 branch1047) (Tr.node
    (0) branch1235 branch779)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) branch510 branch965) (Tr.node
    (0) branch1144 branch687))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `716581841309002945566097372273399365708809569482062169313973`. -/
def branch1333 : Tr ℤ :=
  (Tr.node (716581841309002945566097372273399365708809569482062169313973) (Tr.node
    (721820766473365245989105244630567642252155947722830337597661) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724430316781872771194896152671384883629198735425457613306420`. -/
def branch1334 : Tr ℤ :=
  (Tr.node (724430316781872771194896152671384883629198735425457613306420) (Tr.node
    (722484973502860284326131506388281202606480237942558935738720) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1335 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) branch596 branch1049) (Tr.node
    (0) branch1333 branch873)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch512 branch967) (Tr.node
    (0) branch1237 branch689))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) branch513 branch1050) (Tr.node
    (0) branch1238 branch781)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch1334 branch874) (Tr.node
    (0) branch1146 branch690))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch1336 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch580 branch1034) (Tr.node
    (0) branch1319 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch497 branch951) (Tr.node
    (0) branch1221 branch765))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch581 branch1035) (Tr.node
    (0) branch1222 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch415 branch952) (Tr.node
    (0) branch1131 branch674))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1337 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch578 branch1032) (Tr.node
    (0) branch1317 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch495 branch949) (Tr.node
    (0) branch1129 branch672))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch494 branch1031) (Tr.node
    (0) branch1219 branch763)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) branch1316 branch855) (Tr.node
    (0) branch1149 branch694))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1338 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch1318 branch1320)
    (Tr.node (0) branch1323 branch1325)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1328 branch1330)
    (Tr.node (0) branch1332 branch1335))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1328 branch1330)
    (Tr.node (0) branch1332 branch1335)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch1323 branch1325)
    (Tr.node (0) branch1336 branch1337))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `533774137122242177786298348108684750544011650534089599243988`. -/
def branch1339 : Tr ℤ :=
  (Tr.node (533774137122242177786298348108684750544011650534089599243988) (Tr.node
    (477097741123795471264415829378449074577199172755872333559180) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `502183515120261747717696474838133388244680670866040772561542`. -/
def branch1340 : Tr ℤ :=
  (Tr.node (502183515120261747717696474838133388244680670866040772561542) (Tr.node
    (782706316429933255682285467042096126553761854272443971211778) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch1341 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) branch697 branch1152) (Tr.node
    (0) branch1339 branch880)) (Tr.node (0) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch519 branch1055)
    (Tr.node (0) branch1244 branch786))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch601 branch1056)
    (Tr.node (0) branch1340 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch520 branch972) (Tr.node
    (0) branch1153 branch698))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-96709504714026416012284364294779414228229477367655538176902`. -/
def branch1342 : Tr ℤ :=
  (Tr.node (-96709504714026416012284364294779414228229477367655538176902) (Tr.node
    (-251858456730635140940181356934938750938820360564703917866734) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1343 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch603 branch1058) (Tr.node
    (0) branch1342 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch522 branch974) (Tr.node
    (0) branch1246 branch788))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch604 branch1059) (Tr.node
    (0) branch1247 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch438 branch975) (Tr.node
    (0) branch1155 branch700))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `643721916543387966749490503015718925994391653373778634663872`. -/
def branch1344 : Tr ℤ :=
  (Tr.node (643721916543387966749490503015718925994391653373778634663872) (Tr.node
    (-426449931056828530667973213602188785093565980194470509200174) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `700497924993719125660111768886330263828216159125439089900922`. -/
def branch1345 : Tr ℤ :=
  (Tr.node (700497924993719125660111768886330263828216159125439089900922) (Tr.node
    (888245921976270157443485253318028384423092181480326652183028) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch1346 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) branch702 branch1157)
    (Tr.node (0) branch1344 branch885)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) branch524 branch977) (Tr.node
    (0) branch1249 branch791))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) branch606 branch1061) (Tr.node
    (0) branch1345 branch792)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) branch525 branch978) (Tr.node
    (0) branch1158 branch703))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `216079276750882522164306397441060262764889407310552487977446`. -/
def branch1347 : Tr ℤ :=
  (Tr.node (216079276750882522164306397441060262764889407310552487977446) (Tr.node
    (720504908282934919059386289092974323431935238479086255989144) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1348 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) branch608 branch1063)
    (Tr.node (0) branch1347 branch887)) (Tr.node (0) (Tr.node
    (-192708189477219846866290616355736666872308910674907894395364) branch527 branch980) (Tr.node
    (0) branch1251 branch705))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) branch609 branch1064)
    (Tr.node (0) branch1252 branch794)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) branch443 branch888) (Tr.node
    (0) branch1160 branch706))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1412471916543387966749490503014093925994391653373778634663872`. -/
def branch1349 : Tr ℤ :=
  (Tr.node (1412471916543387966749490503014093925994391653373778634663872) (Tr.node
    (-76322018693817579256414745352968432122605738306577377000800) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-179095420064923437467488710349549482125689699504329597808878`. -/
def branch1350 : Tr ℤ :=
  (Tr.node (-179095420064923437467488710349549482125689699504329597808878) (Tr.node
    (1713685544192775414016128671678595142084945118242634866891986) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch1351 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) branch708 branch1162)
    (Tr.node (0) branch1349 branch890)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) branch529 branch982) (Tr.node
    (0) branch1254 branch796))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) branch611 branch1066)
    (Tr.node (0) branch1350 branch891)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) branch530 branch983) (Tr.node
    (0) branch1163 branch709))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-677677088143430172244874489820769096719778879748857815450310`. -/
def branch1352 : Tr ℤ :=
  (Tr.node (-677677088143430172244874489820769096719778879748857815450310) (Tr.node
    (686949056331790198254455628356788299426658076347557701391634) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1353 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) branch613 branch1068) (Tr.node
    (0) branch1352 branch893)) (Tr.node (0) (Tr.node
    (385544484643765284620004172450569612749658002997973206015376) branch532 branch985) (Tr.node
    (0) branch1256 branch798))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) branch614 branch1069) (Tr.node
    (0) branch1257 branch799)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) branch448 branch894) (Tr.node
    (0) branch1165 branch711))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `354804989575104927346709869975067183617633702288112356310160`. -/
def branch1354 : Tr ℤ :=
  (Tr.node (354804989575104927346709869975067183617633702288112356310160) (Tr.node
    (516891543269364859059818643063436249061179639435296082133266) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch1355 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) branch616 branch1167) (Tr.node
    (0) branch1354 branch896)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) branch534 branch987) (Tr.node
    (0) branch1259 branch801))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) branch617 branch1071) (Tr.node
    (0) branch1260 branch802)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) branch535 branch988) (Tr.node
    (0) branch1168 branch713))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1098792780944806097043784790824322245678830383155937981973626`. -/
def branch1356 : Tr ℤ :=
  (Tr.node (1098792780944806097043784790824322245678830383155937981973626) (Tr.node
    (-152891135636189752324310194395952845485685081134191907316682) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-355280067486256545405621062101930064629612715865599624802386`. -/
def branch1357 : Tr ℤ :=
  (Tr.node (-355280067486256545405621062101930064629612715865599624802386) (Tr.node
    (-463715123221949003047724752158558527877115268701802497176600) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1358 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) branch619 branch1073)
    (Tr.node (0) branch1356 branch898)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) branch537 branch990) (Tr.node
    (0) branch1262 branch715))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) branch538 branch1074) (Tr.node
    (0) branch1263 branch804)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch1357 branch899)
    (Tr.node (0) branch1170 branch716))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch1359 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch603 branch1058) (Tr.node
    (0) branch1342 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch522 branch974) (Tr.node
    (0) branch1246 branch788))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch604 branch1059) (Tr.node
    (0) branch1247 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch438 branch975) (Tr.node
    (0) branch1155 branch700))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1360 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch601 branch1056)
    (Tr.node (0) branch1340 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch520 branch972) (Tr.node
    (0) branch1153 branch698))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch519 branch1055)
    (Tr.node (0) branch1244 branch786)) (Tr.node (0) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) branch1339 branch880) (Tr.node
    (0) branch1173 branch720))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1361 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch1341 branch1343)
    (Tr.node (0) branch1346 branch1348)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1351 branch1353)
    (Tr.node (0) branch1355 branch1358))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1351 branch1353)
    (Tr.node (0) branch1355 branch1358)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch1346 branch1348)
    (Tr.node (0) branch1359 branch1360))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-10788690476190476190476190477`. -/
def branch1362 : Tr ℤ :=
  (Tr.node (-10788690476190476190476190477) (Tr.node (0) (Tr.node (-5859375000000000000000000000)
    (Tr.node (-2314814814814814814814814814) .nil .nil) (Tr.node (0) branch1079 .nil)) (Tr.node
    (0) (Tr.node (-5208333333333333333333333333) branch1269 .nil) (Tr.node (0) branch631 .nil)))
    (Tr.node (0) (Tr.node (6250000000000000000000000000) (Tr.node (-4464285714285714285714285714)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (4629629629629629629629629629) branch1176 .nil)
    (Tr.node (0) branch723 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2155172413793103448275862068`. -/
def branch1363 : Tr ℤ :=
  (Tr.node (-2155172413793103448275862068) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1364 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-9548611111111111111111111112) (Tr.node (6578947368421052631578947368)
    (Tr.node (-4166666666666666666666666666) .nil .nil) (Tr.node (0) branch995 .nil)) (Tr.node
    (0) (Tr.node (0) branch1271 .nil) (Tr.node (0) branch810 .nil))) (Tr.node (0) (Tr.node
    (-7291666666666666666666666667) (Tr.node (0) branch1363 .nil) (Tr.node (0) branch810 .nil))
    (Tr.node (0) (Tr.node (4464285714285714285714285714) branch1081 .nil) (Tr.node (0) branch625
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1582278481012658227848101265`. -/
def branch1365 : Tr ℤ :=
  (Tr.node (1582278481012658227848101265) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-9986772486772486772486772489`. -/
def branch1366 : Tr ℤ :=
  (Tr.node (-9986772486772486772486772489) (Tr.node (8680555555555555555555555555) (Tr.node
    (5208333333333333333333333333) (Tr.node (3571428571428571428571428571) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (4032258064516129032258064516) branch1273 .nil) (Tr.node (0) branch812
    .nil))) (Tr.node (0) (Tr.node (6944444444444444444444444445) (Tr.node
    (3787878787878787878787878787) branch1365 .nil) .nil) (Tr.node (0) (Tr.node
    (-4934210526315789473684210526) branch914 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1367 : Tr ℤ :=
  (Tr.node (0) (Tr.node (11160714285714285714285714286) (Tr.node (-7211538461538461538461538462)
    (Tr.node (-2604166666666666666666666666) .nil .nil) (Tr.node (0) branch998 .nil)) (Tr.node
    (0) (Tr.node (-5952380952380952380952380952) .nil .nil) (Tr.node (0) branch631 .nil)))
    (Tr.node (0) (Tr.node (-8101851851851851851851851852) (Tr.node
    (-5000000000000000000000000000) branch1284 .nil) (Tr.node (0) branch908 .nil)) (Tr.node (0)
    (Tr.node (0) branch830 .nil) (Tr.node (0) branch628 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1368 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7638888888888888888888888890) (Tr.node (5952380952380952380952380952)
    (Tr.node (-3968253968253968253968253968) .nil .nil) (Tr.node (0) branch1085 .nil)) (Tr.node
    (0) (Tr.node (4629629629629629629629629629) branch1276 .nil) .nil)) (Tr.node (0) (Tr.node
    (5208333333333333333333333333) (Tr.node (3378378378378378378378378378) .nil .nil) (Tr.node
    (0) branch910 .nil)) (Tr.node (0) (Tr.node (3906250000000000000000000000) branch1179 .nil)
    (Tr.node (0) branch727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1369 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-8522727272727272727272727276) (Tr.node (-6944444444444444444444444445)
    (Tr.node (3472222222222222222222222222) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch1278
    .nil) (Tr.node (0) branch723 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) .nil .nil) (Tr.node (0) branch912 .nil)) (Tr.node (0) (Tr.node
    (-5357142857142857142857142857) branch1087 .nil) (Tr.node (0) branch631 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2136752136752136752136752136`. -/
def branch1370 : Tr ℤ :=
  (Tr.node (-2136752136752136752136752136) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-13963293650793650793650793653`. -/
def branch1371 : Tr ℤ :=
  (Tr.node (-13963293650793650793650793653) (Tr.node (9837962962962962962962962963) (Tr.node
    (5208333333333333333333333333) .nil (Tr.node (0) branch830 .nil)) (Tr.node (0) (Tr.node
    (-5555555555555555555555555555) branch1280 .nil) (Tr.node (0) branch816 .nil))) (Tr.node (0)
    (Tr.node (-6944444444444444444444444444) (Tr.node (-4716981132075471698113207547) branch1370
    .nil) (Tr.node (0) branch914 .nil)) (Tr.node (0) (Tr.node (0) branch1182 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1372 : Tr ℤ :=
  (Tr.node (0) (Tr.node (12400793650793650793650793651) (Tr.node (0) (Tr.node
    (-4385964912280701754385964912) .nil .nil) (Tr.node (0) branch830 .nil)) (Tr.node (0)
    (Tr.node (-6097560975609756097560975609) branch1184 .nil) (Tr.node (0) branch731 .nil)))
    (Tr.node (0) (Tr.node (-6740196078431372549019607845) (Tr.node
    (-2976190476190476190476190476) branch1176 .nil) (Tr.node (0) branch631 .nil)) (Tr.node (0)
    (Tr.node (-5681818181818181818181818182) .nil .nil) (Tr.node (0) branch634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-11507936507936507936507936510`. -/
def branch1373 : Tr ℤ :=
  (Tr.node (-11507936507936507936507936510) (Tr.node (-7392473118279569892473118280) (Tr.node (0)
    (Tr.node (3472222222222222222222222222) .nil .nil) (Tr.node (0) branch1091 .nil)) (Tr.node
    (0) (Tr.node (0) branch1282 .nil) (Tr.node (0) branch819 .nil))) (Tr.node (0) (Tr.node
    (6510416666666666666666666667) (Tr.node (3968253968253968253968253968) .nil .nil) (Tr.node
    (0) branch917 .nil)) (Tr.node (0) (Tr.node (-4746835443037974683544303798) branch1087 .nil)
    (Tr.node (0) branch733 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2164502164502164502164502164`. -/
def branch1374 : Tr ℤ :=
  (Tr.node (-2164502164502164502164502164) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1375 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-6818181818181818181818181818) (Tr.node
    (3125000000000000000000000000) .nil .nil) (Tr.node (0) branch1002 .nil)) (Tr.node (0)
    (Tr.node (-5747126436781609195402298850) branch1284 .nil) (Tr.node (0) branch821 .nil)))
    (Tr.node (0) (Tr.node (6076388888888888888888888889) (Tr.node (3968253968253968253968253968)
    branch1374 .nil) .nil) (Tr.node (0) (Tr.node (5208333333333333333333333333) branch1093 .nil)
    (Tr.node (0) branch637 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1838235294117647058823529411`. -/
def branch1376 : Tr ℤ :=
  (Tr.node (1838235294117647058823529411) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `17906746031746031746031746033`. -/
def branch1377 : Tr ℤ :=
  (Tr.node (17906746031746031746031746033) (Tr.node (-8487654320987654320987654322) (Tr.node (0)
    .nil (Tr.node (0) branch1004 .nil)) (Tr.node (0) (Tr.node (-5494505494505494505494505494)
    branch1087 .nil) (Tr.node (0) branch823 .nil))) (Tr.node (0) (Tr.node
    (6944444444444444444444444445) (Tr.node (3472222222222222222222222222) branch1376 .nil)
    (Tr.node (0) branch920 .nil)) (Tr.node (0) (Tr.node (-5000000000000000000000000000) .nil
    .nil) (Tr.node (0) branch735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1644736842105263157894736842`. -/
def branch1378 : Tr ℤ :=
  (Tr.node (1644736842105263157894736842) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1379 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-9868421052631578947368421053) (Tr.node (-7352941176470588235294117647)
    (Tr.node (-4347826086956521739130434782) .nil .nil) (Tr.node (0) branch923 .nil)) (Tr.node
    (0) (Tr.node (-3472222222222222222222222222) branch1187 .nil) (Tr.node (0) branch737 .nil)))
    (Tr.node (0) (Tr.node (8680555555555555555555555555) (Tr.node (-5050505050505050505050505050)
    branch1378 .nil) .nil) (Tr.node (0) (Tr.node (4687500000000000000000000000) branch1096 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1380 : Tr ℤ :=
  (Tr.node (0) (Tr.node (8854166666666666666666666667) (Tr.node (0) (Tr.node
    (2976190476190476190476190476) .nil .nil) (Tr.node (0) branch1098 .nil)) (Tr.node (0)
    (Tr.node (4385964912280701754385964912) .nil .nil) (Tr.node (0) branch826 .nil))) (Tr.node
    (0) (Tr.node (-6481481481481481481481481483) (Tr.node (3906250000000000000000000000)
    branch1100 .nil) (Tr.node (0) branch923 .nil)) (Tr.node (0) (Tr.node (0) branch1189 .nil)
    (Tr.node (0) branch739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2183406113537117903930131004`. -/
def branch1381 : Tr ℤ :=
  (Tr.node (-2183406113537117903930131004) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1382 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-8928571428571428571428571429) (Tr.node (-5208333333333333333333333333)
    (Tr.node (-4273504273504273504273504273) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-7882882882882882882882882883) (Tr.node (3676470588235294117647058823) branch1381 .nil)
    (Tr.node (0) branch920 .nil)) (Tr.node (0) (Tr.node (-5434782608695652173913043478)
    branch1100 .nil) (Tr.node (0) branch642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333333`. -/
def branch1383 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333333) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-15823412698412698412698412701`. -/
def branch1384 : Tr ℤ :=
  (Tr.node (-15823412698412698412698412701) (Tr.node (0) (Tr.node (-6578947368421052631578947368)
    (Tr.node (-4132231404958677685950413223) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) branch1288 .nil) (Tr.node (0) branch828 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (4166666666666666666666666666) branch1383 .nil) (Tr.node (0) branch926
    .nil)) (Tr.node (0) (Tr.node (4166666666666666666666666667) branch1192 .nil) (Tr.node (0)
    branch644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1385 : Tr ℤ :=
  (Tr.node (0) (Tr.node (13268849206349206349206349207) (Tr.node (-7653061224489795918367346939)
    .nil (Tr.node (0) branch1009 .nil)) (Tr.node (0) (Tr.node (5208333333333333333333333333)
    branch1194 .nil) .nil)) (Tr.node (0) (Tr.node (7440476190476190476190476190) (Tr.node
    (-5154639175257731958762886597) branch1290 .nil) (Tr.node (0) branch830 .nil)) (Tr.node (0)
    (Tr.node (5681818181818181818181818181) branch923 .nil) (Tr.node (0) branch646 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `24950561150811604150677765475`. -/
def branch1386 : Tr ℤ :=
  (Tr.node (24950561150811604150677765475) (Tr.node (-33365961630456007285156044819) (Tr.node
    (-23699942051943824639320494714) (Tr.node (21184689153439153439153439156) branch1362
    branch1364) (Tr.node (0) branch1366 branch1367)) (Tr.node (0) (Tr.node
    (-17821146932989038252196146938) branch1368 branch1369) (Tr.node (0) branch1371 branch1372)))
    (Tr.node (0) (Tr.node (-29674224716477080071074544932) (Tr.node
    (-19841269841269841269841269844) branch1373 branch1375) (Tr.node (0) branch1377 branch1379))
    (Tr.node (0) (Tr.node (0) branch1380 branch1382) (Tr.node (0) branch1384 branch1385))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1387 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-108750499420777924389474754015934948673284593321791172248) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch1388 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) branch649 branch1105) (Tr.node
    (0) branch1293 branch833)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) branch472 branch11) (Tr.node (0)
    branch1197 branch744))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) branch558 branch1012) (Tr.node
    (0) branch1294 branch834)) (Tr.node (0) (Tr.node
    (-2752845016995371534470705548375000000000000000000000000000) branch1387 branch929) (Tr.node
    (0) branch1106 branch650))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `876760287559962656177299427645076461770937148615351381224`. -/
def branch1389 : Tr ℤ :=
  (Tr.node (876760287559962656177299427645076461770937148615351381224) (Tr.node
    (198581320605629273442507202314459232272414549961794988920) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-425789873341898701041757920300000000000000000000000000000`. -/
def branch1390 : Tr ℤ :=
  (Tr.node (-425789873341898701041757920300000000000000000000000000000) (Tr.node
    (-386509854544146527585095178817525274071079384139315813316) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1391 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) branch560 branch11) (Tr.node (0)
    branch1296 branch836)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) branch1389 branch11) (Tr.node
    (0) branch1199 branch11))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) branch561 branch1014) (Tr.node
    (0) branch1200 branch746)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch1390 branch931) (Tr.node
    (0) branch1108 branch652))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `859590647932718524373989443998320442026130119864707776856`. -/
def branch1392 : Tr ℤ :=
  (Tr.node (859590647932718524373989443998320442026130119864707776856) (Tr.node (0) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `842307387448781130419952328423564151341528352466140960764`. -/
def branch1393 : Tr ℤ :=
  (Tr.node (842307387448781130419952328423564151341528352466140960764) (Tr.node (0) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch1394 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) branch654 branch1110) (Tr.node
    (0) branch1298 branch11)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) branch1392 branch933) (Tr.node
    (0) branch1202 branch748))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) branch563 branch11) (Tr.node
    (0) branch1299 branch749)) (Tr.node (0) (Tr.node (0) branch1393 branch934) (Tr.node (0)
    branch1111 branch655))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-505255143622759111406834322179924022376750483310108681382`. -/
def branch1395 : Tr ℤ :=
  (Tr.node (-505255143622759111406834322179924022376750483310108681382) (Tr.node
    (-93046410762795049900636527924512620676453407392240899424) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1460583828706775121739205842025570254010385439827738445152`. -/
def branch1396 : Tr ℤ :=
  (Tr.node (-1460583828706775121739205842025570254010385439827738445152) (Tr.node
    (238290346346335637665868727171257354341771027125892337968) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1397 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) branch13 branch1017) (Tr.node
    (0) branch1301 branch839)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) branch1395 branch936) (Tr.node
    (0) branch1204 branch11))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) branch565
    branch1018) (Tr.node (0) branch1205 branch751)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch1396 branch840) (Tr.node
    (0) branch1113 branch657))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `901763004069761627880472471735937961390328906609300555456`. -/
def branch1398 : Tr ℤ :=
  (Tr.node (901763004069761627880472471735937961390328906609300555456) (Tr.node
    (-118591420043820965197067727708417526480569466810211023096) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch1399 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) branch659
    branch1115) (Tr.node (0) branch1303 branch842)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) branch481 branch938) (Tr.node
    (0) branch1207 branch753))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) branch567 branch1020) (Tr.node
    (0) branch1304 branch843)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) branch1398 branch11) (Tr.node
    (0) branch1116 branch660))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `832643489455131452110680099349488594452649364842694251416`. -/
def branch1400 : Tr ℤ :=
  (Tr.node (832643489455131452110680099349488594452649364842694251416) (Tr.node
    (197620281986589692024262341046466433281813982235553924914) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-481105983683787076860871687628657078399298059990680508000`. -/
def branch1401 : Tr ℤ :=
  (Tr.node (-481105983683787076860871687628657078399298059990680508000) (Tr.node
    (234510603711550604509673129813938689783513392890328288112) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1402 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) branch13
    branch1022) (Tr.node (0) branch1306 branch845)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) branch1400 branch940) (Tr.node
    (0) branch1209 branch755))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) branch569 branch1023) (Tr.node
    (0) branch1210 branch756)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch1401 branch11) (Tr.node
    (0) branch1118 branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `863591009601735399969908716757812500000000000000000000000`. -/
def branch1403 : Tr ℤ :=
  (Tr.node (863591009601735399969908716757812500000000000000000000000) (Tr.node
    (201471116479042837384623405513706689862758389020863154452) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `831860660118230785268006624637565006119445355156701163682`. -/
def branch1404 : Tr ℤ :=
  (Tr.node (831860660118230785268006624637565006119445355156701163682) (Tr.node
    (-129161677483230396788003389109305204995044367575423290888) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1405 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) branch571 branch1120) (Tr.node (0) branch1308 branch847)) (Tr.node (0) (Tr.node
    (-2295591808169901093544801169377044081918300989064551988306) branch1403 branch942) (Tr.node
    (0) branch1212 branch758))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) branch572 branch11) (Tr.node
    (0) branch11 branch11)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) branch1404 branch943) (Tr.node
    (0) branch1121 branch663))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `861597510905571253876742451870477731588441932713054541012`. -/
def branch1406 : Tr ℤ :=
  (Tr.node (861597510905571253876742451870477731588441932713054541012) (Tr.node
    (-338769412958514106485565802494004196949287055406361821206) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1407 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) branch574
    branch11) (Tr.node (0) branch1310 branch849)) (Tr.node (0) (Tr.node (0) branch1406 branch945)
    (Tr.node (0) branch1214 branch665))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) branch13 branch1026) (Tr.node
    (0) branch1215 branch11)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch1311 branch850) (Tr.node
    (0) branch1123 branch666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1408 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11
    branch11)) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch11)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11 branch11))
    (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1409 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch1388 branch1391)
    (Tr.node (0) branch1394 branch1397)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch1399 branch1402)
    (Tr.node (0) branch1405 branch1407))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch1314
    branch1408) (Tr.node (0) branch1408 branch1408)) (Tr.node (0) (Tr.node (0) branch1314
    branch1408) (Tr.node (0) branch1408 branch1408))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719600711885943228277981458113708670933037313931500197864261`. -/
def branch1410 : Tr ℤ :=
  (Tr.node (719600711885943228277981458113708670933037313931500197864261) (Tr.node
    (723861849165375256549135457119774038478382408414195128367495) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch1411 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) branch671 branch1128) (Tr.node
    (0) branch1316 branch855)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch494 branch1031) (Tr.node
    (0) branch1219 branch763))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch578 branch1032) (Tr.node
    (0) branch1317 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch949) (Tr.node
    (0) branch1129 branch672))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `718266927079130689407260488941175732893192770954611304080862`. -/
def branch1412 : Tr ℤ :=
  (Tr.node (718266927079130689407260488941175732893192770954611304080862) (Tr.node
    (722565687848350787903306124551236499991615248431511646628623) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `729237402669605885620724713524380591051708323529505592633068`. -/
def branch1413 : Tr ℤ :=
  (Tr.node (729237402669605885620724713524380591051708323529505592633068) (Tr.node
    (719209754820106813227646807442433596219520264110749017534007) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1414 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch580 branch1034) (Tr.node
    (0) branch1319 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch951) (Tr.node
    (0) branch1221 branch765))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch581 branch1035) (Tr.node
    (0) branch1222 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch952) (Tr.node
    (0) branch1131 branch674))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `714841684150220451671768083925569265161328337830027156602454`. -/
def branch1415 : Tr ℤ :=
  (Tr.node (714841684150220451671768083925569265161328337830027156602454) (Tr.node
    (721418933504055069847134323826147418984037057171582929525026) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724849771744799294734629818734128795893876047888812633960248`. -/
def branch1416 : Tr ℤ :=
  (Tr.node (724849771744799294734629818734128795893876047888812633960248) (Tr.node
    (719760166474053837626003850025264923470414304855665473820759) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch1417 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) branch676 branch1133) (Tr.node
    (0) branch1321 branch860)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) branch1415 branch954) (Tr.node
    (0) branch1224 branch768))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) branch583 branch1037) (Tr.node
    (0) branch1322 branch769)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) branch1416 branch955) (Tr.node
    (0) branch1134 branch677))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `722827134271597403266745616877881289869225681596791133121483`. -/
def branch1418 : Tr ℤ :=
  (Tr.node (722827134271597403266745616877881289869225681596791133121483) (Tr.node
    (724133711614763196074785506050891538419445645990087667098130) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720043030766511172449567322215542674143422929091473162664830`. -/
def branch1419 : Tr ℤ :=
  (Tr.node (720043030766511172449567322215542674143422929091473162664830) (Tr.node
    (722220746028240238571962104681259141474728903401061196001744) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1420 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) branch585 branch1039) (Tr.node
    (0) branch1324 branch862)) (Tr.node (0) (Tr.node
    (728534927587637588744262877996533512693957752664803257011241) branch1418 branch957) (Tr.node
    (0) branch1226 branch679))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) branch586 branch1040) (Tr.node
    (0) branch1227 branch771)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) branch1419 branch863) (Tr.node
    (0) branch1136 branch680))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `722647350556293152801827709800788891180441490343907938530775`. -/
def branch1421 : Tr ℤ :=
  (Tr.node (722647350556293152801827709800788891180441490343907938530775) (Tr.node
    (721810772450973140305058409195604228286666924109028798589420) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch1422 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) branch682 branch1138) (Tr.node
    (0) branch1326 branch865)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) branch504 branch959) (Tr.node
    (0) branch1229 branch773))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) branch588 branch1042) (Tr.node
    (0) branch1327 branch866)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) branch1421 branch960) (Tr.node
    (0) branch1139 branch683))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720135512361273701594816907176240629832154108467279181914324`. -/
def branch1423 : Tr ℤ :=
  (Tr.node (720135512361273701594816907176240629832154108467279181914324) (Tr.node
    (723734857563114039153435137538102022435263931705504477027188) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724638066914807080804178531746188128740150534584781974542616`. -/
def branch1424 : Tr ℤ :=
  (Tr.node (724638066914807080804178531746188128740150534584781974542616) (Tr.node
    (721027226448317196361143529644957810915133393694513617335727) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1425 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) branch590 branch1044) (Tr.node
    (0) branch1329 branch868)) (Tr.node (0) (Tr.node
    (721731954950920116609129998128224027051346377209828185241702) branch1423 branch962) (Tr.node
    (0) branch1231 branch775))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) branch591 branch1045) (Tr.node
    (0) branch1232 branch776)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) branch1424 branch869) (Tr.node
    (0) branch1141 branch685))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `717285114268602222188548516303213787328676641922353239564732`. -/
def branch1426 : Tr ℤ :=
  (Tr.node (717285114268602222188548516303213787328676641922353239564732) (Tr.node
    (722385494957929371186397878875855316258547080940902947055704) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `726293576120063261538632677675811311511606899446164826463138`. -/
def branch1427 : Tr ℤ :=
  (Tr.node (726293576120063261538632677675811311511606899446164826463138) (Tr.node
    (721268776950063407776154208867328667382140099393064185052747) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch1428 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) branch593 branch1143) (Tr.node
    (0) branch1331 branch871)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) branch1426 branch964) (Tr.node
    (0) branch1234 branch778))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) branch594 branch1047) (Tr.node
    (0) branch1235 branch779)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) branch1427 branch965) (Tr.node
    (0) branch1144 branch687))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `718593052922329167117488944091056474555109541084840578295756`. -/
def branch1429 : Tr ℤ :=
  (Tr.node (718593052922329167117488944091056474555109541084840578295756) (Tr.node
    (722085430402399652794921688617359948256396189333240079303764) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1430 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) branch596 branch1049) (Tr.node
    (0) branch1333 branch873)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch1429 branch967) (Tr.node
    (0) branch1237 branch689))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) branch513 branch1050) (Tr.node
    (0) branch1238 branch781)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch1334 branch874) (Tr.node
    (0) branch1146 branch690))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch1431 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) branch676 branch1133) (Tr.node
    (0) branch1321 branch860)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) branch499 branch954) (Tr.node
    (0) branch1224 branch768))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) branch583 branch1037) (Tr.node
    (0) branch1322 branch769)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) branch1416 branch955) (Tr.node
    (0) branch1134 branch677))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch1432 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch580 branch1034) (Tr.node
    (0) branch1319 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch951) (Tr.node
    (0) branch1221 branch765))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch581 branch1035) (Tr.node
    (0) branch1222 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch952) (Tr.node
    (0) branch1131 branch674))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1433 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch578 branch1032) (Tr.node
    (0) branch1317 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch949) (Tr.node
    (0) branch1129 branch672))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch494 branch1031) (Tr.node
    (0) branch1219 branch763)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) branch1316 branch855) (Tr.node
    (0) branch1149 branch694))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1434 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch1411 branch1414)
    (Tr.node (0) branch1417 branch1420)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1422 branch1425)
    (Tr.node (0) branch1428 branch1430))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1422 branch1425)
    (Tr.node (0) branch1428 branch1430)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch1431 branch1420)
    (Tr.node (0) branch1432 branch1433))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `646702742132845279956088426674108144967829158047386269636212`. -/
def branch1435 : Tr ℤ :=
  (Tr.node (646702742132845279956088426674108144967829158047386269636212) (Tr.node
    (-1120433350657195286476194197785419232348375273251902336497020) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch1436 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) branch697 branch1152) (Tr.node
    (0) branch1339 branch880)) (Tr.node (0) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch519 branch1055)
    (Tr.node (0) branch1244 branch786))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch601 branch1056)
    (Tr.node (0) branch1340 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch972) (Tr.node
    (0) branch1153 branch698))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `938973603392282311451310986376794586449160676787319032544114`. -/
def branch1437 : Tr ℤ :=
  (Tr.node (938973603392282311451310986376794586449160676787319032544114) (Tr.node
    (-513204466170368317539106636310175817729125837835488760836348) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1320249230910000894417597574610153770458668762920467689616440`. -/
def branch1438 : Tr ℤ :=
  (Tr.node (-1320249230910000894417597574610153770458668762920467689616440) (Tr.node
    (1023065428372554079324498511301411472543476467192624169686594) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1439 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch603 branch1058) (Tr.node
    (0) branch1342 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch974) (Tr.node
    (0) branch1246 branch788))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch604 branch1059) (Tr.node
    (0) branch1247 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch975) (Tr.node
    (0) branch1155 branch700))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1687138179202567441086723739518687128598439273006731201282886`. -/
def branch1440 : Tr ℤ :=
  (Tr.node (1687138179202567441086723739518687128598439273006731201282886) (Tr.node
    (31143461589254925708682216756375293404378675649434464225992) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-435447806273348192704518003886177912498919656026478611373954`. -/
def branch1441 : Tr ℤ :=
  (Tr.node (-435447806273348192704518003886177912498919656026478611373954) (Tr.node
    (774544523470783069575630768631622406708351435840601069104900) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch1442 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) branch702 branch1157)
    (Tr.node (0) branch1344 branch885)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) branch1440 branch977) (Tr.node
    (0) branch1249 branch791))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) branch606 branch1061) (Tr.node
    (0) branch1345 branch792)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) branch1441 branch978) (Tr.node
    (0) branch1158 branch703))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-36087699167413764994134100611618843323771965022320308774810`. -/
def branch1443 : Tr ℤ :=
  (Tr.node (-36087699167413764994134100611618843323771965022320308774810) (Tr.node
    (-1250945952047314252463194585622119885268879659355628021831342) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `500240705509255209933500876787300785096669519261368250307560`. -/
def branch1444 : Tr ℤ :=
  (Tr.node (500240705509255209933500876787300785096669519261368250307560) (Tr.node
    (-344548532168308367917324582291608957457263390486321875800854) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1445 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) branch608 branch1063)
    (Tr.node (0) branch1347 branch887)) (Tr.node (0) (Tr.node
    (-192708189477219846866290616355736666872308910674907894395364) branch1443 branch980)
    (Tr.node (0) branch1251 branch705))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) branch609 branch1064)
    (Tr.node (0) branch1252 branch794)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) branch1444 branch888) (Tr.node
    (0) branch1160 branch706))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `16048537370410903519914327448502553755164640678983951667996`. -/
def branch1446 : Tr ℤ :=
  (Tr.node (16048537370410903519914327448502553755164640678983951667996) (Tr.node
    (-170784831889015465468521008894797113584106039959891649247844) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch1447 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) branch708 branch1162)
    (Tr.node (0) branch1349 branch890)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) branch529 branch982) (Tr.node
    (0) branch1254 branch796))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) branch611 branch1066)
    (Tr.node (0) branch1350 branch891)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) branch1446 branch983) (Tr.node
    (0) branch1163 branch709))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `537227767731534691126681065837841744572473111563725298349902`. -/
def branch1448 : Tr ℤ :=
  (Tr.node (537227767731534691126681065837841744572473111563725298349902) (Tr.node
    (-1063883401823859656349871753123836888687655659886111878560000) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-404981415705038735924907400749853770458668762920467689616440`. -/
def branch1449 : Tr ℤ :=
  (Tr.node (-404981415705038735924907400749853770458668762920467689616440) (Tr.node
    (196115837536829753583489909152893786039502506579731259904426) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1450 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) branch613 branch1068) (Tr.node
    (0) branch1352 branch893)) (Tr.node (0) (Tr.node
    (385544484643765284620004172450569612749658002997973206015376) branch1448 branch985) (Tr.node
    (0) branch1256 branch798))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) branch614 branch1069) (Tr.node
    (0) branch1257 branch799)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) branch1449 branch894)
    (Tr.node (0) branch1165 branch711))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1152026983276959697911809048814536773949160676787319032544114`. -/
def branch1451 : Tr ℤ :=
  (Tr.node (1152026983276959697911809048814536773949160676787319032544114) (Tr.node
    (-427973229001038210441506431854875911987882614777573862845888) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-728540094451933453917098369047728582898282522168973689460514`. -/
def branch1452 : Tr ℤ :=
  (Tr.node (-728540094451933453917098369047728582898282522168973689460514) (Tr.node
    (82092314982390370656616060124363951226211743174592613622410) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch1453 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) branch616 branch1167) (Tr.node
    (0) branch1354 branch896)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) branch1451 branch987) (Tr.node
    (0) branch1259 branch801))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) branch617 branch1071) (Tr.node
    (0) branch1260 branch802)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) branch1452 branch988)
    (Tr.node (0) branch1168 branch713))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `857303465528184062499023857408417187954733682999246759453588`. -/
def branch1454 : Tr ℤ :=
  (Tr.node (857303465528184062499023857408417187954733682999246759453588) (Tr.node
    (-294398625873539540766791844162867279124783400607804521862350) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1455 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) branch619 branch1073)
    (Tr.node (0) branch1356 branch898)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) branch1454 branch990) (Tr.node
    (0) branch1262 branch715))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) branch538 branch1074) (Tr.node
    (0) branch1263 branch804)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch1357 branch899)
    (Tr.node (0) branch1170 branch716))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch1456 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) branch702 branch1157)
    (Tr.node (0) branch1344 branch885)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) branch524 branch977) (Tr.node
    (0) branch1249 branch791))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) branch606 branch1061) (Tr.node
    (0) branch1345 branch792)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) branch1441 branch978) (Tr.node
    (0) branch1158 branch703))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch1457 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch603 branch1058) (Tr.node
    (0) branch1342 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch974) (Tr.node
    (0) branch1246 branch788))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch604 branch1059) (Tr.node
    (0) branch1247 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch975) (Tr.node
    (0) branch1155 branch700))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1458 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch601 branch1056)
    (Tr.node (0) branch1340 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch972) (Tr.node
    (0) branch1153 branch698))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch519 branch1055)
    (Tr.node (0) branch1244 branch786)) (Tr.node (0) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) branch1339 branch880) (Tr.node
    (0) branch1173 branch720))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1459 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch1436 branch1439)
    (Tr.node (0) branch1442 branch1445)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1447 branch1450)
    (Tr.node (0) branch1453 branch1455))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1447 branch1450)
    (Tr.node (0) branch1453 branch1455)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch1456 branch1445)
    (Tr.node (0) branch1457 branch1458))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-10788690476190476190476190477`. -/
def branch1460 : Tr ℤ :=
  (Tr.node (-10788690476190476190476190477) (Tr.node (0) (Tr.node (-5859375000000000000000000000)
    (Tr.node (-2314814814814814814814814814) .nil .nil) (Tr.node (0) branch1079 .nil)) (Tr.node
    (0) (Tr.node (-5208333333333333333333333333) branch1269 .nil) (Tr.node (0) branch631 .nil)))
    (Tr.node (0) (Tr.node (6250000000000000000000000000) (Tr.node (-4464285714285714285714285714)
    branch733 .nil) .nil) (Tr.node (0) (Tr.node (4629629629629629629629629629) branch1176 .nil)
    (Tr.node (0) branch723 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-11288855820105820105820105822`. -/
def branch1461 : Tr ℤ :=
  (Tr.node (-11288855820105820105820105822) (Tr.node (8680555555555555555555555555) (Tr.node
    (5208333333333333333333333333) (Tr.node (3571428571428571428571428571) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (4032258064516129032258064516) branch1273 .nil) (Tr.node (0) branch812
    .nil))) (Tr.node (0) (Tr.node (6944444444444444444444444445) (Tr.node
    (3787878787878787878787878787) branch1365 .nil) .nil) (Tr.node (0) (Tr.node
    (-4934210526315789473684210526) branch914 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2049180327868852459016393442`. -/
def branch1462 : Tr ℤ :=
  (Tr.node (-2049180327868852459016393442) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1463 : Tr ℤ :=
  (Tr.node (0) (Tr.node (11160714285714285714285714286) (Tr.node (-7211538461538461538461538462)
    (Tr.node (-2604166666666666666666666666) branch1462 .nil) (Tr.node (0) branch998 .nil))
    (Tr.node (0) (Tr.node (-5952380952380952380952380952) .nil .nil) (Tr.node (0) branch631
    .nil))) (Tr.node (0) (Tr.node (-6365740740740740740740740741) (Tr.node
    (-5000000000000000000000000000) branch1284 .nil) (Tr.node (0) branch908 .nil)) (Tr.node (0)
    (Tr.node (0) branch830 .nil) (Tr.node (0) branch628 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2032520325203252032520325203`. -/
def branch1464 : Tr ℤ :=
  (Tr.node (-2032520325203252032520325203) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1465 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-8522727272727272727272727276) (Tr.node (-6944444444444444444444444445)
    (Tr.node (3472222222222222222222222222) branch1464 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch1278 .nil) (Tr.node (0) branch723 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) .nil .nil) (Tr.node (0) branch912 .nil)) (Tr.node (0) (Tr.node
    (-5357142857142857142857142857) branch1087 .nil) (Tr.node (0) branch631 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2000000000000000000000000000`. -/
def branch1466 : Tr ℤ :=
  (Tr.node (-2000000000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-13963293650793650793650793653`. -/
def branch1467 : Tr ℤ :=
  (Tr.node (-13963293650793650793650793653) (Tr.node (9837962962962962962962962963) (Tr.node
    (5208333333333333333333333333) (Tr.node (0) branch1466 .nil) (Tr.node (0) branch830 .nil))
    (Tr.node (0) (Tr.node (-5555555555555555555555555555) branch1280 .nil) (Tr.node (0) branch816
    .nil))) (Tr.node (0) (Tr.node (-6944444444444444444444444444) (Tr.node
    (-4716981132075471698113207547) branch1370 .nil) (Tr.node (0) branch914 .nil)) (Tr.node (0)
    (Tr.node (0) branch1182 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1468 : Tr ℤ :=
  (Tr.node (0) (Tr.node (12400793650793650793650793651) (Tr.node (0) (Tr.node
    (-4385964912280701754385964912) branch1383 .nil) (Tr.node (0) branch830 .nil)) (Tr.node (0)
    (Tr.node (-4573170731707317073170731707) branch1184 .nil) (Tr.node (0) branch731 .nil)))
    (Tr.node (0) (Tr.node (-6740196078431372549019607845) (Tr.node
    (-2976190476190476190476190476) branch1176 .nil) (Tr.node (0) branch631 .nil)) (Tr.node (0)
    (Tr.node (-5681818181818181818181818182) .nil .nil) (Tr.node (0) branch634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-9656084656084656084656084659`. -/
def branch1469 : Tr ℤ :=
  (Tr.node (-9656084656084656084656084659) (Tr.node (-7392473118279569892473118280) (Tr.node (0)
    (Tr.node (3472222222222222222222222222) .nil .nil) (Tr.node (0) branch1091 .nil)) (Tr.node
    (0) (Tr.node (0) branch1282 .nil) (Tr.node (0) branch819 .nil))) (Tr.node (0) (Tr.node
    (6510416666666666666666666667) (Tr.node (3968253968253968253968253968) .nil .nil) (Tr.node
    (0) branch917 .nil)) (Tr.node (0) (Tr.node (-4746835443037974683544303798) branch1087 .nil)
    (Tr.node (0) branch733 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1470 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-6818181818181818181818181818) (Tr.node
    (3125000000000000000000000000) branch1282 .nil) (Tr.node (0) branch1002 .nil)) (Tr.node (0)
    (Tr.node (-5747126436781609195402298850) branch1284 .nil) (Tr.node (0) branch821 .nil)))
    (Tr.node (0) (Tr.node (6076388888888888888888888889) (Tr.node (3968253968253968253968253968)
    branch1374 .nil) .nil) (Tr.node (0) (Tr.node (5208333333333333333333333333) branch1093 .nil)
    (Tr.node (0) branch637 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `16604662698412698412698412700`. -/
def branch1471 : Tr ℤ :=
  (Tr.node (16604662698412698412698412700) (Tr.node (-8487654320987654320987654322) (Tr.node (0)
    .nil (Tr.node (0) branch1004 .nil)) (Tr.node (0) (Tr.node (-5494505494505494505494505494)
    branch1087 .nil) (Tr.node (0) branch823 .nil))) (Tr.node (0) (Tr.node
    (6944444444444444444444444445) (Tr.node (3472222222222222222222222222) branch1376 .nil)
    (Tr.node (0) branch920 .nil)) (Tr.node (0) (Tr.node (-5000000000000000000000000000) .nil
    .nil) (Tr.node (0) branch735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1700680272108843537414965986`. -/
def branch1472 : Tr ℤ :=
  (Tr.node (1700680272108843537414965986) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1473 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7988721804511278195488721805) (Tr.node (-7352941176470588235294117647)
    (Tr.node (-4347826086956521739130434782) branch1472 .nil) (Tr.node (0) branch923 .nil))
    (Tr.node (0) (Tr.node (-3472222222222222222222222222) branch1187 .nil) (Tr.node (0) branch737
    .nil))) (Tr.node (0) (Tr.node (7378472222222222222222222222) (Tr.node
    (-5050505050505050505050505050) branch1378 .nil) .nil) (Tr.node (0) (Tr.node
    (4687500000000000000000000000) branch1096 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1524390243902439024390243902`. -/
def branch1474 : Tr ℤ :=
  (Tr.node (1524390243902439024390243902) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1475 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-8928571428571428571428571429) (Tr.node (-5208333333333333333333333333)
    (Tr.node (-4273504273504273504273504273) branch1474 .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-7882882882882882882882882883) (Tr.node (3676470588235294117647058823) branch1381 .nil)
    (Tr.node (0) branch920 .nil)) (Tr.node (0) (Tr.node (-5434782608695652173913043478)
    branch1100 .nil) (Tr.node (0) branch642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1736111111111111111111111111`. -/
def branch1476 : Tr ℤ :=
  (Tr.node (1736111111111111111111111111) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-13971560846560846560846560850`. -/
def branch1477 : Tr ℤ :=
  (Tr.node (-13971560846560846560846560850) (Tr.node (0) (Tr.node (-6578947368421052631578947368)
    (Tr.node (-4132231404958677685950413223) branch1476 .nil) .nil) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) branch1288 .nil) (Tr.node (0) branch828 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (4166666666666666666666666666) branch1383 .nil) (Tr.node (0) branch926
    .nil)) (Tr.node (0) (Tr.node (4166666666666666666666666667) branch1192 .nil) (Tr.node (0)
    branch644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1879699248120300751879699248`. -/
def branch1478 : Tr ℤ :=
  (Tr.node (1879699248120300751879699248) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1479 : Tr ℤ :=
  (Tr.node (0) (Tr.node (13268849206349206349206349207) (Tr.node (-5952380952380952380952380953)
    (Tr.node (0) branch1478 .nil) (Tr.node (0) branch1009 .nil)) (Tr.node (0) (Tr.node
    (3906250000000000000000000000) branch1194 .nil) .nil)) (Tr.node (0) (Tr.node
    (7440476190476190476190476190) (Tr.node (-5154639175257731958762886597) branch1290 .nil)
    (Tr.node (0) branch830 .nil)) (Tr.node (0) (Tr.node (5681818181818181818181818181) branch923
    .nil) (Tr.node (0) branch646 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `24176176558167379269122252262`. -/
def branch1480 : Tr ℤ :=
  (Tr.node (24176176558167379269122252262) (Tr.node (-33143654719886901594099134250) (Tr.node
    (-23265914274166046861542716936) (Tr.node (21184689153439153439153439156) branch1460
    branch1364) (Tr.node (0) branch1461 branch1463)) (Tr.node (0) (Tr.node
    (-17821146932989038252196146938) branch1368 branch1465) (Tr.node (0) branch1467 branch1468)))
    (Tr.node (0) (Tr.node (-27973544444368236533659578946) (Tr.node
    (-17961570593149540517961570596) branch1469 branch1470) (Tr.node (0) branch1471 branch1473))
    (Tr.node (0) (Tr.node (0) branch1380 branch1475) (Tr.node (0) branch1477 branch1479))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-601366495077413846824713963899012544315045513803218306308`. -/
def branch1481 : Tr ℤ :=
  (Tr.node (-601366495077413846824713963899012544315045513803218306308) (Tr.node
    (-103960671461715017294490689462532959232792263899548156350) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-448954350143322459303494415228167303977068406511440893552`. -/
def branch1482 : Tr ℤ :=
  (Tr.node (-448954350143322459303494415228167303977068406511440893552) (Tr.node (0) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch1483 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) branch649 branch1105) (Tr.node
    (0) branch1293 branch833)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) branch1481 branch11) (Tr.node
    (0) branch1197 branch744))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) branch1482 branch1012) (Tr.node
    (0) branch1294 branch834)) (Tr.node (0) (Tr.node
    (-2752845016995371534470705548375000000000000000000000000000) branch1387 branch929) (Tr.node
    (0) branch1106 branch650))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1132904067489641569374464812736018225389318424906803674532`. -/
def branch1484 : Tr ℤ :=
  (Tr.node (-1132904067489641569374464812736018225389318424906803674532) (Tr.node
    (-103055426247434761366007229653097379928976553856209212012) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1485 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) branch560 branch11) (Tr.node (0)
    branch1296 branch836)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) branch1389 branch11) (Tr.node
    (0) branch1199 branch11))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) branch1484 branch1014) (Tr.node
    (0) branch1200 branch746)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch1390 branch931) (Tr.node
    (0) branch1108 branch652))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `732562764620826346132179485571171538619822669403096068476`. -/
def branch1486 : Tr ℤ :=
  (Tr.node (732562764620826346132179485571171538619822669403096068476) (Tr.node
    (-100084284229299464791380546747752150381583126528470438218) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch1487 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) branch654 branch1110) (Tr.node
    (0) branch1298 branch11)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) branch1392 branch933) (Tr.node
    (0) branch1202 branch748))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) branch1486 branch11) (Tr.node
    (0) branch1299 branch749)) (Tr.node (0) (Tr.node (0) branch1393 branch934) (Tr.node (0)
    branch1111 branch655))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1488 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-104704706232669517076489009048000000000000000000000000000) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-551655804687584531216260335464694028499994590002159338528`. -/
def branch1489 : Tr ℤ :=
  (Tr.node (-551655804687584531216260335464694028499994590002159338528) (Tr.node
    (-321862599363035965888302287243124007896396126065927947778) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1490 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) branch1488 branch1017) (Tr.node
    (0) branch1301 branch839)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) branch1395 branch936) (Tr.node
    (0) branch1204 branch11))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) branch1489
    branch1018) (Tr.node (0) branch1205 branch751)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch1396 branch840) (Tr.node
    (0) branch1113 branch657))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `904603425203606966892817048283375222056810423960129550176`. -/
def branch1491 : Tr ℤ :=
  (Tr.node (904603425203606966892817048283375222056810423960129550176) (Tr.node (0) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `726092484899861295540770067012500000000000000000000000000`. -/
def branch1492 : Tr ℤ :=
  (Tr.node (726092484899861295540770067012500000000000000000000000000) (Tr.node
    (184887269635383787612465327733470374486241976216784467722) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch1493 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) branch659
    branch1115) (Tr.node (0) branch1303 branch842)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) branch1491 branch938) (Tr.node
    (0) branch1207 branch753))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) branch1492 branch1020) (Tr.node
    (0) branch1304 branch843)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) branch1398 branch11) (Tr.node
    (0) branch1116 branch660))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-508719972366121172211023594146170508216569122846978435940`. -/
def branch1494 : Tr ℤ :=
  (Tr.node (-508719972366121172211023594146170508216569122846978435940) (Tr.node
    (206707924058612633419498945285377094951735202380009578016) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1495 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) branch13
    branch1022) (Tr.node (0) branch1306 branch845)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) branch1400 branch940) (Tr.node
    (0) branch1209 branch755))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) branch1494 branch1023) (Tr.node
    (0) branch1210 branch756)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch1401 branch11) (Tr.node
    (0) branch1118 branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-440605162978467917935646255392453035212985230128038186302`. -/
def branch1496 : Tr ℤ :=
  (Tr.node (-440605162978467917935646255392453035212985230128038186302) (Tr.node
    (194701065902147335458352818120755361312864494217262681048) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1497 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) branch571 branch1120) (Tr.node (0) branch1308 branch847)) (Tr.node (0) (Tr.node
    (-2295591808169901093544801169377044081918300989064551988306) branch1403 branch942) (Tr.node
    (0) branch1212 branch758))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) branch1496 branch11) (Tr.node
    (0) branch11 branch11)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) branch1404 branch943) (Tr.node
    (0) branch1121 branch663))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-410808721905223375617790604696776305108114967212466193820`. -/
def branch1498 : Tr ℤ :=
  (Tr.node (-410808721905223375617790604696776305108114967212466193820) (Tr.node
    (199805356542309992994850073077490234959069938226107373100) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1499 : Tr ℤ :=
  (Tr.node (0) (Tr.node (197657589140525154265241064043740891738615412683415549344) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1500 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) branch1498
    branch11) (Tr.node (0) branch1310 branch849)) (Tr.node (0) (Tr.node (0) branch1406 branch945)
    (Tr.node (0) branch1214 branch665))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) branch1499 branch1026) (Tr.node
    (0) branch1215 branch11)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch1311 branch850) (Tr.node
    (0) branch1123 branch666))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1501 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch13 branch11) (Tr.node (0) branch11
    branch11)) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch11)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch11))
    (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1502 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11
    branch11)) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch11)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch11))
    (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch11))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1503 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch1483 branch1485)
    (Tr.node (0) branch1487 branch1490)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch1493 branch1495)
    (Tr.node (0) branch1497 branch1500))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch1501
    branch1501) (Tr.node (0) branch1501 branch1502)) (Tr.node (0) (Tr.node (0) branch1501
    branch1502) (Tr.node (0) branch1501 branch1502))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `718052099435955493674227670298336483974893793298773070117729`. -/
def branch1504 : Tr ℤ :=
  (Tr.node (718052099435955493674227670298336483974893793298773070117729) (Tr.node
    (722229241817159510369230162991109425950827371459021301673366) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `721648222302716182102959802302667095364826782051481946710256`. -/
def branch1505 : Tr ℤ :=
  (Tr.node (721648222302716182102959802302667095364826782051481946710256) (Tr.node
    (720492926983963730572883505323764319281394231442089389677761) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch1506 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) branch671 branch1128) (Tr.node
    (0) branch1316 branch855)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1031)
    (Tr.node (0) branch1219 branch763))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1032)
    (Tr.node (0) branch1317 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch949) (Tr.node
    (0) branch1129 branch672))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `717955611448559959098230631218644996306567655500939502595700`. -/
def branch1507 : Tr ℤ :=
  (Tr.node (717955611448559959098230631218644996306567655500939502595700) (Tr.node
    (721690300573180565540466180307780602486969137487317437572598) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1508 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch580 branch1034) (Tr.node
    (0) branch1319 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch951) (Tr.node
    (0) branch1221 branch765))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1035)
    (Tr.node (0) branch1222 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch952) (Tr.node
    (0) branch1131 branch674))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720214303396564936241006046087686399040464955978534319404738`. -/
def branch1509 : Tr ℤ :=
  (Tr.node (720214303396564936241006046087686399040464955978534319404738) (Tr.node
    (722489840525073628594635832461333318115868836119050672283740) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch1510 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) branch676 branch1133) (Tr.node
    (0) branch1321 branch860)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) branch1415 branch954) (Tr.node
    (0) branch1224 branch768))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) branch1509 branch1037)
    (Tr.node (0) branch1322 branch769)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) branch1416 branch955) (Tr.node
    (0) branch1134 branch677))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `723329178005447674742573471834916855268587748244729156421017`. -/
def branch1511 : Tr ℤ :=
  (Tr.node (723329178005447674742573471834916855268587748244729156421017) (Tr.node
    (722045754234840194153409036635283737349489130236186304251356) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `718129274948425217489747069473824924925299702724807085405682`. -/
def branch1512 : Tr ℤ :=
  (Tr.node (718129274948425217489747069473824924925299702724807085405682) (Tr.node
    (720527356249560122439962968402523917029670469856870435083182) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1513 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) branch1511 branch1039)
    (Tr.node (0) branch1324 branch862)) (Tr.node (0) (Tr.node
    (728534927587637588744262877996533512693957752664803257011241) branch1418 branch957) (Tr.node
    (0) branch1226 branch679))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) branch1512 branch1040)
    (Tr.node (0) branch1227 branch771)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) branch1419 branch863) (Tr.node
    (0) branch1136 branch680))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `714169160998297481512083774396764644501271619081634584388163`. -/
def branch1514 : Tr ℤ :=
  (Tr.node (714169160998297481512083774396764644501271619081634584388163) (Tr.node
    (720245519816387404927234465789131457866218827606010620184623) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `717913076234449462721259112617476852626962846273892969193767`. -/
def branch1515 : Tr ℤ :=
  (Tr.node (717913076234449462721259112617476852626962846273892969193767) (Tr.node
    (722481292182916402618036099499799802404733089836362362146570) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch1516 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) branch682 branch1138) (Tr.node
    (0) branch1326 branch865)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) branch1514 branch959) (Tr.node
    (0) branch1229 branch773))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) branch1515 branch1042)
    (Tr.node (0) branch1327 branch866)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) branch1421 branch960) (Tr.node
    (0) branch1139 branch683))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `721987367203133332125396307888412378871231605217680630987209`. -/
def branch1517 : Tr ℤ :=
  (Tr.node (721987367203133332125396307888412378871231605217680630987209) (Tr.node
    (719739967909078924326472844621622611571210229030906706332865) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1518 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) branch590 branch1044) (Tr.node
    (0) branch1329 branch868)) (Tr.node (0) (Tr.node
    (721731954950920116609129998128224027051346377209828185241702) branch1423 branch962) (Tr.node
    (0) branch1231 branch775))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) branch1517 branch1045)
    (Tr.node (0) branch1232 branch776)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) branch1424 branch869) (Tr.node
    (0) branch1141 branch685))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `721806851779143722939951637323767564730582138081970262692659`. -/
def branch1519 : Tr ℤ :=
  (Tr.node (721806851779143722939951637323767564730582138081970262692659) (Tr.node
    (720553264931502520727451652926614675154234125966556739463303) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch1520 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) branch593 branch1143) (Tr.node
    (0) branch1331 branch871)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) branch1426 branch964) (Tr.node
    (0) branch1234 branch778))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) branch1519 branch1047)
    (Tr.node (0) branch1235 branch779)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) branch1427 branch965) (Tr.node
    (0) branch1144 branch687))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `725386791174171954577964418336974468437312028080120102923075`. -/
def branch1521 : Tr ℤ :=
  (Tr.node (725386791174171954577964418336974468437312028080120102923075) (Tr.node
    (720146450925040799542229012618279633141072296568851634912679) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `714275644409500467219201215271844685033094851499831271175929`. -/
def branch1522 : Tr ℤ :=
  (Tr.node (714275644409500467219201215271844685033094851499831271175929) (Tr.node
    (722222603149372199648291107798247512200069239111799062580213) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1523 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) branch1521 branch1049)
    (Tr.node (0) branch1333 branch873)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch1429 branch967) (Tr.node
    (0) branch1237 branch689))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) branch1522 branch1050)
    (Tr.node (0) branch1238 branch781)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch1334 branch874) (Tr.node
    (0) branch1146 branch690))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch1524 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch580 branch1034) (Tr.node
    (0) branch1319 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch951) (Tr.node
    (0) branch1221 branch765))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1035)
    (Tr.node (0) branch1222 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch952) (Tr.node
    (0) branch1131 branch674))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1525 : Tr ℤ :=
  (Tr.node (0) (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1032)
    (Tr.node (0) branch1317 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch949) (Tr.node
    (0) branch1129 branch672))) (Tr.node (0) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1031)
    (Tr.node (0) branch1219 branch763)) (Tr.node (0) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) branch1316 branch855) (Tr.node
    (0) branch1149 branch694))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1526 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) (Tr.node
    (780357142857142857142857142857976190476190476190476190476190) branch1506 branch1508)
    (Tr.node (0) branch1510 branch1513)) (Tr.node (0) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1516 branch1518)
    (Tr.node (0) branch1520 branch1523))) (Tr.node (0) (Tr.node
    (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (783333333333333333333333333334333333333333333333333333333333) branch1516 branch1518)
    (Tr.node (0) branch1520 branch1523)) (Tr.node (0) (Tr.node
    (833333333333333333333333333333333333333333333333333333333333) branch1510 branch1513)
    (Tr.node (0) branch1524 branch1525))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `969870524179807134218867359333988091853229265979607342947732`. -/
def branch1527 : Tr ℤ :=
  (Tr.node (969870524179807134218867359333988091853229265979607342947732) (Tr.node
    (-359341047763107414215024459334457965923818327164690413510380) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `122232025760179883982284465885576797079139358454674938595608`. -/
def branch1528 : Tr ℤ :=
  (Tr.node (122232025760179883982284465885576797079139358454674938595608) (Tr.node
    (488334660269939167597982176161682750059513035608034631809696) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `657242063492063492063492063490650793650793650793650793650792`. -/
def branch1529 : Tr ℤ :=
  (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) (Tr.node
    (455088914565257770802146371642828903567240413861701070685212) branch697 branch1152) (Tr.node
    (0) branch1339 branch880)) (Tr.node (0) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1055)
    (Tr.node (0) branch1244 branch786))) (Tr.node (0) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1056)
    (Tr.node (0) branch1340 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch972) (Tr.node
    (0) branch1153 branch698))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `992631225774560692897506550220866817046456656371160994967076`. -/
def branch1530 : Tr ℤ :=
  (Tr.node (992631225774560692897506550220866817046456656371160994967076) (Tr.node
    (-105272258232295851992892028855189413127922735699883998485204) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1531 : Tr ℤ :=
  (Tr.node (0) (Tr.node (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch603 branch1058) (Tr.node
    (0) branch1342 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch974) (Tr.node
    (0) branch1246 branch788))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1059) (Tr.node
    (0) branch1247 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch975) (Tr.node
    (0) branch1155 branch700))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `469541098654558592028726068206382311428620009298440565036680`. -/
def branch1532 : Tr ℤ :=
  (Tr.node (469541098654558592028726068206382311428620009298440565036680) (Tr.node
    (-500120445895145901216220291011904641583144786922423637875008) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111111111111111111111111111105138888888888888888888888888884`. -/
def branch1533 : Tr ℤ :=
  (Tr.node (111111111111111111111111111105138888888888888888888888888884) (Tr.node
    (897792658730158730158730158714573809523809523809523809523746) (Tr.node
    (602893784453869562474407921372892421082970372861768016321112) (Tr.node
    (1042903320678819666557012693340641403567240413861701070685212) branch702 branch1157)
    (Tr.node (0) branch1344 branch885)) (Tr.node (0) (Tr.node
    (597942033295270598020409508913922577570622618673908610748464) branch1440 branch977) (Tr.node
    (0) branch1249 branch791))) (Tr.node (0) (Tr.node
    (-85306385496117638974781831942568423719833494269584495148644) (Tr.node
    (110547328067939630595003340367719174323011065437987270337348) branch1532 branch1061)
    (Tr.node (0) branch1345 branch792)) (Tr.node (0) (Tr.node
    (390684109152106212277196347142704270180914194490196481258984) branch1441 branch978) (Tr.node
    (0) branch1158 branch703))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-278763072260661282493827998382500113389804934447120708693772`. -/
def branch1534 : Tr ℤ :=
  (Tr.node (-278763072260661282493827998382500113389804934447120708693772) (Tr.node
    (-287219090035262021145566933697476238200485332392801249944684) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `944798772796269775185910836445128398227489942672002274698368`. -/
def branch1535 : Tr ℤ :=
  (Tr.node (944798772796269775185910836445128398227489942672002274698368) (Tr.node
    (462656404051822334179152416566619015493448881979733671361596) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1536 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-140244708994708994708994708998159259259259259259259259259278) (Tr.node
    (774082656869898411251794710453144042420264224775502970991724) (Tr.node
    (-451815994895196685266217399023725225649556374208078368818254) branch1534 branch1063)
    (Tr.node (0) branch1347 branch887)) (Tr.node (0) (Tr.node
    (-192708189477219846866290616355736666872308910674907894395364) branch1443 branch980)
    (Tr.node (0) branch1251 branch705))) (Tr.node (0) (Tr.node
    (1157704613095238095238095238089969444444444444444444444444446) (Tr.node
    (1596722567895944547409226848307002767796263711419058598490088) branch1535 branch1064)
    (Tr.node (0) branch1252 branch794)) (Tr.node (0) (Tr.node
    (436297445461526328026861460405759727095827288592566746839432) branch1444 branch888) (Tr.node
    (0) branch1160 branch706))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1835765795777543846376956145384508294470974116401489660641048`. -/
def branch1537 : Tr ℤ :=
  (Tr.node (1835765795777543846376956145384508294470974116401489660641048) (Tr.node
    (590861790606731092500914500412988746603674178427426019597970) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1014931936075925816208749300646044811428620009298440565036680`. -/
def branch1538 : Tr ℤ :=
  (Tr.node (1014931936075925816208749300646044811428620009298440565036680) (Tr.node
    (-495906113211633494752551940975881395993221869557086740250372) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192460317460317460317460317470003968253968253968253968253988`. -/
def branch1539 : Tr ℤ :=
  (Tr.node (-192460317460317460317460317470003968253968253968253968253988) (Tr.node
    (341040013227513227513227513211608002645502645502645502645398) (Tr.node
    (-130254784263459766060353550573130695685817024108990584318824) (Tr.node
    (1292903320678819666557012693335641403567240413861701070685212) branch708 branch1162)
    (Tr.node (0) branch1349 branch890)) (Tr.node (0) (Tr.node
    (1149702819956224151388823558439219452570622618673908610748464) branch1537 branch982)
    (Tr.node (0) branch1254 branch796))) (Tr.node (0) (Tr.node
    (764395995456263313406170549018086338184928410492320266756136) (Tr.node
    (-744435218070227982123226043734528025608626718744735245799332) branch1538 branch1066)
    (Tr.node (0) branch1350 branch891)) (Tr.node (0) (Tr.node
    (896913590931940242519029778177722250013671483221385808340796) branch1446 branch983) (Tr.node
    (0) branch1163 branch709))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `61295646468111523622235239504601444609084271803960336528628`. -/
def branch1540 : Tr ℤ :=
  (Tr.node (61295646468111523622235239504601444609084271803960336528628) (Tr.node
    (844539749185203419221862450303752162846665682572142115264952) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1541 : Tr ℤ :=
  (Tr.node (0) (Tr.node (628505291005291005291005291000215740740740740740740740740722) (Tr.node
    (57552801085656662097764854666021693197037808566630621768356) (Tr.node
    (176728021395530131776389117263782136505832096969866493337152) branch613 branch1068) (Tr.node
    (0) branch1352 branch893)) (Tr.node (0) (Tr.node
    (385544484643765284620004172450569612749658002997973206015376) branch1448 branch985) (Tr.node
    (0) branch1256 branch798))) (Tr.node (0) (Tr.node
    (559542541248955722639933166236732184628237259816207184628148) (Tr.node
    (808745022444266116363077477425300825956473625119742421264108) branch1540 branch1069)
    (Tr.node (0) branch1257 branch799)) (Tr.node (0) (Tr.node
    (1066951650223960704463035559631365318308491805960969064807648) branch1449 branch894)
    (Tr.node (0) branch1165 branch711))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `95292228748543717776512127727308374251082214990993892375442`. -/
def branch1542 : Tr ℤ :=
  (Tr.node (95292228748543717776512127727308374251082214990993892375442) (Tr.node
    (450738170548268061571211860534949052579497897952097376959954) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `270833333333333333333333333329500000000000000000000000000000`. -/
def branch1543 : Tr ℤ :=
  (Tr.node (270833333333333333333333333329500000000000000000000000000000) (Tr.node
    (397792658730158730158730158714573809523809523809523809523746) (Tr.node
    (1303410395847673938734924532774338423293884864478014018532200) (Tr.node
    (425475279742060726467708200207132153241495408750891913299310) branch616 branch1167) (Tr.node
    (0) branch1354 branch896)) (Tr.node (0) (Tr.node
    (199760557283567631358888967426644287273466846635484020640616) branch1451 branch987) (Tr.node
    (0) branch1259 branch801))) (Tr.node (0) (Tr.node
    (574444317017742769622468870569787295122727453554521223693984) (Tr.node
    (947207461143436684639522399940533431337637888665481477410178) branch1542 branch1071)
    (Tr.node (0) branch1260 branch802)) (Tr.node (0) (Tr.node
    (-459018271800274740103756033817950491723847710271708280645796) branch1452 branch988)
    (Tr.node (0) branch1168 branch713))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-778763072260661282493827998382500113389804934447120708693772`. -/
def branch1544 : Tr ℤ :=
  (Tr.node (-778763072260661282493827998382500113389804934447120708693772) (Tr.node
    (660533261554635889833265050787571761799514667607198750055316) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1819572905132188086599819740294642853757991170741512104852512`. -/
def branch1545 : Tr ℤ :=
  (Tr.node (1819572905132188086599819740294642853757991170741512104852512) (Tr.node
    (-356147848557410957443338911567877451809156668150793409704014) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1546 : Tr ℤ :=
  (Tr.node (0) (Tr.node (309358465608465608465608465602240740740740740740740740740722) (Tr.node
    (81630448381505712332780001945885586938124532109494515509234) (Tr.node
    (-966939291609964480189334213199627572755049330571094130806558) branch1544 branch1073)
    (Tr.node (0) branch1356 branch898)) (Tr.node (0) (Tr.node
    (614388347274574593742215516499347250013671483221385808340796) branch1454 branch990) (Tr.node
    (0) branch1262 branch715))) (Tr.node (0) (Tr.node
    (476425677910052910052910052902286574074074074074074074074026) (Tr.node
    (840956198848325499790179229256011696367692282847630027061460) branch1545 branch1074)
    (Tr.node (0) branch1263 branch804)) (Tr.node (0) (Tr.node
    (1177384316319694499687492923291183973305432531454575812783424) branch1357 branch899)
    (Tr.node (0) branch1170 branch716))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229166666666666666666666666670500000000000000000000000000000`. -/
def branch1547 : Tr ℤ :=
  (Tr.node (-229166666666666666666666666670500000000000000000000000000000) (Tr.node
    (147792658730158730158730158719573809523809523809523809523746) (Tr.node
    (700867782211310302371288169141238423293884864478014018532200) (Tr.node
    (585197501964282948689930422431493264352606519862003024410426) branch603 branch1058) (Tr.node
    (0) branch1342 branch883)) (Tr.node (0) (Tr.node
    (995452886356446434033401663352087363982738058608738893681382) branch1437 branch974) (Tr.node
    (0) branch1246 branch788))) (Tr.node (0) (Tr.node
    (1188086557539682539682539682524239546783625730994152046783554) (Tr.node
    (1388540659022747963526401067191239074037206009570618164278) branch1530 branch1059) (Tr.node
    (0) branch1247 branch789)) (Tr.node (0) (Tr.node
    (317620180376852159883425587242266976823151197258508547483968) branch1438 branch975) (Tr.node
    (0) branch1155 branch700))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1548 : Tr ℤ :=
  (Tr.node (0) (Tr.node (657242063492063492063492063490650793650793650793650793650792) (Tr.node
    (60797115048172378999446668611385586938124532109494515509234) (Tr.node
    (-107023573473058495880962982764907792750899032865075503588894) branch1528 branch1056)
    (Tr.node (0) branch1340 branch881)) (Tr.node (0) (Tr.node
    (114388347274574593742215516499347250013671483221385808340796) branch1435 branch972) (Tr.node
    (0) branch1153 branch698))) (Tr.node (0) (Tr.node
    (-279340691137566137566137566148704497354497354497354497354602) (Tr.node
    (1608819510546517287539012207050470657962883909100916937820344) branch1527 branch1055)
    (Tr.node (0) branch1244 branch786)) (Tr.node (0) (Tr.node
    (638495215736540233939646449425244304314182975891009415681176) branch1339 branch880) (Tr.node
    (0) branch1173 branch720))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1549 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-229166666666666666666666666670500000000000000000000000000000) branch1529 branch1531)
    (Tr.node (0) branch1533 branch1536)) (Tr.node (0) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1539 branch1541)
    (Tr.node (0) branch1543 branch1546))) (Tr.node (0) (Tr.node
    (-1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-250000000000000000000000000005000000000000000000000000000000) branch1539 branch1541)
    (Tr.node (0) branch1543 branch1546)) (Tr.node (0) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) branch1533 branch1536)
    (Tr.node (0) branch1547 branch1548))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1689189189189189189189189189`. -/
def branch1550 : Tr ℤ :=
  (Tr.node (1689189189189189189189189189) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-10788690476190476190476190477`. -/
def branch1551 : Tr ℤ :=
  (Tr.node (-10788690476190476190476190477) (Tr.node (0) (Tr.node (-5859375000000000000000000000)
    (Tr.node (-2314814814814814814814814814) branch1550 .nil) (Tr.node (0) branch1079 .nil))
    (Tr.node (0) (Tr.node (-5208333333333333333333333333) branch1269 .nil) (Tr.node (0) branch631
    .nil))) (Tr.node (0) (Tr.node (6250000000000000000000000000) (Tr.node
    (-4464285714285714285714285714) branch733 .nil) .nil) (Tr.node (0) (Tr.node
    (4629629629629629629629629629) branch1176 .nil) (Tr.node (0) branch723 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1552 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7812500000000000000000000001) (Tr.node (6578947368421052631578947368)
    (Tr.node (-4166666666666666666666666666) .nil .nil) (Tr.node (0) branch995 .nil)) (Tr.node
    (0) (Tr.node (0) branch1271 .nil) (Tr.node (0) branch810 .nil))) (Tr.node (0) (Tr.node
    (-7291666666666666666666666667) (Tr.node (0) branch1363 .nil) (Tr.node (0) branch810 .nil))
    (Tr.node (0) (Tr.node (4464285714285714285714285714) branch1081 .nil) (Tr.node (0) branch625
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1984126984126984126984126984`. -/
def branch1553 : Tr ℤ :=
  (Tr.node (-1984126984126984126984126984) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-11288855820105820105820105822`. -/
def branch1554 : Tr ℤ :=
  (Tr.node (-11288855820105820105820105822) (Tr.node (8680555555555555555555555555) (Tr.node
    (5208333333333333333333333333) (Tr.node (3571428571428571428571428571) branch1553 .nil) .nil)
    (Tr.node (0) (Tr.node (4032258064516129032258064516) branch1273 .nil) (Tr.node (0) branch812
    .nil))) (Tr.node (0) (Tr.node (6944444444444444444444444445) (Tr.node
    (3787878787878787878787878787) branch1365 .nil) .nil) (Tr.node (0) (Tr.node
    (-4934210526315789473684210526) branch914 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1555 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1436781609195402298850574712) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1556 : Tr ℤ :=
  (Tr.node (0) (Tr.node (11160714285714285714285714286) (Tr.node (-5608974358974358974358974360)
    (Tr.node (-2604166666666666666666666666) branch1462 .nil) (Tr.node (0) branch998 .nil))
    (Tr.node (0) (Tr.node (-4464285714285714285714285714) .nil .nil) (Tr.node (0) branch631
    .nil))) (Tr.node (0) (Tr.node (-6365740740740740740740740741) (Tr.node
    (-5000000000000000000000000000) branch1284 .nil) (Tr.node (0) branch908 .nil)) (Tr.node (0)
    (Tr.node (0) branch830 .nil) (Tr.node (0) branch628 branch1555))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1557 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1908396946564885496183206106) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1558 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-8522727272727272727272727276) (Tr.node (-6944444444444444444444444445)
    (Tr.node (3472222222222222222222222222) branch1464 .nil) .nil) (Tr.node (0) (Tr.node (0)
    branch1278 .nil) (Tr.node (0) branch723 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (4166666666666666666666666666) .nil .nil) (Tr.node (0) branch912 .nil)) (Tr.node (0) (Tr.node
    (-5357142857142857142857142857) branch1087 .nil) (Tr.node (0) branch631 branch1557))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1559 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1602564102564102564102564102) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1560 : Tr ℤ :=
  (Tr.node (0) (Tr.node (12400793650793650793650793651) (Tr.node (0) (Tr.node
    (-4385964912280701754385964912) branch1383 .nil) (Tr.node (0) branch830 .nil)) (Tr.node (0)
    (Tr.node (-4573170731707317073170731707) branch1184 .nil) (Tr.node (0) branch731 .nil)))
    (Tr.node (0) (Tr.node (-6740196078431372549019607845) (Tr.node
    (-2976190476190476190476190476) branch1176 .nil) (Tr.node (0) branch631 .nil)) (Tr.node (0)
    (Tr.node (-5681818181818181818181818182) .nil .nil) (Tr.node (0) branch634 branch1559))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1960784313725490196078431372`. -/
def branch1561 : Tr ℤ :=
  (Tr.node (-1960784313725490196078431372) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-9656084656084656084656084659`. -/
def branch1562 : Tr ℤ :=
  (Tr.node (-9656084656084656084656084659) (Tr.node (-7392473118279569892473118280) (Tr.node (0)
    (Tr.node (3472222222222222222222222222) branch1561 .nil) (Tr.node (0) branch1091 .nil))
    (Tr.node (0) (Tr.node (0) branch1282 .nil) (Tr.node (0) branch819 .nil))) (Tr.node (0)
    (Tr.node (6510416666666666666666666667) (Tr.node (3968253968253968253968253968) .nil .nil)
    (Tr.node (0) branch917 .nil)) (Tr.node (0) (Tr.node (-4746835443037974683544303798)
    branch1087 .nil) (Tr.node (0) branch733 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1563 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-6818181818181818181818181818) (Tr.node
    (3125000000000000000000000000) branch1282 .nil) (Tr.node (0) branch1002 .nil)) (Tr.node (0)
    (Tr.node (-4310344827586206896551724138) branch1284 .nil) (Tr.node (0) branch821 .nil)))
    (Tr.node (0) (Tr.node (6076388888888888888888888889) (Tr.node (3968253968253968253968253968)
    branch1374 .nil) .nil) (Tr.node (0) (Tr.node (5208333333333333333333333333) branch1093 .nil)
    (Tr.node (0) branch637 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1488095238095238095238095238`. -/
def branch1564 : Tr ℤ :=
  (Tr.node (1488095238095238095238095238) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `16604662698412698412698412700`. -/
def branch1565 : Tr ℤ :=
  (Tr.node (16604662698412698412698412700) (Tr.node (-8487654320987654320987654322) (Tr.node (0)
    (Tr.node (0) branch1564 .nil) (Tr.node (0) branch1004 .nil)) (Tr.node (0) (Tr.node
    (-5494505494505494505494505494) branch1087 .nil) (Tr.node (0) branch823 .nil))) (Tr.node (0)
    (Tr.node (6944444444444444444444444445) (Tr.node (3472222222222222222222222222) branch1376
    .nil) (Tr.node (0) branch920 .nil)) (Tr.node (0) (Tr.node (-5000000000000000000000000000)
    .nil .nil) (Tr.node (0) branch735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1566 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1736111111111111111111111111) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1567 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-7988721804511278195488721805) (Tr.node (-5718954248366013071895424837)
    (Tr.node (-4347826086956521739130434782) branch1472 .nil) (Tr.node (0) branch923 .nil))
    (Tr.node (0) (Tr.node (-3472222222222222222222222222) branch1187 .nil) (Tr.node (0) branch737
    .nil))) (Tr.node (0) (Tr.node (7378472222222222222222222222) (Tr.node
    (-5050505050505050505050505050) branch1378 .nil) .nil) (Tr.node (0) (Tr.node
    (4687500000000000000000000000) branch1096 .nil) (Tr.node (0) .nil branch1566))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1633986928104575163398692810`. -/
def branch1568 : Tr ℤ :=
  (Tr.node (1633986928104575163398692810) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1569 : Tr ℤ :=
  (Tr.node (0) (Tr.node (8854166666666666666666666667) (Tr.node (0) (Tr.node
    (2976190476190476190476190476) branch1568 .nil) (Tr.node (0) branch1098 .nil)) (Tr.node (0)
    (Tr.node (4385964912280701754385964912) .nil .nil) (Tr.node (0) branch826 .nil))) (Tr.node
    (0) (Tr.node (-6481481481481481481481481483) (Tr.node (3906250000000000000000000000)
    branch1100 .nil) (Tr.node (0) branch923 .nil)) (Tr.node (0) (Tr.node (0) branch1189 .nil)
    (Tr.node (0) branch739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1570 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1915708812260536398467432950) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1571 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-8928571428571428571428571429) (Tr.node (-5208333333333333333333333333)
    (Tr.node (-4273504273504273504273504273) branch1474 .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-6193693693693693693693693694) (Tr.node (3676470588235294117647058823) branch1381 .nil)
    (Tr.node (0) branch920 .nil)) (Tr.node (0) (Tr.node (-5434782608695652173913043478)
    branch1100 .nil) (Tr.node (0) branch642 branch1570))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `25993887679749101473299282012`. -/
def branch1572 : Tr ℤ :=
  (Tr.node (25993887679749101473299282012) (Tr.node (-30218777872596261200010464300) (Tr.node
    (-21576725084976857672353527747) (Tr.node (21184689153439153439153439156) branch1551
    branch1552) (Tr.node (0) branch1554 branch1556)) (Tr.node (0) (Tr.node
    (-16085035821877927141085035827) branch1368 branch1558) (Tr.node (0) branch1467 branch1560)))
    (Tr.node (0) (Tr.node (-24736993413699558806158322034) (Tr.node
    (-17961570593149540517961570596) branch1562 branch1563) (Tr.node (0) branch1565 branch1567))
    (Tr.node (0) (Tr.node (0) branch1569 branch1571) (Tr.node (0) branch1477 branch1479))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-961060002657859885210621258458003175360729616702157613200`. -/
def branch1573 : Tr ℤ :=
  (Tr.node (-961060002657859885210621258458003175360729616702157613200) (Tr.node
    (184128866836363675503790816780053242590002944019251104194) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `60019841269841269841269841268956349206349206349206349206348`. -/
def branch1574 : Tr ℤ :=
  (Tr.node (60019841269841269841269841268956349206349206349206349206348) (Tr.node
    (-12245783730158730158730158730312500000000000000000000000000) (Tr.node (0) (Tr.node
    (-1277051920365654364134910852812500000000000000000000000000) branch1573 branch1105) (Tr.node
    (0) branch1293 branch833)) (Tr.node (0) (Tr.node
    (3592422471647708007107454492456303101134091679715701820296) branch1481 branch11) (Tr.node
    (0) branch1197 branch744))) (Tr.node (0) (Tr.node
    (-6306406799827852459431406799857430824536087693982430824534) (Tr.node
    (2382218770779712983419593397992274840775361526955882864624) branch1482 branch1012) (Tr.node
    (0) branch1294 branch834)) (Tr.node (0) (Tr.node
    (-2752845016995371534470705548375000000000000000000000000000) branch1387 branch929) (Tr.node
    (0) branch1106 branch650))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `643709105280172460104256433801326335937807876216060656506`. -/
def branch1575 : Tr ℤ :=
  (Tr.node (643709105280172460104256433801326335937807876216060656506) (Tr.node
    (-101842348397867529223652172612529708750155525748733880000) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1576 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-369135614578093195731625910141633264690609651317535516100) .nil .nil)
    (Tr.node (0) (Tr.node (189034188930897683228053690196921878761256688488544590432) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1577 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-22577711640211640211640211639972089947089947089947089947088) (Tr.node
    (8126596302765893409168262969007675614400760599591008947728) (Tr.node
    (2222523150260358259007633867885536296161114849201289210224) branch1575 branch11) (Tr.node
    (0) branch1296 branch836)) (Tr.node (0) (Tr.node
    (3831482215915785608518389236730074044696701908992597763858) branch1389 branch11) (Tr.node
    (0) branch1199 branch11))) (Tr.node (0) (Tr.node
    (14561142439431913116123642439419225146198830409356725146198) (Tr.node
    (-1870325419560743996120863336329033137063724086309011620390) branch1484 branch1014) (Tr.node
    (0) branch1200 branch746)) (Tr.node (0) (Tr.node
    (-3530542678209738808737887712829600824150132271796330741920) branch1390 branch931) (Tr.node
    (0) branch1108 branch1576))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-413676531692003161768649753894159622606632432567441336384`. -/
def branch1578 : Tr ℤ :=
  (Tr.node (-413676531692003161768649753894159622606632432567441336384) (Tr.node (0) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1579 : Tr ℤ :=
  (Tr.node (0) (Tr.node (601524739477947197869037652337128628501730340152225012854) .nil .nil)
    (Tr.node (0) (Tr.node (-106497269566083919730849191241513580955728328022580097016) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-76388888888888888888888888888694444444444444444444444444444`. -/
def branch1580 : Tr ℤ :=
  (Tr.node (-76388888888888888888888888888694444444444444444444444444444) (Tr.node (0) (Tr.node
    (-5075989637393146165075989637263627081170940820063627081168) (Tr.node
    (2186420475945538941874997519610069089539485507720000158736) branch1578 branch1110) (Tr.node
    (0) branch1298 branch11)) (Tr.node (0) (Tr.node
    (3506378337914305442233421574418448929230627308839918162080) branch1392 branch933) (Tr.node
    (0) branch1202 branch748))) (Tr.node (0) (Tr.node
    (-7912774360142781195412774360177773980405559352927773980404) (Tr.node
    (-1526540812378532205191410658197997597994141838995381242310) branch1486 branch11) (Tr.node
    (0) branch1299 branch749)) (Tr.node (0) (Tr.node (0) branch1393 branch934) (Tr.node (0)
    branch1111 branch1579))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1581 : Tr ℤ :=
  (Tr.node (0) (Tr.node (629575912895160254245151366986022931048393954254626101984) .nil .nil)
    (Tr.node (0) (Tr.node (187800104466365481739128511924278978612454735043211379164) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1582 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-28968253968253968253968253968400000000000000000000000000000) (Tr.node
    (9013023404470772891825523404006499835447203868256499835440) (Tr.node
    (2210122356609564608213983074247441058065876753963193972128) branch1488 branch1017) (Tr.node
    (0) branch1301 branch839)) (Tr.node (0) (Tr.node
    (-2324138111424163366162576712589350398964091639803690328480) branch1395 branch936) (Tr.node
    (0) branch1204 branch11))) (Tr.node (0) (Tr.node
    (16844411375661375661375661375480489417989417989417989417988) (Tr.node (0) branch1489
    branch1018) (Tr.node (0) branch1205 branch751)) (Tr.node (0) (Tr.node
    (-3864375061818385497602515479322026175976041151313297523224) branch1396 branch840) (Tr.node
    (0) branch1113 branch1581))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `672044217582060673661031203679211392296970339107916225184`. -/
def branch1583 : Tr ℤ :=
  (Tr.node (672044217582060673661031203679211392296970339107916225184) (Tr.node
    (-99271104863687091767744758113380561226402908422678526544) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1584 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-376312739757731196212229176913685764631216257904861641558) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-53571428571428571428571428571142857142857142857142857142856`. -/
def branch1585 : Tr ℤ :=
  (Tr.node (-53571428571428571428571428571142857142857142857142857142856) (Tr.node
    (-15284391534391534391534391534380489417989417989417989417988) (Tr.node
    (-4374613627584765105987516853343883331659223000479367202624) (Tr.node (0) branch1583
    branch1115) (Tr.node (0) branch1303 branch842)) (Tr.node (0) (Tr.node
    (3525360311548033134970116893703125000000000000000000000000) branch1491 branch938) (Tr.node
    (0) branch1207 branch753))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-1330435356530572360383216659612411009801488218507132879480) branch1492 branch1020) (Tr.node
    (0) branch1304 branch843)) (Tr.node (0) (Tr.node
    (4608852328977624426873736104871700117612098703346747555936) branch1398 branch11) (Tr.node
    (0) branch1116 branch1584))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1586 : Tr ℤ :=
  (Tr.node (0) (Tr.node (188310155447723908464802879345091007194202812715395472864) .nil .nil)
    .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1587 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil .nil) (Tr.node (0) (Tr.node
    (187551592924889442087831573928968920275029297928601001490) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1588 : Tr ℤ :=
  (Tr.node (0) (Tr.node (35813492063492063492063492063625000000000000000000000000000) (Tr.node
    (-5348493287089778317848493287035427373146671392285427373144) (Tr.node (0) branch1586
    branch1022) (Tr.node (0) branch1306 branch845)) (Tr.node (0) (Tr.node
    (3810161505828435116656724862356278440799766779696574666814) branch1400 branch940) (Tr.node
    (0) branch1209 branch755))) (Tr.node (0) (Tr.node
    (-10860484544695071010860484544507101086048454469507101086046) (Tr.node
    (-2099232223250708603503471575428693645150593204957265572020) branch1494 branch1023) (Tr.node
    (0) branch1210 branch756)) (Tr.node (0) (Tr.node
    (5632364680614976064225373456431195327107308198556242765432) branch1401 branch11) (Tr.node
    (0) branch1118 branch1587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `659833868979422256692751912505389680004364594619282925216`. -/
def branch1589 : Tr ℤ :=
  (Tr.node (659833868979422256692751912505389680004364594619282925216) (Tr.node
    (192832125597955745118725219256464521172441672412508572580) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1590 : Tr ℤ :=
  (Tr.node (0) (Tr.node (618865692150206891284598525655511266792633713216870747454) .nil .nil)
    (Tr.node (0) (Tr.node (-114245185588408135509386670747196171096331600242164781200) .nil .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1591 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (7857091434394065973013341434500000000000000000000000000000)
    (Tr.node (0) branch1589 branch1120) (Tr.node (0) branch1308 branch847)) (Tr.node (0) (Tr.node
    (-2295591808169901093544801169377044081918300989064551988306) branch1403 branch942) (Tr.node
    (0) branch1212 branch758))) (Tr.node (0) (Tr.node
    (-9423359987269761705851931415745067032661017623423638461230) (Tr.node
    (-3970675596954106023268493010058376761794937214510816447340) branch1496 branch11) (Tr.node
    (0) branch11 branch11)) (Tr.node (0) (Tr.node
    (-3059747230450316438531758615613459334972617705065522902332) branch1404 branch943) (Tr.node
    (0) branch1121 branch1590))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1592 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-382266639010432849118519553654077724909453221633410932224) .nil .nil)
    (Tr.node (0) (Tr.node (0) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1593 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-38359788359788359788359788359505291005291005291005291005290) (Tr.node
    (0) (Tr.node (-1239683910292867395501139553675046194653537188442313033472) branch1498
    branch11) (Tr.node (0) branch1310 branch849)) (Tr.node (0) (Tr.node (0) branch1406 branch945)
    (Tr.node (0) branch1214 branch665))) (Tr.node (0) (Tr.node
    (17712466931216931216931216931049933862433862433862433862432) (Tr.node
    (-2393161735070187755166670332015886993864003853058897827228) branch1499 branch1026) (Tr.node
    (0) branch1215 branch11)) (Tr.node (0) (Tr.node
    (6269838013006417889593570731598730367167589255066011473152) branch1311 branch850) (Tr.node
    (0) branch1123 branch1592))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1594 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11
    branch11)) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch11)))
    (Tr.node (0) (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch11))
    (Tr.node (0) (Tr.node (0) branch11 branch11) (Tr.node (0) branch11 branch56))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1595 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1000000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-500000000000000000000000000000000000000000000000000000000000) (Tr.node
    (-145833333333333333333333333333500000000000000000000000000000) branch1574 branch1577)
    (Tr.node (0) branch1580 branch1582)) (Tr.node (0) (Tr.node
    (-249999999999999999999999999999000000000000000000000000000000) branch1585 branch1588)
    (Tr.node (0) branch1591 branch1593))) (Tr.node (0) (Tr.node (0) (Tr.node (0) branch1502
    branch1594) (Tr.node (0) branch1594 branch1594)) (Tr.node (0) (Tr.node (0) branch1594
    branch1594) (Tr.node (0) branch1594 branch1594))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `717113291107051422486368405449796969459742772230990482774278`. -/
def branch1596 : Tr ℤ :=
  (Tr.node (717113291107051422486368405449796969459742772230990482774278) (Tr.node
    (722468208243919876021646379773806484098922952889315697300473) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `706026612276612276612276612277374181374181374181374181374180`. -/
def branch1597 : Tr ℤ :=
  (Tr.node (706026612276612276612276612277374181374181374181374181374180) (Tr.node
    (745139214033663699903435323851826316031066216395004113398985) (Tr.node
    (718158775752086174339074474171698563855012292342411918351113) (Tr.node
    (720578798994376509107034332439238517559636854954708872285266) branch1596 branch1128)
    (Tr.node (0) branch1316 branch855)) (Tr.node (0) (Tr.node
    (708520537230522547341290706191657197804749403992019226887327) branch1504 branch1031)
    (Tr.node (0) branch1219 branch763))) (Tr.node (0) (Tr.node
    (729219956981740994167699287257689030721529412077512181818673) (Tr.node
    (725355704097378125867347913937914942834290307422289193381044) branch1505 branch1032)
    (Tr.node (0) branch1317 branch856)) (Tr.node (0) (Tr.node
    (724983712434150254267200703853849919466564563328852076002521) branch1410 branch949) (Tr.node
    (0) branch1129 branch672))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720192863658476951342759311959318038351092829004007573824089`. -/
def branch1598 : Tr ℤ :=
  (Tr.node (720192863658476951342759311959318038351092829004007573824089) (Tr.node
    (722858386031023611531204401995057036927684406544047789654329) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1599 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720716047546634615706882581442222025048396122403897425159028) .nil .nil)
    (Tr.node (0) (Tr.node (719538787362260171239052974927813574475697596210485534221640) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1600 : Tr ℤ :=
  (Tr.node (0) (Tr.node (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch1598 branch1034)
    (Tr.node (0) branch1319 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch951) (Tr.node
    (0) branch1221 branch765))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1035)
    (Tr.node (0) branch1222 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch952) (Tr.node
    (0) branch1131 branch1599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `721640339908462180076121389755085479918088811999960273336835`. -/
def branch1601 : Tr ℤ :=
  (Tr.node (721640339908462180076121389755085479918088811999960273336835) (Tr.node
    (720896590419465256310767173693561911496796787661492778733343) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1602 : Tr ℤ :=
  (Tr.node (0) (Tr.node (717285486649009790214845797662851073431720425320960697424154) .nil .nil)
    (Tr.node (0) (Tr.node (723149476592752123182153919983533492417850312359994448617579) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `739321789321789321789321789322817099567099567099567099567099`. -/
def branch1603 : Tr ℤ :=
  (Tr.node (739321789321789321789321789322817099567099567099567099567099) (Tr.node
    (705928566161395277023221564884038771522470539834922658990500) (Tr.node
    (718342327709101072153883224436413999359453196321293575431437) (Tr.node
    (715981835166710667408177117307759049055699847080693124253770) branch1601 branch1133)
    (Tr.node (0) branch1321 branch860)) (Tr.node (0) (Tr.node
    (719286256184420436331892503478103102188052211010662325293405) branch1415 branch954) (Tr.node
    (0) branch1224 branch768))) (Tr.node (0) (Tr.node
    (733132043169163127838433181955962903063570847064075947777735) (Tr.node
    (723254274775926342165280239916122990291855438732033859271595) branch1509 branch1037)
    (Tr.node (0) branch1322 branch769)) (Tr.node (0) (Tr.node
    (721652738457327918813196124354019497866496804954655784179320) branch1416 branch955) (Tr.node
    (0) branch1134 branch1602))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1604 : Tr ℤ :=
  (Tr.node (0) (Tr.node (719619715592056861143858377043477088212337931079523795892940) .nil .nil)
    (Tr.node (0) (Tr.node (720621959366131098806747407545380751601431355250178920924343) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1605 : Tr ℤ :=
  (Tr.node (0) (Tr.node (750153678307703075504933090073307899656816065484796134950932) (Tr.node
    (715217292629627651931992316182492886536405424506229903179760) (Tr.node
    (728486244694298127973477232252506386426253106973437432013236) branch1511 branch1039)
    (Tr.node (0) branch1324 branch862)) (Tr.node (0) (Tr.node
    (728534927587637588744262877996533512693957752664803257011241) branch1418 branch957) (Tr.node
    (0) branch1226 branch679))) (Tr.node (0) (Tr.node
    (702772090416540082779818200234529153933904119232906951301819) (Tr.node
    (708802650118214095749922055327729810870390614283349731181458) branch1512 branch1040)
    (Tr.node (0) branch1227 branch771)) (Tr.node (0) (Tr.node
    (720929172277163004500460313744266788466082469280017346750769) branch1419 branch863) (Tr.node
    (0) branch1136 branch1604))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720891178017338132043673714850088814007334566244373833998098`. -/
def branch1606 : Tr ℤ :=
  (Tr.node (720891178017338132043673714850088814007334566244373833998098) (Tr.node
    (722761955856841254877152670585743226416906337601793086454343) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1607 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720626646028211166825325018300063781719133818728483345076276) .nil .nil)
    (Tr.node (0) (Tr.node (721347916744210382350390118080917602527824406297792713647586) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch1608 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) branch1606 branch1138)
    (Tr.node (0) branch1326 branch865)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) branch1514 branch959) (Tr.node
    (0) branch1229 branch773))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) branch1515 branch1042)
    (Tr.node (0) branch1327 branch866)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) branch1421 branch960) (Tr.node
    (0) branch1139 branch1607))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `720548447657753041333654348630069170083402563059543971235831`. -/
def branch1609 : Tr ℤ :=
  (Tr.node (720548447657753041333654348630069170083402563059543971235831) (Tr.node
    (720972156808844938304960857348584079558899770817311434071109) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1610 : Tr ℤ :=
  (Tr.node (0) (Tr.node (717282901792391416126948808112819932077345287188294808583874) .nil .nil)
    (Tr.node (0) (Tr.node (720545141718495665534384457886487789887969276210571616437163) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1611 : Tr ℤ :=
  (Tr.node (0) (Tr.node (713546535450560218362075947216242423466339875008605658760455) (Tr.node
    (728736723870839760406596653084136704446277621038472777693408) (Tr.node
    (723114073614890206460292561173125981621506196963369527208488) branch1609 branch1044)
    (Tr.node (0) branch1329 branch868)) (Tr.node (0) (Tr.node
    (721731954950920116609129998128224027051346377209828185241702) branch1423 branch962) (Tr.node
    (0) branch1231 branch775))) (Tr.node (0) (Tr.node
    (718938632898872038795984742717049079874882691790426877242800) (Tr.node
    (716604407993973288136517593653291216235141011177402366599537) branch1517 branch1045)
    (Tr.node (0) branch1232 branch776)) (Tr.node (0) (Tr.node
    (711789256266113230928921558683026127723869940042794124751229) branch1424 branch869) (Tr.node
    (0) branch1141 branch1610))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `718069952695134262919164939907386014042687476305037674832582`. -/
def branch1612 : Tr ℤ :=
  (Tr.node (718069952695134262919164939907386014042687476305037674832582) (Tr.node
    (722136322207020930506117482404188158759430689971508449072901) .nil .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1613 : Tr ℤ :=
  (Tr.node (0) (Tr.node (719321818354951772594974839801055356500936780329223248167702) .nil .nil)
    (Tr.node (0) (Tr.node (721343927973216868669762398237872520339150208948055269632378) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `724801587301587301587301587302420634920634920634920634920634`. -/
def branch1614 : Tr ℤ :=
  (Tr.node (724801587301587301587301587302420634920634920634920634920634) (Tr.node
    (724447084679913795541740083402557290040989058353441177509019) (Tr.node
    (706469164804121336963027010683847117966047865954916524546504) (Tr.node
    (721001575336928219766626747333234734017697773951512710899184) branch1612 branch1143)
    (Tr.node (0) branch1331 branch871)) (Tr.node (0) (Tr.node
    (723661876799933655745755366571369896586922054659436221887997) branch1426 branch964) (Tr.node
    (0) branch1234 branch778))) (Tr.node (0) (Tr.node
    (717789003575817536940822700502187188671883383161189768269767) (Tr.node
    (715435021195781509884490342163106034618821543187851670420448) branch1519 branch1047)
    (Tr.node (0) branch1235 branch779)) (Tr.node (0) (Tr.node
    (732982103536692998178275489433494894691893630351481181004718) branch1427 branch965) (Tr.node
    (0) branch1144 branch1613))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1615 : Tr ℤ :=
  (Tr.node (0) (Tr.node (720622075051698577185888018191862736092809972705855126316762) .nil .nil)
    (Tr.node (0) (Tr.node (721293661238780765619378082768673735560911256982882948762461) .nil
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1616 : Tr ℤ :=
  (Tr.node (0) (Tr.node (726490353328588622706269765094339478604184486537427713898301) (Tr.node
    (728794786913713783283345545761066581741937575342818304267652) (Tr.node
    (732965577709209152277156508897514232922822610941811482117483) branch1521 branch1049)
    (Tr.node (0) branch1333 branch873)) (Tr.node (0) (Tr.node
    (718810872927977414761027864347677079960391723822679236496348) branch1429 branch967) (Tr.node
    (0) branch1237 branch689))) (Tr.node (0) (Tr.node
    (722237202850402516642252062668462950230200415529203247598117) (Tr.node
    (716436653845967823503649809055517599470679214571950019781748) branch1522 branch1050)
    (Tr.node (0) branch1238 branch781)) (Tr.node (0) (Tr.node
    (709868174204653031789107605342991799716685376102972435318770) branch1334 branch874) (Tr.node
    (0) branch1146 branch1615))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `762673437673437673437673437674751165501165501165501165501166`. -/
def branch1617 : Tr ℤ :=
  (Tr.node (762673437673437673437673437674751165501165501165501165501166) (Tr.node
    (725126933247693397804100966453106557966550087362746048882856) (Tr.node
    (730361156704467126720026855124053722585171022501142077081272) (Tr.node
    (713981835166710667408177117307799049055699847080693124253770) branch1606 branch1138)
    (Tr.node (0) branch1326 branch865)) (Tr.node (0) (Tr.node
    (713353344499894054037608481440196684177299522838619314540716) branch1514 branch959) (Tr.node
    (0) branch1229 branch773))) (Tr.node (0) (Tr.node
    (714249768036887995563300906823503908354576138069366953068739) (Tr.node
    (731098151346001274392052986559262872860035601889673515382940) branch1515 branch1042)
    (Tr.node (0) branch1327 branch866)) (Tr.node (0) (Tr.node
    (715078329603044359978886599275642640985551905101003974736699) branch1421 branch960) (Tr.node
    (0) branch1139 branch683))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `780357142857142857142857142857976190476190476190476190476190`. -/
def branch1618 : Tr ℤ :=
  (Tr.node (780357142857142857142857142857976190476190476190476190476190) (Tr.node
    (734447084679913795541740083402357290040989058353441177509019) (Tr.node
    (717040087850373330583441683730041854808153129112811261388610) (Tr.node
    (719681556971455308839170365331380509958928260636544850476779) branch1598 branch1034)
    (Tr.node (0) branch1319 branch858)) (Tr.node (0) (Tr.node
    (714721513551923781558401291336252558646368445536141223314506) branch1412 branch951) (Tr.node
    (0) branch1221 branch765))) (Tr.node (0) (Tr.node
    (702822119660648274256430729478907865460641961760223162828558) (Tr.node
    (724442820438490214043309351676185484068951073498860345270409) branch1507 branch1035)
    (Tr.node (0) branch1222 branch766)) (Tr.node (0) (Tr.node
    (722343220630157013246944234350478217040564878193533005276914) branch1413 branch952) (Tr.node
    (0) branch1131 branch1599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch1619 : Tr ℤ :=
  (Tr.node (0) (Tr.node (717113291107051422486368405449796969459742772230990482774278) .nil .nil)
    (Tr.node (0) (Tr.node (722468208243919876021646379773806484098922952889315697300473) .nil
    .nil) .nil))

end TernaryGoldbach.MinorArcs.SmallG2
