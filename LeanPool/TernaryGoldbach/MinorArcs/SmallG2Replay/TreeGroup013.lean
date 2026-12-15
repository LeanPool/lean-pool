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
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-973462301587301587301587304`. -/
def branch7020 : Tr ℤ :=
  (Tr.node (-973462301587301587301587304) (Tr.node (-502558479532163742690058480) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) (Tr.node (0) branch6220 .nil)) (Tr.node (0)
    (Tr.node (308641975308641975308641975) .nil .nil) (Tr.node (0) branch5228 .nil))) (Tr.node
    (0) (Tr.node (-526685393258426966292134832) (Tr.node (-198412698412698412698412698) .nil
    .nil) (Tr.node (0) branch5805 .nil)) (Tr.node (0) (Tr.node (-408496732026143790849673202)
    .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `136314067611777535441657579`. -/
def branch7021 : Tr ℤ :=
  (Tr.node (136314067611777535441657579) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7022 : Tr ℤ :=
  (Tr.node (0) (Tr.node (789141414141414141414141415) (Tr.node (422297297297297297297297298)
    (Tr.node (-268240343347639484978540772) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) branch7021 .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (534188034188034188034188035) (Tr.node (258799171842650103519668737) .nil .nil)
    (Tr.node (0) branch5425 .nil)) (Tr.node (0) (Tr.node (298566878980891719745222930) branch6407
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7023 : Tr ℤ :=
  (Tr.node (0) (Tr.node (527033730158730158730158734) (Tr.node (-434027777777777777777777777)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5808 .nil)) (Tr.node (0)
    (Tr.node (0) branch6156 .nil) (Tr.node (0) branch4834 .nil))) (Tr.node (0) (Tr.node
    (-560897435897435897435897436) .nil (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node
    (-363372093023255813953488372) branch6410 .nil) (Tr.node (0) branch4429 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7024 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2004727487422520434987250901) (Tr.node (1696077288978392543757569228)
    (Tr.node (-955274470899470899470899473) branch6806 branch7012) (Tr.node (0) branch6807
    branch7013)) (Tr.node (0) (Tr.node (0) branch6808 branch6603) (Tr.node (0) branch6809
    branch7015))) (Tr.node (0) (Tr.node (-1447520392095569365118950661) (Tr.node (0) branch6811
    branch7017) (Tr.node (0) branch6608 branch7019)) (Tr.node (0) (Tr.node
    (1467808681154545816199951541) branch7020 branch7022) (Tr.node (0) branch6611 branch7023))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7025 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047620) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) .nil .nil) (Tr.node (0) branch6023 .nil)) (Tr.node (0)
    (Tr.node (336927223719676549865229110) branch6871 .nil) (Tr.node (0) branch5041 .nil)))
    (Tr.node (0) (Tr.node (450102880658436213991769548) (Tr.node (162760416666666666666666666)
    .nil .nil) (Tr.node (0) branch5624 .nil)) (Tr.node (0) (Tr.node (318877551020408163265306122)
    .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111706881143878462913315460`. -/
def branch7026 : Tr ℤ :=
  (Tr.node (111706881143878462913315460) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7027 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (448564593301435406698564593) (Tr.node
    (205930807248764415156507413) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318066157760814249363867684) branch7026 .nil) (Tr.node (0) branch4840 .nil))) (Tr.node (0)
    (Tr.node (496031746031746031746031747) (Tr.node (308641975308641975308641975) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (356125356125356125356125356) branch6418 .nil) (Tr.node (0)
    branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `875904159132007233273056059`. -/
def branch7028 : Tr ℤ :=
  (Tr.node (875904159132007233273056059) (Tr.node (-465785907859078590785907860) (Tr.node (0)
    (Tr.node (205254515599343185550082101) .nil .nil) (Tr.node (0) branch5157 .nil)) (Tr.node (0)
    (Tr.node (288018433179723502304147465) .nil .nil) (Tr.node (0) branch5236 .nil))) (Tr.node
    (0) (Tr.node (-372023809523809523809523810) (Tr.node (211505922165820642978003384) .nil .nil)
    (Tr.node (0) branch5816 .nil)) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil)
    (Tr.node (0) branch4842 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-145518044237485448195576251`. -/
def branch7029 : Tr ℤ :=
  (Tr.node (-145518044237485448195576251) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7030 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-629578754578754578754578756) (Tr.node (400641025641025641025641026)
    (Tr.node (252525252525252525252525252) .nil .nil) (Tr.node (0) branch6026 .nil)) (Tr.node (0)
    (Tr.node (0) branch7029 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node
    (-434027777777777777777777778) (Tr.node (287356321839080459770114942) .nil .nil) (Tr.node (0)
    branch4686 .nil)) (Tr.node (0) (Tr.node (316722972972972972972972973) branch6616 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7031 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-398936170212765957446808510) (Tr.node
    (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-344352617079889807162534435) .nil .nil) (Tr.node (0) branch5239 .nil))) (Tr.node (0)
    (Tr.node (-426413255360623781676413256) (Tr.node (243664717348927875243664717) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (313283208020050125313283208) branch6618 .nil) (Tr.node (0)
    branch4654 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `135722041259500542888165038`. -/
def branch7032 : Tr ℤ :=
  (Tr.node (135722041259500542888165038) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7033 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-625000000000000000000000002) (Tr.node (461254612546125461254612546)
    (Tr.node (-272331154684095860566448801) .nil .nil) (Tr.node (0) branch6028 .nil)) (Tr.node
    (0) (Tr.node (-377643504531722054380664652) branch7032 .nil) (Tr.node (0) branch4844 .nil)))
    (Tr.node (0) (Tr.node (476579520697167755991285404) .nil (Tr.node (0) branch5285 .nil))
    (Tr.node (0) (Tr.node (-252016129032258064516129032) branch5839 .nil) (Tr.node (0) branch4441
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `110132158590308370044052863`. -/
def branch7034 : Tr ℤ :=
  (Tr.node (110132158590308370044052863) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7035 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-702711640211640211640211641) (Tr.node (387396694214876033057851239)
    .nil (Tr.node (0) branch6031 .nil)) (Tr.node (0) (Tr.node (-368731563421828908554572271)
    branch7034 .nil) (Tr.node (0) branch5045 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0) (Tr.node
    (340599455040871934604904632) branch5880 .nil) (Tr.node (0) branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2040452047887106661820810402`. -/
def branch7036 : Tr ℤ :=
  (Tr.node (-2040452047887106661820810402) (Tr.node (2678596783417324749307457509) (Tr.node
    (1853215433716164710316757103) (Tr.node (1252480158730158730158730160) branch6816 branch6613)
    (Tr.node (0) branch6818 branch6819)) (Tr.node (0) (Tr.node (1355981519659363462419489589)
    branch6820 branch7025) (Tr.node (0) branch6822 branch7027))) (Tr.node (0) (Tr.node
    (1937786963337081516781240483) (Tr.node (1097282347282347282347282351) branch7028 branch7030)
    (Tr.node (0) branch7031 branch7033)) (Tr.node (0) (Tr.node (-995748442078081967278643179)
    branch6825 branch7035) (Tr.node (0) branch6826 branch6828))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7037 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-616039426523297491039426524) (Tr.node (-390625000000000000000000000)
    (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node
    (0) (Tr.node (-358166189111747851002865329) branch6425 .nil) (Tr.node (0) branch5048 .nil)))
    (Tr.node (0) (Tr.node (496031746031746031746031746) .nil (Tr.node (0) branch5634 .nil))
    (Tr.node (0) (Tr.node (315656565656565656565656565) .nil .nil) (Tr.node (0) branch4657
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-665784832451499118165784835`. -/
def branch7038 : Tr ℤ :=
  (Tr.node (-665784832451499118165784835) (Tr.node (481442577030812324929971990) (Tr.node
    (328947368421052631578947369) (Tr.node (-253549695740365111561866125) .nil .nil) (Tr.node (0)
    branch6233 .nil)) (Tr.node (0) (Tr.node (-223214285714285714285714285) .nil .nil) (Tr.node
    (0) branch5246 .nil))) (Tr.node (0) (Tr.node (541125541125541125541125541) (Tr.node
    (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5636 .nil)) (Tr.node (0) (Tr.node
    (396825396825396825396825396) branch6831 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7039 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-785383597883597883597883599) (Tr.node (416666666666666666666666667)
    (Tr.node (203252032520325203252032520) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (-375375375375375375375375375) .nil .nil) (Tr.node (0) branch5050 .nil))) (Tr.node
    (0) (Tr.node (0) .nil (Tr.node (0) branch5441 .nil)) (Tr.node (0) (Tr.node (0) branch6430
    .nil) (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-146541617819460726846424384`. -/
def branch7040 : Tr ℤ :=
  (Tr.node (-146541617819460726846424384) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7041 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047619) (Tr.node (405844155844155844155844156) .nil
    (Tr.node (0) branch6037 .nil)) (Tr.node (0) (Tr.node (0) branch7040 .nil) .nil)) (Tr.node (0)
    (Tr.node (523450586264656616415410385) (Tr.node (297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node (281531531531531531531531532) branch6626
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `984071869488536155202821872`. -/
def branch7042 : Tr ℤ :=
  (Tr.node (984071869488536155202821872) (Tr.node (655864197530864197530864198) (Tr.node
    (-409388646288209606986899564) .nil (Tr.node (0) branch6237 .nil)) (Tr.node (0) (Tr.node
    (291375291375291375291375291) .nil .nil) (Tr.node (0) branch5249 .nil))) (Tr.node (0)
    (Tr.node (-441919191919191919191919192) (Tr.node (-234962406015037593984962406) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch5856 .nil) (Tr.node (0)
    branch4662 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063493`. -/
def branch7043 : Tr ℤ :=
  (Tr.node (-992063492063492063492063493) (Tr.node (-473484848484848484848484849) (Tr.node
    (343406593406593406593406593) (Tr.node (216262975778546712802768166) .nil .nil) (Tr.node (0)
    branch6240 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5066 .nil))) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (-283446712018140589569160997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-399361022364217252396166134) branch6838 .nil) (Tr.node (0) branch4651
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-90975254730713245997088791`. -/
def branch7044 : Tr ℤ :=
  (Tr.node (-90975254730713245997088791) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7045 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (359195402298850574712643678) (Tr.node
    (-182215743440233236151603498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) branch7044 .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0)
    (Tr.node (-476579520697167755991285404) (Tr.node (-305623471882640586797066014) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch6629 .nil) (Tr.node (0)
    branch4452 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1018217893217893217893217895`. -/
def branch7046 : Tr ℤ :=
  (Tr.node (1018217893217893217893217895) (Tr.node (-545634920634920634920634922) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) .nil .nil) (Tr.node (0) branch5244 .nil)) (Tr.node
    (0) (Tr.node (-346260387811634349030470914) .nil .nil) (Tr.node (0) branch5252 .nil)))
    (Tr.node (0) (Tr.node (375859106529209621993127148) (Tr.node (-200320512820512820512820512)
    .nil .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4664 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-147232037691401648998822143`. -/
def branch7047 : Tr ℤ :=
  (Tr.node (-147232037691401648998822143) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7048 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-707304526748971193415637861) (Tr.node (448028673835125448028673835)
    (Tr.node (-268817204301075268817204301) .nil .nil) (Tr.node (0) branch5532 .nil)) (Tr.node
    (0) (Tr.node (0) branch7047 .nil) .nil)) (Tr.node (0) (Tr.node (470430107526881720430107528)
    (Tr.node (233644859813084112149532710) .nil .nil) (Tr.node (0) branch5447 .nil)) (Tr.node (0)
    (Tr.node (328947368421052631578947369) branch6300 .nil) (Tr.node (0) branch4456 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7049 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795361247947454844006568146) (Tr.node (-485751295336787564766839378)
    .nil (Tr.node (0) branch5832 .nil)) (Tr.node (0) (Tr.node (365497076023391812865497076)
    branch6843 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node
    (-565245478036175710594315246) (Tr.node (-324675324675324675324675324) .nil .nil) (Tr.node
    (0) branch5449 .nil)) (Tr.node (0) (Tr.node (-301932367149758454106280193) branch6438 .nil)
    (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7050 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2955678011307896208164012764) (Tr.node (-1263353385594472181908514679)
    (Tr.node (-1513930224867724867724867728) branch6830 branch7037) (Tr.node (0) branch7038
    branch7039)) (Tr.node (0) (Tr.node (-1036196642399649918446910930) branch6834 branch7041)
    (Tr.node (0) branch7042 branch6837))) (Tr.node (0) (Tr.node (-1679857392703819828716193602)
    (Tr.node (-927579365079365079365079367) branch7043 branch7045) (Tr.node (0) branch7046
    branch6631)) (Tr.node (0) (Tr.node (0) branch6841 branch7048) (Tr.node (0) branch6632
    branch7049))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-147492625368731563421828908`. -/
def branch7051 : Tr ℤ :=
  (Tr.node (-147492625368731563421828908) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7052 : Tr ℤ :=
  (Tr.node (0) (Tr.node (813802083333333333333333334) (Tr.node (-390625000000000000000000000)
    (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch6049 .nil)) (Tr.node (0)
    (Tr.node (-372578241430700447093889716) branch7051 .nil) (Tr.node (0) branch4878 .nil)))
    (Tr.node (0) (Tr.node (479714912280701754385964913) .nil .nil) (Tr.node (0) (Tr.node
    (318877551020408163265306122) branch6443 .nil) (Tr.node (0) branch4462 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `109553023663453111305872042`. -/
def branch7053 : Tr ℤ :=
  (Tr.node (109553023663453111305872042) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7054 : Tr ℤ :=
  (Tr.node (0) (Tr.node (756766381766381766381766382) (Tr.node (-435034802784222737819025522)
    .nil .nil) (Tr.node (0) (Tr.node (350140056022408963585434173) branch7053 .nil) (Tr.node (0)
    branch4977 .nil))) (Tr.node (0) (Tr.node (419061302681992337164750958) (Tr.node
    (-306748466257668711656441717) .nil .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0)
    (Tr.node (-277777777777777777777777777) branch6273 .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7055 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-655594405594405594405594407) (Tr.node (-347222222222222222222222222)
    (Tr.node (-274423710208562019758507135) .nil .nil) (Tr.node (0) branch5839 .nil)) (Tr.node
    (0) (Tr.node (0) branch5760 .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node (0)
    (Tr.node (306372549019607843137254901) .nil .nil) (Tr.node (0) branch5454 .nil)) (Tr.node (0)
    (Tr.node (0) branch6445 .nil) (Tr.node (0) branch4467 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7056 : Tr ℤ :=
  (Tr.node (0) (Tr.node (578703703703703703703703705) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) .nil .nil) (Tr.node (0) branch6053 .nil)) (Tr.node (0)
    (Tr.node (314070351758793969849246231) .nil .nil) (Tr.node (0) branch5063 .nil))) (Tr.node
    (0) (Tr.node (426413255360623781676413256) (Tr.node (227686703096539162112932604) .nil .nil)
    (Tr.node (0) branch4510 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687831) .nil
    .nil) (Tr.node (0) branch4675 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-688742930122240467068053278`. -/
def branch7057 : Tr ℤ :=
  (Tr.node (-688742930122240467068053278) (Tr.node (-532945736434108527131782947) (Tr.node
    (347222222222222222222222222) (Tr.node (-254323499491353001017293997) .nil .nil) (Tr.node (0)
    branch6254 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4732 .nil))) (Tr.node (0) (Tr.node
    (454876273653566229985443960) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch6639 .nil)
    (Tr.node (0) branch4677 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-102627257799671592775041050`. -/
def branch7058 : Tr ℤ :=
  (Tr.node (-102627257799671592775041050) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7059 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-460687960687960687960687961) .nil (Tr.node (0) branch5640
    .nil)) (Tr.node (0) (Tr.node (344352617079889807162534435) branch7058 .nil) (Tr.node (0)
    branch4573 .nil))) (Tr.node (0) (Tr.node (558035714285714285714285715) (Tr.node
    (-316055625790139064475347661) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-325520833333333333333333333) branch5813 .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7060 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1425019402887385819098402268) (Tr.node (1714840364198133621692518939)
    (Tr.node (-909785210380448475686570927) branch6442 branch6634) (Tr.node (0) branch6846
    branch7052)) (Tr.node (0) (Tr.node (1501873897707231040564373900) branch6849 branch7054)
    (Tr.node (0) branch6850 branch7055))) (Tr.node (0) (Tr.node (1913218458450727928977632937)
    (Tr.node (1154614435864435864435864440) branch6852 branch7056) (Tr.node (0) branch7057
    branch7059)) (Tr.node (0) (Tr.node (1493595988867370446317814743) branch6854 branch6855)
    (Tr.node (0) branch6856 branch6857))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `108790252393385552654482158`. -/
def branch7061 : Tr ℤ :=
  (Tr.node (108790252393385552654482158) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7062 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (-183823529411764705882352941) .nil .nil) (Tr.node (0) branch6058 .nil)) (Tr.node (0)
    (Tr.node (-270562770562770562770562770) branch7061 .nil) (Tr.node (0) branch4501 .nil)))
    (Tr.node (0) (Tr.node (-462962962962962962962962963) (Tr.node (-302297460701330108827085852)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (328083989501312335958005249) branch6646 .nil)
    (Tr.node (0) branch4682 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-147841513897102306327616794`. -/
def branch7063 : Tr ℤ :=
  (Tr.node (-147841513897102306327616794) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7064 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-604838709677419354838709679) (Tr.node (434027777777777777777777778)
    (Tr.node (-270855904658721560130010834) .nil .nil) (Tr.node (0) branch6060 .nil)) (Tr.node
    (0) (Tr.node (-244140625000000000000000000) branch7063 .nil) (Tr.node (0) branch4528 .nil)))
    (Tr.node (0) (Tr.node (-496031746031746031746031746) .nil (Tr.node (0) branch5461 .nil))
    (Tr.node (0) (Tr.node (289351851851851851851851852) branch5265 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-146455770357352079671939074`. -/
def branch7065 : Tr ℤ :=
  (Tr.node (-146455770357352079671939074) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7066 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-670077972709551656920077973) (Tr.node (438596491228070175438596491)
    (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0) branch6063 .nil)) (Tr.node (0)
    (Tr.node (-366032210834553440702781844) branch7065 .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch4651 .nil)) (Tr.node (0) (Tr.node (294811320754716981132075471) branch6650 .nil)
    (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7067 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-471536351165980795610425242) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) .nil .nil) (Tr.node (0) branch6263 .nil)) (Tr.node (0)
    (Tr.node (-331125827814569536423841059) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-505390835579514824797843666) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch5682 .nil)) (Tr.node (0) (Tr.node (378787878787878787878787878) branch6176 .nil)
    (Tr.node (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7068 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539683) (Tr.node (411184210526315789473684211)
    (Tr.node (230627306273062730627306273) .nil .nil) (Tr.node (0) branch6065 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5076 .nil))) (Tr.node (0) (Tr.node (508130081300813008130081300) .nil
    (Tr.node (0) branch5663 .nil)) (Tr.node (0) (Tr.node (-333037300177619893428063943)
    branch5422 .nil) (Tr.node (0) branch4482 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7069 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-637755102040816326530612247) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (-289351851851851851851851851) branch6049 .nil) (Tr.node (0) branch4885 .nil)))
    (Tr.node (0) (Tr.node (461497890295358649789029536) (Tr.node (238095238095238095238095238)
    .nil .nil) (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node (322164948453608247422680413)
    .nil .nil) (Tr.node (0) branch4485 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `863921957671957671957671960`. -/
def branch7070 : Tr ℤ :=
  (Tr.node (863921957671957671957671960) (Tr.node (-504772393538913362701908958) (Tr.node
    (-388198757763975155279503106) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) .nil .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-473484848484848484848484848) (Tr.node
    (-288350634371395617070357554) .nil .nil) (Tr.node (0) branch5856 .nil)) (Tr.node (0)
    (Tr.node (357142857142857142857142857) branch6425 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7071 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-579334787350054525627044712) (Tr.node (-372023809523809523809523810)
    (Tr.node (231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (291375291375291375291375291) branch5449 .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-324254215304798962386511024) .nil .nil) (Tr.node (0) branch5471
    .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch5930 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7072 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1997968385126366751983146406) (Tr.node (-1106333242565400019968340416)
    (Tr.node (1114349096119929453262786600) branch6860 branch7062) (Tr.node (0) branch6261
    branch7064)) (Tr.node (0) (Tr.node (0) branch6862 branch7066) (Tr.node (0) branch6652
    branch6864))) (Tr.node (0) (Tr.node (0) (Tr.node (1302496693121693121693121695) branch7067
    branch7068) (Tr.node (0) branch6460 branch7069)) (Tr.node (0) (Tr.node
    (-932288784732393754950145931) branch7070 branch6462) (Tr.node (0) branch6657 branch7071))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-144927536231884057971014492`. -/
def branch7073 : Tr ℤ :=
  (Tr.node (-144927536231884057971014492) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7074 : Tr ℤ :=
  (Tr.node (0) (Tr.node (685307017543859649122807018) (Tr.node (420875420875420875420875420)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-356633380884450784593437945) branch7073 .nil) .nil)) (Tr.node (0) (Tr.node
    (400641025641025641025641026) (Tr.node (165343915343915343915343915) .nil .nil) (Tr.node (0)
    branch5344 .nil)) (Tr.node (0) (Tr.node (312500000000000000000000000) branch6660 .nil)
    (Tr.node (0) branch4694 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-106112054329371816638370118`. -/
def branch7075 : Tr ℤ :=
  (Tr.node (-106112054329371816638370118) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7076 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737847222222222222222222222) (Tr.node (418526785714285714285714286)
    .nil (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node (0) branch7075 .nil) (Tr.node (0)
    branch5081 .nil))) (Tr.node (0) (Tr.node (476579520697167755991285404) (Tr.node
    (-313676286072772898368883312) .nil .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0)
    (Tr.node (-300480769230769230769230769) branch5449 .nil) (Tr.node (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `121832358674463937621832358`. -/
def branch7077 : Tr ℤ :=
  (Tr.node (121832358674463937621832358) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7078 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-662331406551059730250481697) (Tr.node (0) (Tr.node
    (257201646090534979423868312) .nil .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch7077 .nil) (Tr.node (0) branch5084 .nil))) (Tr.node (0)
    (Tr.node (518242122719734660033167496) (Tr.node (-307503075030750307503075030) .nil .nil)
    (Tr.node (0) branch5479 .nil)) (Tr.node (0) (Tr.node (315656565656565656565656565) branch6663
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `141242937853107344632768361`. -/
def branch7079 : Tr ℤ :=
  (Tr.node (141242937853107344632768361) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7080 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-664893617021276595744680853) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5865 .nil)) (Tr.node (0) (Tr.node
    (334224598930481283422459893) branch7079 .nil) (Tr.node (0) branch4895 .nil))) (Tr.node (0)
    (Tr.node (0) .nil (Tr.node (0) branch5482 .nil)) (Tr.node (0) (Tr.node
    (-357142857142857142857142857) branch6470 .nil) (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-648656898656898656898656899`. -/
def branch7081 : Tr ℤ :=
  (Tr.node (-648656898656898656898656899) (Tr.node (424382716049382716049382717) (Tr.node
    (-374251497005988023952095808) (Tr.node (-246791707798617966436327739) .nil .nil) (Tr.node
    (0) branch5760 .nil)) (Tr.node (0) (Tr.node (247524752475247524752475247) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-434027777777777777777777777) (Tr.node (-282485875706214689265536723)
    .nil .nil) (Tr.node (0) branch5867 .nil)) (Tr.node (0) (Tr.node (330687830687830687830687830)
    branch6875 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `982490949596212754107490951`. -/
def branch7082 : Tr ℤ :=
  (Tr.node (982490949596212754107490951) (Tr.node (502558479532163742690058480) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) (Tr.node (0) branch6273 .nil)) (Tr.node
    (0) (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4686 .nil)))
    (Tr.node (0) (Tr.node (405092592592592592592592593) .nil (Tr.node (0) branch5275 .nil))
    (Tr.node (0) (Tr.node (-325520833333333333333333333) branch6668 .nil) (Tr.node (0) branch4703
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7083 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604939) (Tr.node (-462962962962962962962962963)
    (Tr.node (257731958762886597938144329) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch6425 .nil) (Tr.node (0) branch4897 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-351782363977485928705440900) branch6174 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `806051587301587301587301589`. -/
def branch7084 : Tr ℤ :=
  (Tr.node (806051587301587301587301589) (Tr.node (-588037634408602150537634408) (Tr.node
    (337230215827338129496402878) .nil (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node
    (-337381916329284750337381916) .nil .nil) (Tr.node (0) branch5292 .nil))) (Tr.node (0)
    (Tr.node (-525210084033613445378151261) .nil (Tr.node (0) branch5869 .nil)) (Tr.node (0)
    (Tr.node (-284090909090909090909090909) branch6878 .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-146972369194591416813639035`. -/
def branch7085 : Tr ℤ :=
  (Tr.node (-146972369194591416813639035) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7086 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-694444444444444444444444446) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch6083 .nil)) (Tr.node (0)
    (Tr.node (-369276218611521418020679468) branch7085 .nil) (Tr.node (0) branch5089 .nil)))
    (Tr.node (0) (Tr.node (-497724687144482366325369739) (Tr.node (-219298245614035087719298245)
    .nil .nil) (Tr.node (0) branch4891 .nil)) (Tr.node (0) (Tr.node (284090909090909090909090909)
    .nil .nil) (Tr.node (0) branch4495 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2497142055316112143132813652`. -/
def branch7087 : Tr ℤ :=
  (Tr.node (-2497142055316112143132813652) (Tr.node (2639769311749940801221755039) (Tr.node
    (1858037964580362241180954634) (Tr.node (0) branch6870 branch7074) (Tr.node (0) branch6872
    branch7076)) (Tr.node (0) (Tr.node (-1000185649308456326000185653) branch6873 branch7078)
    (Tr.node (0) branch6666 branch7080))) (Tr.node (0) (Tr.node (-1162069055712081683081288360)
    (Tr.node (-776804432464809823300389343) branch7081 branch6667) (Tr.node (0) branch7082
    branch7083)) (Tr.node (0) (Tr.node (0) branch7084 branch7086) (Tr.node (0) branch6672
    branch6474))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-145264381173736199883788495`. -/
def branch7088 : Tr ℤ :=
  (Tr.node (-145264381173736199883788495) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7089 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-619369369369369369369369371) (Tr.node (405844155844155844155844156)
    (Tr.node (253036437246963562753036437) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) branch7088 .nil) (Tr.node (0) branch4813 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-303030303030303030303030303) .nil .nil) (Tr.node (0) branch5678
    .nil)) (Tr.node (0) (Tr.node (0) branch5380 .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `844172545561434450323339215`. -/
def branch7090 : Tr ℤ :=
  (Tr.node (844172545561434450323339215) (Tr.node (0) (Tr.node (378024193548387096774193548)
    (Tr.node (-175070028011204481792717086) .nil .nil) (Tr.node (0) branch6278 .nil)) (Tr.node
    (0) (Tr.node (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5297 .nil)))
    (Tr.node (0) (Tr.node (368265993265993265993265994) (Tr.node (277777777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch6675 .nil) (Tr.node (0) branch4710 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7091 : Tr ℤ :=
  (Tr.node (0) (Tr.node (558035714285714285714285716) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch6070 .nil)) (Tr.node (0)
    (Tr.node (-375939849624060150375939849) branch6779 .nil) .nil)) (Tr.node (0) (Tr.node
    (-518979833926453143534994070) (Tr.node (-205592105263157894736842105) .nil .nil) (Tr.node
    (0) branch5223 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947369) branch6478 .nil)
    (Tr.node (0) branch4501 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `109938434476693051890941072`. -/
def branch7092 : Tr ℤ :=
  (Tr.node (109938434476693051890941072) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7093 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-441176470588235294117647059) (Tr.node
    (200000000000000000000000000) .nil .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0) (Tr.node
    (320512820512820512820512820) branch7092 .nil) (Tr.node (0) branch4942 .nil))) (Tr.node (0)
    (Tr.node (-491021324354657687991021325) (Tr.node (257201646090534979423868312) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch5768 .nil) (Tr.node (0)
    branch4503 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `850340136054421768707482994`. -/
def branch7094 : Tr ℤ :=
  (Tr.node (850340136054421768707482994) (Tr.node (0) (Tr.node (-377263581488933601609657948)
    (Tr.node (-154320987654320987654320987) .nil .nil) (Tr.node (0) branch5265 .nil)) (Tr.node
    (0) (Tr.node (-332005312084993359893758300) .nil .nil) (Tr.node (0) branch5302 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (262605042016806722689075630) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (0) branch6367 .nil) (Tr.node (0) branch4909 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7095 : Tr ℤ :=
  (Tr.node (0) (Tr.node (714869281045751633986928105) (Tr.node (432525951557093425605536332)
    (Tr.node (-264550264550264550264550264) .nil .nil) (Tr.node (0) branch6090 .nil)) (Tr.node
    (0) (Tr.node (-277777777777777777777777777) branch5436 .nil) (Tr.node (0) branch5098 .nil)))
    (Tr.node (0) (Tr.node (450102880658436213991769548) .nil (Tr.node (0) branch5682 .nil))
    (Tr.node (0) (Tr.node (-334224598930481283422459893) branch6679 .nil) (Tr.node (0) branch4505
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1045800264550264550264550265`. -/
def branch7096 : Tr ℤ :=
  (Tr.node (1045800264550264550264550265) (Tr.node (620039682539682539682539683) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) .nil .nil) (Tr.node (0) branch6288 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5304 .nil))) (Tr.node (0) (Tr.node (462962962962962962962962963)
    (Tr.node (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch5684 .nil)) (Tr.node
    (0) (Tr.node (-421585160202360876897133220) branch6174 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `134843581445523193096008629`. -/
def branch7097 : Tr ℤ :=
  (Tr.node (134843581445523193096008629) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7098 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-711697722567287784679089028) (Tr.node (-449640287769784172661870504)
    (Tr.node (224014336917562724014336917) .nil .nil) (Tr.node (0) branch6046 .nil)) (Tr.node (0)
    (Tr.node (0) branch7097 .nil) (Tr.node (0) branch5102 .nil))) (Tr.node (0) (Tr.node
    (434027777777777777777777777) (Tr.node (-312109862671660424469413233) .nil .nil) (Tr.node (0)
    branch5278 .nil)) (Tr.node (0) (Tr.node (-344036697247706422018348624) .nil .nil) (Tr.node
    (0) branch4510 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7099 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3102580052661026545206159329) (Tr.node (0) (Tr.node
    (-859353244221665274296853245) branch6477 branch7089) (Tr.node (0) branch7090 branch7091))
    (Tr.node (0) (Tr.node (-1061469731238665770116347784) branch6883 branch7093) (Tr.node (0)
    branch6884 branch6886))) (Tr.node (0) (Tr.node (-1646511826030880356895193072) (Tr.node
    (-1725777116402116402116402119) branch7094 branch7095) (Tr.node (0) branch7096 branch6682))
    (Tr.node (0) (Tr.node (-1094009990541091019559919086) branch6889 branch7098) (Tr.node (0)
    branch6684 branch6892))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-147449130050132704217045119`. -/
def branch7100 : Tr ℤ :=
  (Tr.node (-147449130050132704217045119) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7101 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (411184210526315789473684211) (Tr.node
    (-269541778975741239892183288) .nil .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) branch7100 .nil) (Tr.node (0) branch5108 .nil)))
    (Tr.node (0) (Tr.node (542534722222222222222222222) (Tr.node (297619047619047619047619047)
    .nil .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (330687830687830687830687831)
    branch6489 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7102 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-652896486229819563152896486) (Tr.node (0) .nil (Tr.node (0) branch6101
    .nil)) (Tr.node (0) (Tr.node (-363636363636363636363636363) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-480505216913783635365183966) (Tr.node (229779411764705882352941176) .nil .nil)
    (Tr.node (0) branch5691 .nil)) (Tr.node (0) (Tr.node (-335120643431635388739946380)
    branch4905 .nil) (Tr.node (0) branch4514 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7103 : Tr ℤ :=
  (Tr.node (0) (Tr.node (813802083333333333333333335) (Tr.node (-469336670838548185231539424)
    .nil (Tr.node (0) branch5894 .nil)) (Tr.node (0) (Tr.node (-381388253241800152555301296)
    branch5493 .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0) (Tr.node
    (-488281250000000000000000000) (Tr.node (295159386068476977567886658) .nil .nil) (Tr.node (0)
    branch5501 .nil)) (Tr.node (0) (Tr.node (-328947368421052631578947368) branch6491 .nil)
    (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7104 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-624432334241598546775658492) (Tr.node (372023809523809523809523810)
    (Tr.node (218722659667541557305336832) .nil .nil) (Tr.node (0) branch6104 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node (-496031746031746031746031746)
    (Tr.node (292397660818713450292397660) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-330396475770925110132158590) branch6098 .nil) (Tr.node (0) branch4724 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-684807256235827664399092973`. -/
def branch7105 : Tr ℤ :=
  (Tr.node (-684807256235827664399092973) (Tr.node (-620039682539682539682539683) (Tr.node
    (-297619047619047619047619047) .nil (Tr.node (0) branch6298 .nil)) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) (Tr.node (0) branch5316 .nil))) (Tr.node (0)
    (Tr.node (-424551188743328481319747696) (Tr.node (267094017094017094017094017) .nil .nil)
    (Tr.node (0) branch5695 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    branch6693 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7106 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328947368421052631578947368) branch6312 .nil) (Tr.node (0) branch5114
    .nil))) (Tr.node (0) (Tr.node (-521765056648777579010137150) (Tr.node
    (-196540880503144654088050314) .nil .nil) (Tr.node (0) branch4929 .nil)) (Tr.node (0)
    (Tr.node (-350140056022408963585434174) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2305076659832549096473236924`. -/
def branch7107 : Tr ℤ :=
  (Tr.node (-2305076659832549096473236924) (Tr.node (-1258372343874137970384278757) (Tr.node (0)
    (Tr.node (1230089836860670194003527338) branch6895 branch6687) (Tr.node (0) branch6688
    branch7101)) (Tr.node (0) (Tr.node (0) branch6898 branch7102) (Tr.node (0) branch6899
    branch7103))) (Tr.node (0) (Tr.node (1816675278128513921982412950) (Tr.node
    (1157407407407407407407407409) branch6901 branch7104) (Tr.node (0) branch7105 branch7106))
    (Tr.node (0) (Tr.node (-957935210100433284976922554) branch6903 branch6697) (Tr.node (0)
    branch6904 branch6905))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `141482739105829088851160158`. -/
def branch7108 : Tr ℤ :=
  (Tr.node (141482739105829088851160158) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7109 : Tr ℤ :=
  (Tr.node (0) (Tr.node (675154320987654320987654322) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) .nil .nil) (Tr.node (0) branch6109 .nil)) (Tr.node (0)
    (Tr.node (-357398141529664045746962115) branch7108 .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node (226449275362318840579710144)
    .nil .nil) (Tr.node (0) branch5701 .nil)) (Tr.node (0) (Tr.node (272925764192139737991266376)
    .nil .nil) (Tr.node (0) branch4730 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `82671957671957671957671957`. -/
def branch7110 : Tr ℤ :=
  (Tr.node (82671957671957671957671957) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7111 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (202922077922077922077922077) .nil .nil) (Tr.node (0) branch6112 .nil)) (Tr.node (0) (Tr.node
    (351617440225035161744022503) branch7110 .nil) (Tr.node (0) branch4918 .nil))) (Tr.node (0)
    (Tr.node (467414529914529914529914531) (Tr.node (-314267756128221244500314267) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-146412884333821376281112737`. -/
def branch7112 : Tr ℤ :=
  (Tr.node (-146412884333821376281112737) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7113 : Tr ℤ :=
  (Tr.node (0) (Tr.node (754830917874396135265700483) (Tr.node (-438596491228070175438596491)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) branch7112 .nil) (Tr.node (0)
    branch4560 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil
    .nil) (Tr.node (0) branch5508 .nil)) (Tr.node (0) (Tr.node (-337533753375337533753375338)
    branch6703 .nil) (Tr.node (0) branch4524 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-149209191286183228886899433`. -/
def branch7114 : Tr ℤ :=
  (Tr.node (-149209191286183228886899433) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7115 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-672043010752688172043010754) (Tr.node (-434027777777777777777777777)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0)
    (Tr.node (319284802043422733077905491) branch7114 .nil) .nil)) (Tr.node (0) (Tr.node
    (-545171339563862928348909658) (Tr.node (240384615384615384615384615) .nil .nil) (Tr.node (0)
    branch5515 .nil)) (Tr.node (0) (Tr.node (-279017857142857142857142857) branch6499 .nil)
    (Tr.node (0) branch4526 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `109265734265734265734265734`. -/
def branch7116 : Tr ℤ :=
  (Tr.node (109265734265734265734265734) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7117 : Tr ℤ :=
  (Tr.node (0) (Tr.node (737847222222222222222222222) (Tr.node (-430539609644087256027554535)
    .nil (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    branch7116 .nil) (Tr.node (0) branch5127 .nil))) (Tr.node (0) (Tr.node
    (-474254742547425474254742548) (Tr.node (292397660818713450292397660) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (332446808510638297872340425) branch6707 .nil) (Tr.node (0) branch4737
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7118 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) (Tr.node
    (-255232261357835630423685553) .nil .nil) (Tr.node (0) branch6312 .nil)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (405092592592592592592592593) (Tr.node (-182748538011695906432748538) .nil .nil) (Tr.node (0)
    branch4878 .nil)) (Tr.node (0) (Tr.node (-419815281276238455079764903) branch6176 .nil)
    (Tr.node (0) branch4739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-148500148500148500148500148`. -/
def branch7119 : Tr ℤ :=
  (Tr.node (-148500148500148500148500148) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7120 : Tr ℤ :=
  (Tr.node (0) (Tr.node (585937500000000000000000001) (Tr.node (-464684014869888475836431227)
    (Tr.node (238549618320610687022900763) .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node (0)
    (Tr.node (0) branch7119 .nil) (Tr.node (0) branch4929 .nil))) (Tr.node (0) (Tr.node
    (566123188405797101449275362) (Tr.node (306372549019607843137254901) .nil .nil) (Tr.node (0)
    branch5518 .nil)) (Tr.node (0) (Tr.node (0) branch6502 .nil) (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-727845577091808247587142061`. -/
def branch7121 : Tr ℤ :=
  (Tr.node (-727845577091808247587142061) (Tr.node (0) (Tr.node (-387797311271975180972078594)
    (Tr.node (188253012048192771084337349) .nil .nil) (Tr.node (0) branch6314 .nil)) (Tr.node (0)
    (Tr.node (-338066260987153482082488167) .nil .nil) (Tr.node (0) branch4764 .nil))) (Tr.node
    (0) (Tr.node (0) (Tr.node (-288184438040345821325648414) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-254065040650406504065040650) branch6916 .nil) (Tr.node (0) branch4741 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `128600823045267489711934156`. -/
def branch7122 : Tr ℤ :=
  (Tr.node (128600823045267489711934156) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7123 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-700815494393476044852191642) (Tr.node (-405844155844155844155844155)
    .nil (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (355618776671408250355618776)
    branch7122 .nil) (Tr.node (0) branch5130 .nil))) (Tr.node (0) (Tr.node
    (534188034188034188034188034) .nil (Tr.node (0) branch5521 .nil)) (Tr.node (0) (Tr.node
    (312500000000000000000000000) branch6504 .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7124 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1086218092700574565059825134) (Tr.node
    (1165674603174603174603174606) branch6908 branch7109) (Tr.node (0) branch6910 branch7111))
    (Tr.node (0) (Tr.node (-1137302067429109171395922759) branch6912 branch7113) (Tr.node (0)
    branch6706 branch7115))) (Tr.node (0) (Tr.node (2117725326746307804265792219) (Tr.node
    (1232205845301083396321491562) branch6915 branch7117) (Tr.node (0) branch7118 branch7120))
    (Tr.node (0) (Tr.node (1509096980930862509809878237) branch7121 branch7123) (Tr.node (0)
    branch6711 branch6507))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7125 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-604661389621811785400175903) (Tr.node (388198757763975155279503106)
    (Tr.node (228102189781021897810218978) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (192901234567901234567901234) .nil .nil) (Tr.node (0) branch5135 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (289351851851851851851851851) .nil .nil) (Tr.node (0) branch5711 .nil))
    (Tr.node (0) (Tr.node (-326939843068875326939843069) branch6713 .nil) (Tr.node (0) branch4744
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7126 : Tr ℤ :=
  (Tr.node (0) (Tr.node (670077972709551656920077973) (Tr.node (-416666666666666666666666666)
    (Tr.node (-270124257158292814694759589) .nil .nil) (Tr.node (0) branch6121 .nil)) (Tr.node
    (0) (Tr.node (-373412994772218073188946975) branch6337 .nil) .nil)) (Tr.node (0) (Tr.node
    (444613821138211382113821139) (Tr.node (234962406015037593984962406) .nil .nil) (Tr.node (0)
    branch5528 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466) branch6512 .nil)
    (Tr.node (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7127 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (408496732026143790849673203) (Tr.node
    (-165343915343915343915343915) .nil .nil) (Tr.node (0) branch6123 .nil)) (Tr.node (0)
    (Tr.node (-364697301239970824215900802) branch6934 .nil) (Tr.node (0) branch5139 .nil)))
    (Tr.node (0) (Tr.node (516528925619834710743801653) (Tr.node (-307314074984634296250768285)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil) (Tr.node (0)
    branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-149031296572280178837555886`. -/
def branch7128 : Tr ℤ :=
  (Tr.node (-149031296572280178837555886) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7129 : Tr ℤ :=
  (Tr.node (0) (Tr.node (791910331384015594541910332) (Tr.node (411184210526315789473684211)
    (Tr.node (-274876305662451896646509070) .nil .nil) (Tr.node (0) branch5921 .nil)) (Tr.node
    (0) (Tr.node (-262605042016806722689075630) branch7128 .nil) (Tr.node (0) branch4609 .nil)))
    (Tr.node (0) (Tr.node (578703703703703703703703704) .nil (Tr.node (0) branch5532 .nil))
    (Tr.node (0) (Tr.node (325520833333333333333333333) branch6514 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-145560407569141193595342066`. -/
def branch7130 : Tr ℤ :=
  (Tr.node (-145560407569141193595342066) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7131 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-263296471827277514481305950) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0)
    (Tr.node (347222222222222222222222222) branch7130 .nil) (Tr.node (0) branch5142 .nil)))
    (Tr.node (0) (Tr.node (-471190091545503500269251482) .nil (Tr.node (0) branch5717 .nil))
    (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6718 .nil) (Tr.node (0) branch4530
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `122369065100342633382280959`. -/
def branch7132 : Tr ℤ :=
  (Tr.node (122369065100342633382280959) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7133 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-692346424974823766364551864) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node
    (0) (Tr.node (0) branch7132 .nil) (Tr.node (0) branch4817 .nil))) (Tr.node (0) (Tr.node
    (-482253086419753086419753086) (Tr.node (-310366232153941651148355058) .nil .nil) (Tr.node
    (0) branch4724 .nil)) (Tr.node (0) (Tr.node (0) branch5265 .nil) (Tr.node (0) branch4545
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4124692693276285071615236950`. -/
def branch7134 : Tr ℤ :=
  (Tr.node (4124692693276285071615236950) (Tr.node (-1817021474143307030395085769) (Tr.node (0)
    (Tr.node (0) branch6921 branch7125) (Tr.node (0) branch6715 branch7126)) (Tr.node (0)
    (Tr.node (-989194598217154608132051745) branch6923 branch7127) (Tr.node (0) branch6924
    branch7129))) (Tr.node (0) (Tr.node (2015310029810161120938591715) (Tr.node
    (1186687059082892416225749564) branch6926 branch7131) (Tr.node (0) branch6721 branch6927))
    (Tr.node (0) (Tr.node (-1009025087972456393509025090) branch6928 branch7133) (Tr.node (0)
    branch6929 branch6930))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1091269841269841269841269844`. -/
def branch7135 : Tr ℤ :=
  (Tr.node (-1091269841269841269841269844) (Tr.node (477430555555555555555555556) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0)
    branch6332 .nil)) (Tr.node (0) (Tr.node (-342700479780671692940370116) .nil .nil) (Tr.node
    (0) branch5346 .nil))) (Tr.node (0) (Tr.node (-542691751085383502170767004) .nil (Tr.node (0)
    branch5727 .nil)) (Tr.node (0) (Tr.node (-313283208020050125313283208) branch6934 .nil)
    (Tr.node (0) branch4757 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7136 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-610749185667752442996742671) (Tr.node (-457875457875457875457875458)
    (Tr.node (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) branch6925 .nil) (Tr.node (0) branch5151 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch4560 .nil))
    (Tr.node (0) (Tr.node (304383116883116883116883117) branch6527 .nil) (Tr.node (0) branch4551
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7137 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-676007866273352999016715832) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node
    (0) branch6897 .nil) (Tr.node (0) branch5153 .nil))) (Tr.node (0) (Tr.node
    (462962962962962962962962963) (Tr.node (-212585034013605442176870748) .nil .nil) (Tr.node (0)
    branch5020 .nil)) (Tr.node (0) (Tr.node (-338753387533875338753387534) .nil .nil) (Tr.node
    (0) branch4553 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-779815894611812979159917938`. -/
def branch7138 : Tr ℤ :=
  (Tr.node (-779815894611812979159917938) (Tr.node (-651041666666666666666666667) (Tr.node
    (390625000000000000000000000) (Tr.node (-257864878803506962351727694) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (473484848484848484848484849) (Tr.node (247279920870425321463897131)
    .nil .nil) (Tr.node (0) branch5730 .nil)) (Tr.node (0) (Tr.node
    (-426985482493595217762596071) branch6730 .nil) (Tr.node (0) branch4759 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `910479323308270676691729324`. -/
def branch7139 : Tr ℤ :=
  (Tr.node (910479323308270676691729324) (Tr.node (536941580756013745704467355) (Tr.node (0)
    (Tr.node (226449275362318840579710144) .nil .nil) (Tr.node (0) branch6337 .nil)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) .nil .nil) (Tr.node (0) branch5351 .nil))) (Tr.node
    (0) (Tr.node (442216981132075471698113208) .nil (Tr.node (0) branch5935 .nil)) (Tr.node (0)
    (Tr.node (384024577572964669738863287) .nil .nil) (Tr.node (0) branch4953 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7140 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-645539906103286384976525823) (Tr.node (-432525951557093425605536332)
    (Tr.node (250000000000000000000000000) .nil .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (271739130434782608695652173) branch5760 .nil) .nil)) (Tr.node (0) (Tr.node
    (-456871345029239766081871345) (Tr.node (267094017094017094017094017) .nil .nil) (Tr.node (0)
    branch5733 .nil)) (Tr.node (0) (Tr.node (277777777777777777777777778) branch6732 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7141 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-402792696025778732545649839) (Tr.node
    (191717791411042944785276073) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node
    (288350634371395617070357554) .nil .nil) (Tr.node (0) branch5354 .nil))) (Tr.node (0)
    (Tr.node (405092592592592592592592593) (Tr.node (284090909090909090909090909) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6734 .nil) (Tr.node (0)
    branch4762 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-105574324324324324324324324`. -/
def branch7142 : Tr ℤ :=
  (Tr.node (-105574324324324324324324324) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7143 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-828598484848484848484848484) (Tr.node (-449101796407185628742514970)
    .nil (Tr.node (0) branch6143 .nil)) (Tr.node (0) (Tr.node (-371195248700816629547141796)
    branch7142 .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0) (Tr.node
    (462962962962962962962962963) (Tr.node (259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch4966 .nil)) (Tr.node (0) (Tr.node (343406593406593406593406593) branch6535 .nil)
    (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7144 : Tr ℤ :=
  (Tr.node (0) (Tr.node (671709656084656084656084659) (Tr.node (459558823529411764705882353)
    (Tr.node (268528464017185821697099892) .nil .nil) (Tr.node (0) branch5940 .nil)) (Tr.node (0)
    (Tr.node (0) branch6942 .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0) (Tr.node (0)
    (Tr.node (305250305250305250305250305) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-365141187925998052580331061) branch4914 .nil) (Tr.node (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7145 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1886576392969191805329472509) (Tr.node (-1143949703420430690665659717)
    (Tr.node (-851880607315389924085576263) branch6933 branch6727) (Tr.node (0) branch7135
    branch7136)) (Tr.node (0) (Tr.node (-1880696387960642346607258892) branch6937 branch7137)
    (Tr.node (0) branch7138 branch6940))) (Tr.node (0) (Tr.node (2439260190691886035558309226)
    (Tr.node (-1042167708834375501042167713) branch7139 branch7140) (Tr.node (0) branch7141
    branch6736)) (Tr.node (0) (Tr.node (1670787408863066757803599911) branch6941 branch7143)
    (Tr.node (0) branch6739 branch7144))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7146 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-601487314085739282589676292) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) (Tr.node (0) branch6147 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5157 .nil))) (Tr.node (0) (Tr.node (428921568627450980392156863)
    .nil (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node (-326370757180156657963446475)
    branch6741 .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-146156094709149371528792750`. -/
def branch7147 : Tr ℤ :=
  (Tr.node (-146156094709149371528792750) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7148 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (-435540069686411149825783972)
    (Tr.node (-265251989389920424403183023) .nil .nil) (Tr.node (0) branch6151 .nil)) (Tr.node
    (0) (Tr.node (0) branch7147 .nil) (Tr.node (0) branch5162 .nil))) (Tr.node (0) (Tr.node
    (-465029761904761904761904762) (Tr.node (-306936771025168815224063842) .nil .nil) (Tr.node
    (0) branch5741 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667) branch6744 .nil)
    (Tr.node (0) branch4566 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `732774170274170274170274171`. -/
def branch7149 : Tr ℤ :=
  (Tr.node (732774170274170274170274171) (Tr.node (526094276094276094276094276) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) .nil .nil) (Tr.node (0) branch6542 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5364 .nil))) (Tr.node (0) (Tr.node (500000000000000000000000000)
    (Tr.node (234741784037558685446009389) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0)
    (Tr.node (-396510705789056304520222045) branch6953 .nil) (Tr.node (0) branch4968 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7150 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-427594070695553021664766248) (Tr.node
    (-171703296703296703296703296) .nil .nil) (Tr.node (0) branch6153 .nil)) (Tr.node (0)
    (Tr.node (-359971202303815694744420446) branch6833 .nil) .nil)) (Tr.node (0) (Tr.node
    (437937937937937937937937938) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6748 .nil) (Tr.node (0) branch4589
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7151 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-622923588039867109634551497) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) .nil .nil) (Tr.node (0) branch6156 .nil)) (Tr.node (0)
    (Tr.node (282805429864253393665158371) branch5760 .nil) (Tr.node (0) branch4597 .nil)))
    (Tr.node (0) (Tr.node (-482253086419753086419753086) (Tr.node (303030303030303030303030303)
    .nil .nil) (Tr.node (0) branch5557 .nil)) (Tr.node (0) (Tr.node
    (-350795135640785781103835360) branch5648 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7152 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (443262411347517730496453900)
    (Tr.node (257997936016511867905056759) .nil .nil) (Tr.node (0) branch6159 .nil)) (Tr.node (0)
    (Tr.node (-368459837877671333824613117) branch6831 .nil) .nil)) (Tr.node (0) (Tr.node
    (450102880658436213991769548) .nil (Tr.node (0) branch5559 .nil)) (Tr.node (0) (Tr.node
    (325520833333333333333333333) branch6547 .nil) (Tr.node (0) branch4573 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7153 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2518955785457101603254461691) (Tr.node (0) (Tr.node
    (1209372637944066515495086926) branch6946 branch7146) (Tr.node (0) branch6948 branch6540))
    (Tr.node (0) (Tr.node (1361911723753829016986911725) branch6950 branch7148) (Tr.node (0)
    branch6952 branch6747))) (Tr.node (0) (Tr.node (-1223486674220165126431424692) (Tr.node
    (1131572420634920634920634923) branch7149 branch7150) (Tr.node (0) branch6955 branch7151))
    (Tr.node (0) (Tr.node (0) branch6958 branch7152) (Tr.node (0) branch6752 branch6960))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7154 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444446) (Tr.node (403225806451612903225806452)
    (Tr.node (239463601532567049808429118) .nil .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch5167 .nil))) (Tr.node (0) (Tr.node (496031746031746031746031746)
    (Tr.node (251762336354481369587109768) .nil .nil) (Tr.node (0) branch5752 .nil)) (Tr.node (0)
    (Tr.node (-328659070990359333917616126) branch5695 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-147885241052942916296953564`. -/
def branch7155 : Tr ℤ :=
  (Tr.node (-147885241052942916296953564) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7156 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-606796116504854368932038838) (Tr.node (456204379562043795620437956)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch6163 .nil)) (Tr.node
    (0) (Tr.node (-283446712018140589569160997) branch7155 .nil) (Tr.node (0) branch5169 .nil)))
    (Tr.node (0) (Tr.node (-516224188790560471976401181) .nil .nil) (Tr.node (0) (Tr.node
    (-348189415041782729805013928) branch6555 .nil) (Tr.node (0) branch4580 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-753794967768766895404449991`. -/
def branch7157 : Tr ℤ :=
  (Tr.node (-753794967768766895404449991) (Tr.node (-491898148148148148148148149) (Tr.node
    (-376128385155466399197592779) .nil (Tr.node (0) branch6356 .nil)) (Tr.node (0) (Tr.node
    (289351851851851851851851851) .nil .nil) (Tr.node (0) branch5375 .nil))) (Tr.node (0)
    (Tr.node (-506072874493927125506072874) (Tr.node (-283286118980169971671388101) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-248015873015873015873015873) branch5436 .nil) (Tr.node (0)
    branch4981 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-145815106445027704870224555`. -/
def branch7158 : Tr ℤ :=
  (Tr.node (-145815106445027704870224555) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7159 : Tr ℤ :=
  (Tr.node (0) (Tr.node (596788194444444444444444446) (Tr.node (0) (Tr.node
    (219876868953386103781882145) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0) (Tr.node
    (330687830687830687830687830) branch7158 .nil) (Tr.node (0) branch5175 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5195 .nil))
    (Tr.node (0) (Tr.node (307881773399014778325123153) .nil .nil) (Tr.node (0) branch4586
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `949694113756613756613756617`. -/
def branch7160 : Tr ℤ :=
  (Tr.node (949694113756613756613756617) (Tr.node (0) (Tr.node (334224598930481283422459893)
    (Tr.node (-202922077922077922077922077) .nil .nil) (Tr.node (0) branch6358 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5378 .nil))) (Tr.node (0) (Tr.node (-413359788359788359788359789)
    (Tr.node (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5757 .nil)) (Tr.node (0)
    (Tr.node (-420521446593776282590412111) branch6759 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111408199643493761140819964`. -/
def branch7161 : Tr ℤ :=
  (Tr.node (111408199643493761140819964) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7162 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-465838509316770186335403726) (Tr.node
    (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (-379650721336370539104024297) branch7161 .nil) (Tr.node (0) branch4573 .nil)))
    (Tr.node (0) (Tr.node (-531268973891924711596842745) (Tr.node (-243664717348927875243664717)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch6560 .nil)
    (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-147188695908154253753311745`. -/
def branch7163 : Tr ℤ :=
  (Tr.node (-147188695908154253753311745) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7164 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (390625000000000000000000000) .nil
    .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) branch7163 .nil) (Tr.node (0)
    branch5178 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-311526479750778816199376947) .nil
    .nil) (Tr.node (0) branch5568 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666667)
    branch6213 .nil) (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7165 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-581554460864805692391899292) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) .nil .nil) (Tr.node (0) branch5967 .nil)) (Tr.node
    (0) (Tr.node (339673913043478260869565217) branch5869 .nil) .nil)) (Tr.node (0) (Tr.node
    (-564152159896840747904577692) (Tr.node (-223214285714285714285714285) .nil .nil) (Tr.node
    (0) branch5285 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0) branch4593
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7166 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1866868248580210747813521066) (Tr.node (-2543918765080603648798329054)
    (Tr.node (-837318545651878985212318547) branch6754 branch7154) (Tr.node (0) branch6963
    branch7156)) (Tr.node (0) (Tr.node (0) branch6965 branch6757) (Tr.node (0) branch6966
    branch6968))) (Tr.node (0) (Tr.node (-1654663583765126759234419277) (Tr.node
    (1256492180205415499533146597) branch7157 branch7159) (Tr.node (0) branch7160 branch7162))
    (Tr.node (0) (Tr.node (-945800216395182070239278481) branch6971 branch7164) (Tr.node (0)
    branch6762 branch7165))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `129132231404958677685950413`. -/
def branch7167 : Tr ℤ :=
  (Tr.node (129132231404958677685950413) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7168 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (-270416441319632233639805300) .nil .nil) (Tr.node (0) branch6176 .nil)) (Tr.node (0)
    (Tr.node (0) branch7167 .nil) (Tr.node (0) branch5184 .nil))) (Tr.node (0) (Tr.node
    (548245614035087719298245614) .nil (Tr.node (0) branch5575 .nil)) (Tr.node (0) (Tr.node
    (-346901017576318223866790010) branch6567 .nil) (Tr.node (0) branch4597 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-146327187591454492244659057`. -/
def branch7169 : Tr ℤ :=
  (Tr.node (-146327187591454492244659057) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7170 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (437062937062937062937062937)
    (Tr.node (-265816055289739500265816055) .nil .nil) (Tr.node (0) branch6178 .nil)) (Tr.node
    (0) (Tr.node (-289351851851851851851851851) branch7169 .nil) (Tr.node (0) branch5120 .nil)))
    (Tr.node (0) (Tr.node (-485302273987798114254021077) .nil (Tr.node (0) branch5577 .nil))
    (Tr.node (0) .nil (Tr.node (0) branch4599 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-937810019841269841269841271`. -/
def branch7171 : Tr ℤ :=
  (Tr.node (-937810019841269841269841271) (Tr.node (-468643490115882753919563737) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) (Tr.node
    (0) branch6369 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5338 .nil))) (Tr.node (0) (Tr.node
    (-503355704697986577181208054) .nil (Tr.node (0) branch5976 .nil)) (Tr.node (0) (Tr.node
    (347222222222222222222222222) branch6981 .nil) (Tr.node (0) branch4992 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `121300339640950994662785055`. -/
def branch7172 : Tr ℤ :=
  (Tr.node (121300339640950994662785055) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7173 : Tr ℤ :=
  (Tr.node (0) (Tr.node (701121794871794871794871795) (Tr.node (357142857142857142857142857)
    (Tr.node (-263574064312071692145492883) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch7172 .nil) (Tr.node (0) branch5190 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (286368843069873997709049255) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318336162988115449915110357) branch6771 .nil) (Tr.node (0) branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-709119939889170658401427635`. -/
def branch7174 : Tr ℤ :=
  (Tr.node (-709119939889170658401427635) (Tr.node (623532863849765258215962442) (Tr.node
    (-400213447171824973319103522) (Tr.node (191131498470948012232415902) .nil .nil) (Tr.node (0)
    branch6371 .nil)) (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil .nil) (Tr.node
    (0) branch4584 .nil))) (Tr.node (0) (Tr.node (-428291727851199216837983358) (Tr.node
    (256147540983606557377049180) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node
    (0) branch6773 .nil) (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-148411991688928465420005936`. -/
def branch7175 : Tr ℤ :=
  (Tr.node (-148411991688928465420005936) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7176 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-631313131313131313131313134) (Tr.node (0) (Tr.node
    (227066303360581289736603088) .nil .nil) (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node
    (357142857142857142857142857) branch7175 .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (237642585551330798479087452) .nil .nil) (Tr.node (0)
    branch4732 .nil)) (Tr.node (0) (Tr.node (-352112676056338028169014085) .nil .nil) (Tr.node
    (0) branch4604 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-720603332543631051093737663`. -/
def branch7177 : Tr ℤ :=
  (Tr.node (-720603332543631051093737663) (Tr.node (454695767195767195767195768) (Tr.node
    (357142857142857142857142857) (Tr.node (208855472013366750208855472) .nil .nil) (Tr.node (0)
    branch6373 .nil)) (Tr.node (0) .nil (Tr.node (0) branch5389 .nil))) (Tr.node (0) (Tr.node (0)
    (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0) branch5979 .nil)) (Tr.node (0)
    (Tr.node (390625000000000000000000000) branch5891 .nil) (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `110229276895943562610229276`. -/
def branch7178 : Tr ℤ :=
  (Tr.node (110229276895943562610229276) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7179 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-182748538011695906432748538) .nil .nil)
    (Tr.node (0) branch6182 .nil)) (Tr.node (0) (Tr.node (307503075030750307503075030) branch7178
    .nil) .nil)) (Tr.node (0) (Tr.node (434027777777777777777777779) (Tr.node
    (-310752019888129272840273461) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) branch6063 .nil) (Tr.node (0) branch4606 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2623207182205127054664165256`. -/
def branch7180 : Tr ℤ :=
  (Tr.node (-2623207182205127054664165256) (Tr.node (0) (Tr.node (-1048105177167221071548954076)
    (Tr.node (-947379640561458743276925099) branch6976 branch6766) (Tr.node (0) branch6977
    branch7168)) (Tr.node (0) (Tr.node (1401180903648008911166805907) branch6979 branch7170)
    (Tr.node (0) branch6980 branch6570))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1241732804232804232804232807) branch7171 branch7173) (Tr.node (0) branch7174 branch7176))
    (Tr.node (0) (Tr.node (1489002388125195142739002393) branch7177 branch7179) (Tr.node (0)
    branch6777 branch6986))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `127032520325203252032520325`. -/
def branch7181 : Tr ℤ :=
  (Tr.node (127032520325203252032520325) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7182 : Tr ℤ :=
  (Tr.node (0) (Tr.node (561683006535947712418300655) (Tr.node (425170068027210884353741496)
    (Tr.node (242954324586977648202137998) .nil .nil) (Tr.node (0) branch6187 .nil)) (Tr.node (0)
    (Tr.node (298685782556750298685782556) branch7181 .nil) .nil)) (Tr.node (0) (Tr.node
    (-466666666666666666666666667) (Tr.node (-197784810126582278481012658) .nil .nil) (Tr.node
    (0) branch5773 .nil)) (Tr.node (0) (Tr.node (-329815303430079155672823219) branch6779 .nil)
    (Tr.node (0) branch4801 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-677069321137117747287238816`. -/
def branch7183 : Tr ℤ :=
  (Tr.node (-677069321137117747287238816) (Tr.node (598659003831417624521072798) (Tr.node
    (-396825396825396825396825397) (Tr.node (244140625000000000000000000) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) .nil (Tr.node (0) branch5775 .nil)) (Tr.node (0) (Tr.node (0) branch5958 .nil) (Tr.node
    (0) branch4803 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111012433392539964476021314`. -/
def branch7184 : Tr ℤ :=
  (Tr.node (111012433392539964476021314) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7185 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (434027777777777777777777778)
    .nil (Tr.node (0) branch5375 .nil)) (Tr.node (0) (Tr.node (-376222723852520692249811888)
    branch7184 .nil) (Tr.node (0) branch5195 .nil))) (Tr.node (0) (Tr.node
    (486111111111111111111111112) (Tr.node (-315457413249211356466876971) .nil .nil) (Tr.node (0)
    branch5020 .nil)) (Tr.node (0) (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0)
    branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `138197899391929242675511332`. -/
def branch7186 : Tr ℤ :=
  (Tr.node (138197899391929242675511332) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7187 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-680019782393669634025717113) (Tr.node (-441696113074204946996466431)
    (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch6190 .nil)) (Tr.node
    (0) (Tr.node (275330396475770925110132158) branch7186 .nil) (Tr.node (0) branch4501 .nil)))
    (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node (298685782556750298685782556)
    .nil .nil) (Tr.node (0) branch5593 .nil)) (Tr.node (0) (Tr.node (0) branch6782 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-767195767195767195767195769`. -/
def branch7188 : Tr ℤ :=
  (Tr.node (-767195767195767195767195769) (Tr.node (0) (Tr.node (314070351758793969849246231)
    (Tr.node (239234449760765550239234449) .nil .nil) (Tr.node (0) branch6383 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5395 .nil))) (Tr.node
    (0) (Tr.node (508130081300813008130081300) (Tr.node (248015873015873015873015873) .nil .nil)
    (Tr.node (0) branch5988 .nil)) (Tr.node (0) (Tr.node (365497076023391812865497076) branch6993
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7189 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-648788927335640138408304499) (Tr.node (-468164794007490636704119850)
    (Tr.node (264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch5436
    .nil) (Tr.node (0) branch5003 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (-318674314850223072020395156) .nil .nil) (Tr.node (0) branch5598 .nil)) (Tr.node (0)
    (Tr.node (-354777672658467360454115421) branch6580 .nil) (Tr.node (0) branch4616 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7190 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-713914849428868120456905506) (Tr.node (0) (Tr.node
    (260416666666666666666666666) .nil .nil) (Tr.node (0) branch6194 .nil)) (Tr.node (0) (Tr.node
    (-371747211895910780669144981) branch5760 .nil) (Tr.node (0) branch5202 .nil))) (Tr.node (0)
    (Tr.node (-505488157134604274985557481) (Tr.node (-212585034013605442176870748) .nil .nil)
    (Tr.node (0) branch5395 .nil)) (Tr.node (0) (Tr.node (300480769230769230769230769) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7191 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3229330317788042521118569878) (Tr.node (-1155210689047568451282398665)
    (Tr.node (0) branch6577 branch7182) (Tr.node (0) branch7183 branch7185)) (Tr.node (0)
    (Tr.node (1503460256544138123085491510) branch6989 branch7187) (Tr.node (0) branch6990
    branch6992))) (Tr.node (0) (Tr.node (2298390686012553520167771308) (Tr.node
    (-1063655702830960562919325807) branch7188 branch6787) (Tr.node (0) branch6789 branch7189))
    (Tr.node (0) (Tr.node (1551829779625832257411204784) branch6996 branch7190) (Tr.node (0)
    branch6792 branch6999))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3103833855430809046546895073`. -/
def branch7192 : Tr ℤ :=
  (Tr.node (3103833855430809046546895073) (Tr.node (-5000428124051523891323015520) (Tr.node
    (-4030532747454336031083751390) (Tr.node (4662487028257258693767560107) branch7011
    branch7024) (Tr.node (0) branch7036 branch7050)) (Tr.node (0) (Tr.node
    (-3225857961210693546267912846) branch7060 branch7072) (Tr.node (0) branch7087 branch7099)))
    (Tr.node (0) (Tr.node (-4843712643910036528475599811) (Tr.node
    (-3263683527429268078740854563) branch7107 branch7124) (Tr.node (0) branch7134 branch7145))
    (Tr.node (0) (Tr.node (0) branch7153 branch7166) (Tr.node (0) branch7180 branch7191))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7193 : Tr ℤ :=
  (Tr.node (0) (Tr.node (545634920634920634920634922) (Tr.node (0) (Tr.node
    (238095238095238095238095238) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (295508274231678486997635933) branch5095 .nil) (Tr.node (0) branch5008 .nil))) (Tr.node (0)
    (Tr.node (-455729166666666666666666667) (Tr.node (225225225225225225225225225) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4621 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-754381613756613756613756617`. -/
def branch7194 : Tr ℤ :=
  (Tr.node (-754381613756613756613756617) (Tr.node (578703703703703703703703704) (Tr.node
    (367647058823529411764705883) (Tr.node (-252016129032258064516129032) .nil .nil) (Tr.node (0)
    branch6200 .nil)) (Tr.node (0) (Tr.node (0) branch6028 .nil) (Tr.node (0) branch4413 .nil)))
    (Tr.node (0) (Tr.node (-382965686274509803921568627) (Tr.node (240847784200385356454720616)
    .nil .nil) (Tr.node (0) branch5786 .nil)) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) branch6402 .nil) (Tr.node (0) branch4623 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-632440476190476190476190478`. -/
def branch7195 : Tr ℤ :=
  (Tr.node (-632440476190476190476190478) (Tr.node (-462029569892473118279569893) (Tr.node
    (-279017857142857142857142857) (Tr.node (231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch5214
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) .nil .nil) (Tr.node
    (0) branch5244 .nil)) (Tr.node (0) (Tr.node (0) branch5449 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `106022052586938083121289228`. -/
def branch7196 : Tr ℤ :=
  (Tr.node (106022052586938083121289228) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `822782816830435878054925676`. -/
def branch7197 : Tr ℤ :=
  (Tr.node (822782816830435878054925676) (Tr.node (0) (Tr.node (-384221311475409836065573770)
    (Tr.node (-177556818181818181818181818) .nil .nil) (Tr.node (0) branch4528 .nil)) (Tr.node
    (0) (Tr.node (0) branch7196 .nil) (Tr.node (0) branch5216 .nil))) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (262054507337526205450733752) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (304136253041362530413625304) branch6800 .nil) (Tr.node (0) branch4820
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `961356764928193499622071052`. -/
def branch7198 : Tr ℤ :=
  (Tr.node (961356764928193499622071052) (Tr.node (530478395061728395061728397) (Tr.node
    (-411184210526315789473684211) .nil (Tr.node (0) branch6209 .nil)) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) branch6217 .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (-434027777777777777777777778) (Tr.node (-297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch5611 .nil)) (Tr.node (0) (Tr.node (267094017094017094017094017) branch6597
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7199 : Tr ℤ :=
  (Tr.node (0) (Tr.node (760400313971742543171114602) (Tr.node (-478316326530612244897959183)
    (Tr.node (-172176308539944903581267217) .nil .nil) (Tr.node (0) branch5157 .nil)) (Tr.node
    (0) (Tr.node (-385802469135802469135802469) .nil .nil) (Tr.node (0) branch4823 .nil)))
    (Tr.node (0) (Tr.node (589622641509433962264150943) (Tr.node (308641975308641975308641975)
    .nil .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4417 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2139933981306689991618873292`. -/
def branch7200 : Tr ℤ :=
  (Tr.node (-2139933981306689991618873292) (Tr.node (0) (Tr.node (-1092028821264018632439685074)
    (Tr.node (-1455026455026455026455026457) branch6795 branch7193) (Tr.node (0) branch7194
    branch7002)) (Tr.node (0) (Tr.node (-937674046226677805625174050) branch6202 branch7003)
    (Tr.node (0) branch7004 branch7005))) (Tr.node (0) (Tr.node (1796417915718033897733621433)
    (Tr.node (-735189909297052154195011341) branch7195 branch7007) (Tr.node (0) branch6594
    branch7009)) (Tr.node (0) (Tr.node (1341419538605211119831002878) branch7197 branch7010)
    (Tr.node (0) branch7198 branch7199))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7201 : Tr ℤ :=
  (Tr.node (0) (Tr.node (424382716049382716049382717) (Tr.node (368731563421828908554572271)
    (Tr.node (-245098039215686274509803921) .nil .nil) (Tr.node (0) branch6402 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0)
    (Tr.node (-198412698412698412698412698) .nil .nil) (Tr.node (0) branch5796 .nil)) (Tr.node
    (0) (Tr.node (-393081761006289308176100628) branch6805 .nil) (Tr.node (0) branch4826 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `106746370623398804440649017`. -/
def branch7202 : Tr ℤ :=
  (Tr.node (106746370623398804440649017) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-651311249137336093857832993`. -/
def branch7203 : Tr ℤ :=
  (Tr.node (-651311249137336093857832993) (Tr.node (602324263038548752834467121) (Tr.node
    (359195402298850574712643678) .nil (Tr.node (0) branch6213 .nil)) (Tr.node (0) (Tr.node
    (-341530054644808743169398907) branch7202 .nil) .nil)) (Tr.node (0) (Tr.node
    (385802469135802469135802470) (Tr.node (274725274725274725274725274) .nil .nil) (Tr.node (0)
    branch5265 .nil)) (Tr.node (0) (Tr.node (217013888888888888888888888) branch6049 .nil)
    (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `133689839572192513368983957`. -/
def branch7204 : Tr ℤ :=
  (Tr.node (133689839572192513368983957) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-799162257495590828924162259`. -/
def branch7205 : Tr ℤ :=
  (Tr.node (-799162257495590828924162259) (Tr.node (454695767195767195767195768) (Tr.node
    (332446808510638297872340425) (Tr.node (-187687687687687687687687687) .nil .nil) (Tr.node (0)
    branch5869 .nil)) (Tr.node (0) (Tr.node (250501002004008016032064128) branch7204 .nil)
    (Tr.node (0) branch4448 .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (274122807017543859649122807) .nil .nil) (Tr.node (0) branch5799 .nil)) (Tr.node (0) (Tr.node
    (386996904024767801857585139) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-143678160919540229885057471`. -/
def branch7206 : Tr ℤ :=
  (Tr.node (-143678160919540229885057471) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `995953937130407718643012765`. -/
def branch7207 : Tr ℤ :=
  (Tr.node (995953937130407718643012765) (Tr.node (635162601626016260162601626) (Tr.node
    (407166123778501628664495114) .nil (Tr.node (0) branch6217 .nil)) (Tr.node (0) (Tr.node
    (304878048780487804878048780) branch7206 .nil) (Tr.node (0) branch5221 .nil))) (Tr.node (0)
    (Tr.node (-439257028112449799196787149) .nil (Tr.node (0) branch4867 .nil)) (Tr.node (0)
    (Tr.node (-318877551020408163265306122) branch6604 .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-744047619047619047619047619`. -/
def branch7208 : Tr ℤ :=
  (Tr.node (-744047619047619047619047619) (Tr.node (0) (Tr.node (-375000000000000000000000000)
    (Tr.node (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node
    (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch5223 .nil)))
    (Tr.node (0) (Tr.node (-504032258064516129032258064) (Tr.node (-204248366013071895424836601)
    .nil .nil) (Tr.node (0) branch5801 .nil)) (Tr.node (0) (Tr.node (0) branch6810 .nil) (Tr.node
    (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-143020594965675057208237986`. -/
def branch7209 : Tr ℤ :=
  (Tr.node (-143020594965675057208237986) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `970422891378773731714908189`. -/
def branch7210 : Tr ℤ :=
  (Tr.node (970422891378773731714908189) (Tr.node (0) (Tr.node (-400641025641025641025641026)
    (Tr.node (-255102040816326530612244897) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) branch7209 .nil) (Tr.node (0) branch5226 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-293427230046948356807511737) .nil .nil) (Tr.node (0) branch5221
    .nil)) (Tr.node (0) (Tr.node (-419463087248322147651006711) branch5265 .nil) (Tr.node (0)
    branch4640 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-973462301587301587301587304`. -/
def branch7211 : Tr ℤ :=
  (Tr.node (-973462301587301587301587304) (Tr.node (-502558479532163742690058480) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) (Tr.node (0) branch6220 .nil)) (Tr.node (0)
    (Tr.node (308641975308641975308641975) branch6817 .nil) (Tr.node (0) branch5228 .nil)))
    (Tr.node (0) (Tr.node (-526685393258426966292134832) (Tr.node (-198412698412698412698412698)
    .nil .nil) (Tr.node (0) branch5805 .nil)) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `108225108225108225108225108`. -/
def branch7212 : Tr ℤ :=
  (Tr.node (108225108225108225108225108) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-842889239028944911297852478`. -/
def branch7213 : Tr ℤ :=
  (Tr.node (-842889239028944911297852478) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (-161498708010335917312661498) .nil .nil) (Tr.node (0) branch6222 .nil)) (Tr.node
    (0) (Tr.node (333333333333333333333333333) branch7212 .nil) (Tr.node (0) branch4528 .nil)))
    (Tr.node (0) (Tr.node (-411184210526315789473684211) (Tr.node (-299043062200956937799043062)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (322997416020671834625322997) branch6610 .nil)
    (Tr.node (0) branch4644 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7214 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1728777195024859616273800610) (Tr.node (1696077288978392543757569228)
    (Tr.node (-816385582010582010582010585) branch7201 branch7012) (Tr.node (0) branch7203
    branch7013)) (Tr.node (0) (Tr.node (0) branch7205 branch6603) (Tr.node (0) branch7207
    branch7015))) (Tr.node (0) (Tr.node (-1308631503206680476230061773) (Tr.node (0) branch7208
    branch7017) (Tr.node (0) branch7210 branch7019)) (Tr.node (0) (Tr.node
    (1467808681154545816199951541) branch7211 branch7022) (Tr.node (0) branch7213 branch7023))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7215 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-516141141141141141141141143) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) (Tr.node (0) branch6225 .nil)) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch6897 .nil) (Tr.node (0) branch5020 .nil))) (Tr.node (0)
    (Tr.node (-416666666666666666666666667) .nil (Tr.node (0) branch5501 .nil)) (Tr.node (0)
    (Tr.node (-412541254125412541254125412) branch6817 .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7216 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-593354430379746835443037976) (Tr.node (376506024096385542168674699)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0)
    branch4705 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (315656565656565656565656565) branch6416 .nil) (Tr.node (0)
    branch4433 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `78914141414141414141414141`. -/
def branch7217 : Tr ℤ :=
  (Tr.node (78914141414141414141414141) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-784632034632034632034632035`. -/
def branch7218 : Tr ℤ :=
  (Tr.node (-784632034632034632034632035) (Tr.node (556865828092243186582809224) (Tr.node (0)
    .nil (Tr.node (0) branch5221 .nil)) (Tr.node (0) (Tr.node (-333333333333333333333333333)
    branch7217 .nil) .nil)) (Tr.node (0) (Tr.node (-390625000000000000000000000) (Tr.node
    (-284738041002277904328018223) .nil .nil) (Tr.node (0) branch5813 .nil)) (Tr.node (0)
    (Tr.node (301204819277108433734939759) branch5449 .nil) (Tr.node (0) branch4837 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-143513203214695752009184845`. -/
def branch7219 : Tr ℤ :=
  (Tr.node (-143513203214695752009184845) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-868373524623524623524623526`. -/
def branch7220 : Tr ℤ :=
  (Tr.node (-868373524623524623524623526) (Tr.node (-556229773462783171521035600) (Tr.node
    (-405844155844155844155844156) (Tr.node (-198412698412698412698412698) .nil .nil) (Tr.node
    (0) branch6229 .nil)) (Tr.node (0) (Tr.node (0) branch7219 .nil) (Tr.node (0) branch5234
    .nil))) (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node
    (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5626 .nil)) (Tr.node (0) (Tr.node
    (277366863905325443786982249) branch6614 .nil) (Tr.node (0) branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `107112253641816623821765209`. -/
def branch7221 : Tr ℤ :=
  (Tr.node (107112253641816623821765209) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7222 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-398936170212765957446808510) (Tr.node
    (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-344352617079889807162534435) branch7221 .nil) (Tr.node (0) branch5239 .nil))) (Tr.node (0)
    (Tr.node (-426413255360623781676413256) (Tr.node (243664717348927875243664717) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (313283208020050125313283208) branch6618 .nil) (Tr.node (0)
    branch4654 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `123762376237623762376237623`. -/
def branch7223 : Tr ℤ :=
  (Tr.node (123762376237623762376237623) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `818017265385686438318017266`. -/
def branch7224 : Tr ℤ :=
  (Tr.node (818017265385686438318017266) (Tr.node (-498188405797101449275362321) (Tr.node
    (367647058823529411764705883) (Tr.node (231910946196660482374768089) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) branch7223 .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 .nil)) (Tr.node (0) (Tr.node
    (338753387533875338753387533) branch6824 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7225 : Tr ℤ :=
  (Tr.node (0) (Tr.node (639619883040935672514619883) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) branch6606 .nil) .nil)) (Tr.node (0) (Tr.node
    (-447341513292433537832310839) (Tr.node (223613595706618962432915921) .nil .nil) (Tr.node (0)
    branch5630 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6622 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7226 : Tr ℤ :=
  (Tr.node (0) (Tr.node (725676072898295120517342741) (Tr.node (-480769230769230769230769231)
    (Tr.node (-277161862527716186252771618) .nil .nil) (Tr.node (0) branch5822 .nil)) (Tr.node
    (0) (Tr.node (0) branch6827 .nil) (Tr.node (0) branch4848 .nil))) (Tr.node (0) (Tr.node
    (595238095238095238095238095) (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0)
    branch5212 .nil)) (Tr.node (0) (Tr.node (340909090909090909090909091) branch6425 .nil)
    (Tr.node (0) branch4445 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2237673226192250811367236987`. -/
def branch7227 : Tr ℤ :=
  (Tr.node (-2237673226192250811367236987) (Tr.node (2649003980387021719004427206) (Tr.node
    (1737474692975423969576016363) (Tr.node (1252480158730158730158730160) branch6816 branch6613)
    (Tr.node (0) branch7215 branch7216)) (Tr.node (0) (Tr.node (1355981519659363462419489589)
    branch7218 branch7025) (Tr.node (0) branch7220 branch7027))) (Tr.node (0) (Tr.node
    (1937786963337081516781240483) (Tr.node (1176196488696488696488696492) branch7028 branch7030)
    (Tr.node (0) branch7222 branch7033)) (Tr.node (0) (Tr.node (-858687038569310037454081776)
    branch7224 branch7035) (Tr.node (0) branch7225 branch7226))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-112007168458781362007168458`. -/
def branch7228 : Tr ℤ :=
  (Tr.node (-112007168458781362007168458) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-665784832451499118165784835`. -/
def branch7229 : Tr ℤ :=
  (Tr.node (-665784832451499118165784835) (Tr.node (481442577030812324929971990) (Tr.node
    (328947368421052631578947369) (Tr.node (-253549695740365111561866125) .nil .nil) (Tr.node (0)
    branch6233 .nil)) (Tr.node (0) (Tr.node (-223214285714285714285714285) branch7228 .nil)
    (Tr.node (0) branch5246 .nil))) (Tr.node (0) (Tr.node (450937950937950937950937951) (Tr.node
    (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5636 .nil)) (Tr.node (0) (Tr.node
    (396825396825396825396825396) branch6831 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-141242937853107344632768361`. -/
def branch7230 : Tr ℤ :=
  (Tr.node (-141242937853107344632768361) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7231 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-482253086419753086419753087) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node
    (0) (Tr.node (316455696202531645569620253) branch7230 .nil) .nil)) (Tr.node (0) (Tr.node
    (-517955801104972375690607735) (Tr.node (-178062678062678062678062678) .nil .nil) (Tr.node
    (0) branch4813 .nil)) (Tr.node (0) (Tr.node (353107344632768361581920903) branch6833 .nil)
    (Tr.node (0) branch4854 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-94126506024096385542168674`. -/
def branch7232 : Tr ℤ :=
  (Tr.node (-94126506024096385542168674) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `984071869488536155202821872`. -/
def branch7233 : Tr ℤ :=
  (Tr.node (984071869488536155202821872) (Tr.node (655864197530864197530864198) (Tr.node
    (-409388646288209606986899564) .nil (Tr.node (0) branch6237 .nil)) (Tr.node (0) (Tr.node
    (291375291375291375291375291) branch7232 .nil) (Tr.node (0) branch5249 .nil))) (Tr.node (0)
    (Tr.node (-441919191919191919191919192) (Tr.node (-234962406015037593984962406) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) branch5856 .nil) (Tr.node (0)
    branch4662 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-143184421534936998854524627`. -/
def branch7234 : Tr ℤ :=
  (Tr.node (-143184421534936998854524627) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1018217893217893217893217895`. -/
def branch7235 : Tr ℤ :=
  (Tr.node (1018217893217893217893217895) (Tr.node (-545634920634920634920634922) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) .nil .nil) (Tr.node (0) branch5244 .nil)) (Tr.node
    (0) (Tr.node (-346260387811634349030470914) branch7234 .nil) (Tr.node (0) branch5252 .nil)))
    (Tr.node (0) (Tr.node (375859106529209621993127148) (Tr.node (-200320512820512820512820512)
    .nil .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4664 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-868431337181337181337181340`. -/
def branch7236 : Tr ℤ :=
  (Tr.node (-868431337181337181337181340) (Tr.node (0) (Tr.node (363372093023255813953488372)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) branch6046 .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5642
    .nil)) (Tr.node (0) (Tr.node (-324394463667820069204152249) branch6597 .nil) (Tr.node (0)
    branch4668 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7237 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2758355492556806028502404532) (Tr.node (-1121950670662345485075935494)
    (Tr.node (-1513930224867724867724867728) branch6830 branch7037) (Tr.node (0) branch7229
    branch7039)) (Tr.node (0) (Tr.node (-1036196642399649918446910930) branch7231 branch7041)
    (Tr.node (0) branch7233 branch6837))) (Tr.node (0) (Tr.node (-1679857392703819828716193602)
    (Tr.node (-1031746031746031746031746033) branch7043 branch7045) (Tr.node (0) branch7235
    branch6631)) (Tr.node (0) (Tr.node (0) branch6841 branch7048) (Tr.node (0) branch7236
    branch7049))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-144759698899826288361320208`. -/
def branch7238 : Tr ℤ :=
  (Tr.node (-144759698899826288361320208) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7239 : Tr ℤ :=
  (Tr.node (0) (Tr.node (662878787878787878787878788) (Tr.node (-419463087248322147651006711)
    (Tr.node (-198412698412698412698412698) .nil .nil) (Tr.node (0) branch6046 .nil)) (Tr.node
    (0) (Tr.node (266524520255863539445628997) branch7238 .nil) (Tr.node (0) branch5025 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-300842358604091456077015643) .nil .nil) (Tr.node (0)
    branch5223 .nil)) (Tr.node (0) (Tr.node (0) branch4759 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `76593137254901960784313725`. -/
def branch7240 : Tr ℤ :=
  (Tr.node (76593137254901960784313725) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-762322472848788638262322475`. -/
def branch7241 : Tr ℤ :=
  (Tr.node (-762322472848788638262322475) (Tr.node (0) (Tr.node (325520833333333333333333333)
    (Tr.node (189107413010590015128593040) .nil .nil) (Tr.node (0) branch6247 .nil)) (Tr.node (0)
    (Tr.node (-340136054421768707482993197) branch7240 .nil) (Tr.node (0) branch5259 .nil)))
    (Tr.node (0) (Tr.node (392025089605734767025089606) (Tr.node (-231481481481481481481481481)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (308641975308641975308641975) branch6217 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7242 : Tr ℤ :=
  (Tr.node (0) (Tr.node (705295138888888888888888890) (Tr.node (-390625000000000000000000000)
    (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch6049 .nil)) (Tr.node (0)
    (Tr.node (-372578241430700447093889716) branch7051 .nil) (Tr.node (0) branch4878 .nil)))
    (Tr.node (0) (Tr.node (479714912280701754385964913) .nil .nil) (Tr.node (0) (Tr.node
    (318877551020408163265306122) branch6443 .nil) (Tr.node (0) branch4462 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-777563277563277563277563279`. -/
def branch7243 : Tr ℤ :=
  (Tr.node (-777563277563277563277563279) (Tr.node (542534722222222222222222223) (Tr.node
    (-378787878787878787878787879) (Tr.node (-248262164846077457795431976) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) branch6784 .nil) (Tr.node (0) branch5261
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) .nil .nil) (Tr.node
    (0) branch5837 .nil)) (Tr.node (0) (Tr.node (385802469135802469135802469) branch6848 .nil)
    (Tr.node (0) branch4867 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-143430866322432587492828456`. -/
def branch7244 : Tr ℤ :=
  (Tr.node (-143430866322432587492828456) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7245 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553542673107890499194847021) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) .nil .nil) (Tr.node (0) branch6251 .nil)) (Tr.node (0)
    (Tr.node (0) branch7244 .nil) .nil)) (Tr.node (0) (Tr.node (400641025641025641025641026)
    (Tr.node (221238938053097345132743362) .nil .nil) (Tr.node (0) branch5648 .nil)) (Tr.node (0)
    (Tr.node (297619047619047619047619047) branch6637 .nil) (Tr.node (0) branch4672 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-688742930122240467068053278`. -/
def branch7246 : Tr ℤ :=
  (Tr.node (-688742930122240467068053278) (Tr.node (-532945736434108527131782947) (Tr.node
    (347222222222222222222222222) (Tr.node (-254323499491353001017293997) .nil .nil) (Tr.node (0)
    branch6254 .nil)) (Tr.node (0) (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4732 .nil)))
    (Tr.node (0) (Tr.node (454876273653566229985443960) (Tr.node (270562770562770562770562770)
    .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222)
    branch6639 .nil) (Tr.node (0) branch4677 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `902202668507016333103289627`. -/
def branch7247 : Tr ℤ :=
  (Tr.node (902202668507016333103289627) (Tr.node (454695767195767195767195768) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch6256 .nil)) (Tr.node (0) (Tr.node (-336473755047106325706594885) branch5695 .nil)
    (Tr.node (0) branch5265 .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) .nil
    (Tr.node (0) branch5844 .nil)) (Tr.node (0) (Tr.node (-406504065040650406504065040)
    branch6470 .nil) (Tr.node (0) branch4874 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7248 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1540760143628126559839143008) (Tr.node (1714840364198133621692518939)
    (Tr.node (-909785210380448475686570927) branch6442 branch7239) (Tr.node (0) branch7241
    branch7242)) (Tr.node (0) (Tr.node (1380041539032767102942541542) branch7243 branch7054)
    (Tr.node (0) branch7245 branch7055))) (Tr.node (0) (Tr.node (1913218458450727928977632937)
    (Tr.node (1154614435864435864435864440) branch6852 branch7056) (Tr.node (0) branch7246
    branch7059)) (Tr.node (0) (Tr.node (1493595988867370446317814743) branch7247 branch6855)
    (Tr.node (0) branch6856 branch6857))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-617015098722415795586527297`. -/
def branch7249 : Tr ℤ :=
  (Tr.node (-617015098722415795586527297) (Tr.node (424382716049382716049382717) (Tr.node
    (-369822485207100591715976331) .nil (Tr.node (0) branch6453 .nil)) (Tr.node (0) .nil (Tr.node
    (0) branch5269 .nil))) (Tr.node (0) (Tr.node (-408496732026143790849673202) (Tr.node
    (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5392 .nil)) (Tr.node (0) (Tr.node
    (-393700787401574803149606299) branch6859 .nil) (Tr.node (0) branch4878 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-142450142450142450142450142`. -/
def branch7250 : Tr ℤ :=
  (Tr.node (-142450142450142450142450142) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7251 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) .nil .nil)
    (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947368) branch7250
    .nil) (Tr.node (0) branch5271 .nil))) (Tr.node (0) (Tr.node (394144144144144144144144145)
    (Tr.node (-181159420289855072463768115) .nil .nil) (Tr.node (0) branch5658 .nil)) (Tr.node
    (0) (Tr.node (-414593698175787728026533996) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1018931878306878306878306879`. -/
def branch7252 : Tr ℤ :=
  (Tr.node (1018931878306878306878306879) (Tr.node (-564449917898193760262725781) (Tr.node
    (339673913043478260869565217) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) branch6817 .nil) (Tr.node (0) branch5275
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) .nil .nil) (Tr.node
    (0) branch5660 .nil)) (Tr.node (0) (Tr.node (-319420783645655877342419080) branch5449 .nil)
    (Tr.node (0) branch4686 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-100644122383252818035426731`. -/
def branch7253 : Tr ℤ :=
  (Tr.node (-100644122383252818035426731) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-816061866513673742589405241`. -/
def branch7254 : Tr ℤ :=
  (Tr.node (-816061866513673742589405241) (Tr.node (627955082742316784869976360) (Tr.node
    (-401498929336188436830835118) .nil (Tr.node (0) branch5244 .nil)) (Tr.node (0) (Tr.node (0)
    branch7253 .nil) (Tr.node (0) branch5278 .nil))) (Tr.node (0) (Tr.node
    (459558823529411764705882353) (Tr.node (283446712018140589569160997) .nil .nil) (Tr.node (0)
    branch5265 .nil)) (Tr.node (0) (Tr.node (-288018433179723502304147465) .nil .nil) (Tr.node
    (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `863921957671957671957671960`. -/
def branch7255 : Tr ℤ :=
  (Tr.node (863921957671957671957671960) (Tr.node (-504772393538913362701908958) (Tr.node
    (-388198757763975155279503106) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) branch6610 .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-394570707070707070707070707) (Tr.node
    (-288350634371395617070357554) .nil .nil) (Tr.node (0) branch5856 .nil)) (Tr.node (0)
    (Tr.node (357142857142857142857142857) branch6425 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1128747795414462081128747799`. -/
def branch7256 : Tr ℤ :=
  (Tr.node (1128747795414462081128747799) (Tr.node (545634920634920634920634922) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch6070 .nil)) (Tr.node (0) (Tr.node (322997416020671834625322997) branch5869 .nil) .nil))
    (Tr.node (0) (Tr.node (-451496388028895768833849330) .nil (Tr.node (0) branch5667 .nil))
    (Tr.node (0) (Tr.node (269396551724137931034482759) branch6656 .nil) (Tr.node (0) branch4691
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7257 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1898844524569579365927467668) (Tr.node (-1216562519461343582578569692)
    (Tr.node (1114349096119929453262786600) branch7249 branch7062) (Tr.node (0) branch7251
    branch7064)) (Tr.node (0) (Tr.node (0) branch6862 branch7066) (Tr.node (0) branch7252
    branch6864))) (Tr.node (0) (Tr.node (0) (Tr.node (1302496693121693121693121695) branch7067
    branch7068) (Tr.node (0) branch7254 branch7069)) (Tr.node (0) (Tr.node
    (-1031495133938742961299352280) branch7255 branch6462) (Tr.node (0) branch7256 branch7071))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-607142857142857142857142859`. -/
def branch7258 : Tr ℤ :=
  (Tr.node (-607142857142857142857142859) (Tr.node (523915187376725838264299803) (Tr.node
    (-274122807017543859649122807) (Tr.node (183553597650513950073421439) .nil .nil) (Tr.node (0)
    branch6466 .nil)) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node
    (0) branch5474 .nil))) (Tr.node (0) (Tr.node (-492125984251968503937007874) (Tr.node
    (-279955207166853303471444568) .nil .nil) (Tr.node (0) branch5859 .nil)) (Tr.node (0)
    (Tr.node (0) branch6869 .nil) (Tr.node (0) branch4891 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-142287990893568582811610700`. -/
def branch7259 : Tr ℤ :=
  (Tr.node (-142287990893568582811610700) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `844172545561434450323339214`. -/
def branch7260 : Tr ℤ :=
  (Tr.node (844172545561434450323339214) (Tr.node (-518476621417797888386123681) (Tr.node
    (-393081761006289308176100629) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) branch7259 .nil) (Tr.node (0) branch5285
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) branch6871 .nil) (Tr.node (0) branch4696
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1000330687830687830687830688`. -/
def branch7261 : Tr ℤ :=
  (Tr.node (-1000330687830687830687830688) (Tr.node (-483473980309423347398030944) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) .nil .nil) (Tr.node (0) branch6267 .nil)) (Tr.node
    (0) (Tr.node (277777777777777777777777777) branch6383 .nil) .nil)) (Tr.node (0) (Tr.node
    (-513698630136986301369863013) (Tr.node (-186011904761904761904761904) .nil .nil) (Tr.node
    (0) branch5411 .nil)) (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) (Tr.node
    (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-744369717584003298289012576`. -/
def branch7262 : Tr ℤ :=
  (Tr.node (-744369717584003298289012576) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (192604006163328197226502311) .nil .nil) (Tr.node (0) branch6270 .nil)) (Tr.node (0)
    (Tr.node (336021505376344086021505376) branch6998 .nil) (Tr.node (0) branch5288 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (-263713080168776371308016877) branch6665 .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-737688237688237688237688238`. -/
def branch7263 : Tr ℤ :=
  (Tr.node (-737688237688237688237688238) (Tr.node (424382716049382716049382717) (Tr.node
    (-374251497005988023952095808) (Tr.node (-246791707798617966436327739) .nil .nil) (Tr.node
    (0) branch5760 .nil)) (Tr.node (0) (Tr.node (247524752475247524752475247) .nil .nil) .nil))
    (Tr.node (0) (Tr.node (-434027777777777777777777777) (Tr.node (-282485875706214689265536723)
    .nil .nil) (Tr.node (0) branch5867 .nil)) (Tr.node (0) (Tr.node (330687830687830687830687830)
    branch6875 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `982490949596212754107490951`. -/
def branch7264 : Tr ℤ :=
  (Tr.node (982490949596212754107490951) (Tr.node (502558479532163742690058480) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) (Tr.node (0) branch6273 .nil)) (Tr.node
    (0) (Tr.node (318877551020408163265306122) branch6547 .nil) (Tr.node (0) branch4686 .nil)))
    (Tr.node (0) (Tr.node (405092592592592592592592593) .nil (Tr.node (0) branch5275 .nil))
    (Tr.node (0) (Tr.node (-325520833333333333333333333) branch6668 .nil) (Tr.node (0) branch4703
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-98116169544740973312401883`. -/
def branch7265 : Tr ℤ :=
  (Tr.node (-98116169544740973312401883) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `806051587301587301587301589`. -/
def branch7266 : Tr ℤ :=
  (Tr.node (806051587301587301587301589) (Tr.node (-588037634408602150537634408) (Tr.node
    (337230215827338129496402878) .nil (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node
    (-337381916329284750337381916) branch7265 .nil) (Tr.node (0) branch5292 .nil))) (Tr.node (0)
    (Tr.node (-525210084033613445378151261) .nil (Tr.node (0) branch5869 .nil)) (Tr.node (0)
    (Tr.node (-284090909090909090909090909) branch6878 .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7267 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-581641285956006768189509306) (Tr.node (-413907284768211920529801324)
    (Tr.node (243664717348927875243664717) .nil .nil) (Tr.node (0) branch5760 .nil)) (Tr.node (0)
    (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4452 .nil))) (Tr.node (0) (Tr.node
    (480030721966205837173579109) (Tr.node (-298685782556750298685782556) .nil .nil) (Tr.node (0)
    branch4686 .nil)) (Tr.node (0) (Tr.node (306372549019607843137254902) .nil .nil) (Tr.node (0)
    branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2455936003879881678769356961`. -/
def branch7268 : Tr ℤ :=
  (Tr.node (-2455936003879881678769356961) (Tr.node (2439918840160338776837121959) (Tr.node
    (1746030796121580879173786176) (Tr.node (0) branch7258 branch7074) (Tr.node (0) branch7260
    branch7076)) (Tr.node (0) (Tr.node (-1099391998514805532349392002) branch7261 branch7078)
    (Tr.node (0) branch7262 branch7080))) (Tr.node (0) (Tr.node (-1272298332608025245691517636)
    (Tr.node (-875074872716382150344414500) branch7263 branch6667) (Tr.node (0) branch7264
    branch7083)) (Tr.node (0) (Tr.node (0) branch7266 branch7086) (Tr.node (0) branch7267
    branch6474))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-883556547619047619047619049`. -/
def branch7269 : Tr ℤ :=
  (Tr.node (-883556547619047619047619049) (Tr.node (520833333333333333333333334) (Tr.node
    (370919881305637982195845697) .nil (Tr.node (0) branch6476 .nil)) (Tr.node (0) (Tr.node
    (308641975308641975308641975) .nil .nil) (Tr.node (0) branch5295 .nil))) (Tr.node (0)
    (Tr.node (452898550724637681159420290) .nil (Tr.node (0) branch4938 .nil)) (Tr.node (0)
    (Tr.node (-394944707740916271721958925) .nil .nil) (Tr.node (0) branch4829 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-143926309729418537708693149`. -/
def branch7270 : Tr ℤ :=
  (Tr.node (-143926309729418537708693149) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1036605118237771298995788795`. -/
def branch7271 : Tr ℤ :=
  (Tr.node (1036605118237771298995788795) (Tr.node (516141141141141141141141143) (Tr.node (0)
    .nil (Tr.node (0) branch6283 .nil)) (Tr.node (0) (Tr.node (-350631136044880785413744740)
    branch7270 .nil) (Tr.node (0) branch5095 .nil))) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (-208333333333333333333333333) .nil .nil) (Tr.node (0)
    branch5491 .nil)) (Tr.node (0) (Tr.node (-320512820512820512820512821) .nil .nil) (Tr.node
    (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `125250501002004008016032064`. -/
def branch7272 : Tr ℤ :=
  (Tr.node (125250501002004008016032064) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1045800264550264550264550265`. -/
def branch7273 : Tr ℤ :=
  (Tr.node (1045800264550264550264550265) (Tr.node (620039682539682539682539683) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) .nil .nil) (Tr.node (0) branch6288 .nil)) (Tr.node
    (0) (Tr.node (0) branch7272 .nil) (Tr.node (0) branch5304 .nil))) (Tr.node (0) (Tr.node
    (462962962962962962962962963) (Tr.node (-212585034013605442176870748) .nil .nil) (Tr.node (0)
    branch5684 .nil)) (Tr.node (0) (Tr.node (-421585160202360876897133220) branch6174 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-141964792731402612152186257`. -/
def branch7274 : Tr ℤ :=
  (Tr.node (-141964792731402612152186257) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7275 : Tr ℤ :=
  (Tr.node (0) (Tr.node (477430555555555555555555556) (Tr.node (389408099688473520249221183) .nil
    (Tr.node (0) branch5908 .nil)) (Tr.node (0) (Tr.node (296208530805687203791469194) branch7274
    .nil) .nil)) (Tr.node (0) (Tr.node (385802469135802469135802470) (Tr.node
    (216637781629116117850953206) .nil .nil) (Tr.node (0) branch5883 .nil)) (Tr.node (0) (Tr.node
    (341530054644808743169398907) branch6888 .nil) (Tr.node (0) branch4713 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7276 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-582298136645962732919254660) (Tr.node (-449640287769784172661870504)
    (Tr.node (224014336917562724014336917) .nil .nil) (Tr.node (0) branch6046 .nil)) (Tr.node (0)
    (Tr.node (0) branch7097 .nil) (Tr.node (0) branch5102 .nil))) (Tr.node (0) (Tr.node
    (434027777777777777777777777) (Tr.node (-312109862671660424469413233) .nil .nil) (Tr.node (0)
    branch5278 .nil)) (Tr.node (0) (Tr.node (-344036697247706422018348624) .nil .nil) (Tr.node
    (0) branch4510 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-90187590187590187590187590`. -/
def branch7277 : Tr ℤ :=
  (Tr.node (-90187590187590187590187590) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1062552213868003341687552214`. -/
def branch7278 : Tr ℤ :=
  (Tr.node (1062552213868003341687552214) (Tr.node (686369509043927648578811370) (Tr.node
    (347222222222222222222222222) .nil (Tr.node (0) branch6094 .nil)) (Tr.node (0) (Tr.node
    (-354609929078014184397163120) branch7277 .nil) (Tr.node (0) branch4808 .nil))) (Tr.node (0)
    (Tr.node (-454309449636552440290758049) (Tr.node (-300120048019207683073229291) .nil .nil)
    (Tr.node (0) branch5687 .nil)) (Tr.node (0) (Tr.node (324675324675324675324675324) branch6683
    .nil) (Tr.node (0) branch4715 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7279 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3075006523249261839323806388) (Tr.node (0) (Tr.node
    (-722291840712893344472291842) branch7269 branch7089) (Tr.node (0) branch7090 branch7091))
    (Tr.node (0) (Tr.node (-922888799974807676989961975) branch6883 branch7093) (Tr.node (0)
    branch7271 branch6886))) (Tr.node (0) (Tr.node (-1428515973843851699278300162) (Tr.node
    (-1725777116402116402116402119) branch7094 branch7095) (Tr.node (0) branch7273 branch6682))
    (Tr.node (0) (Tr.node (-953718183582617394419627280) branch7275 branch7276) (Tr.node (0)
    branch7278 branch6892))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `972687251984126984126984129`. -/
def branch7280 : Tr ℤ :=
  (Tr.node (972687251984126984126984129) (Tr.node (477430555555555555555555556) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) .nil .nil) (Tr.node (0) branch6293 .nil)) (Tr.node
    (0) (Tr.node (319284802043422733077905491) branch5695 .nil) (Tr.node (0) branch5309 .nil)))
    (Tr.node (0) (Tr.node (443262411347517730496453901) (Tr.node (217013888888888888888888888)
    .nil .nil) (Tr.node (0) branch5889 .nil)) (Tr.node (0) (Tr.node (359195402298850574712643678)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-851989118498552460816611763`. -/
def branch7281 : Tr ℤ :=
  (Tr.node (-851989118498552460816611763) (Tr.node (-552208835341365461847389559) (Tr.node
    (378787878787878787878787879) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) branch6784 .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-294985250737463126843657817) .nil .nil) (Tr.node (0) branch5693
    .nil)) (Tr.node (0) (Tr.node (-236742424242424242424242424) branch5436 .nil) (Tr.node (0)
    branch4722 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7282 : Tr ℤ :=
  (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node (-336021505376344086021505376)
    (Tr.node (236742424242424242424242424) .nil .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0)
    (Tr.node (-329163923633969716919025674) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (468750000000000000000000000) .nil (Tr.node (0) branch5896 .nil)) (Tr.node (0) (Tr.node (0)
    branch6900 .nil) (Tr.node (0) branch4918 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-89031339031339031339031339`. -/
def branch7283 : Tr ℤ :=
  (Tr.node (-89031339031339031339031339) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-684807256235827664399092973`. -/
def branch7284 : Tr ℤ :=
  (Tr.node (-684807256235827664399092973) (Tr.node (-620039682539682539682539683) (Tr.node
    (-297619047619047619047619047) .nil (Tr.node (0) branch6298 .nil)) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) branch7283 .nil) (Tr.node (0) branch5316 .nil))) (Tr.node (0)
    (Tr.node (-424551188743328481319747696) (Tr.node (267094017094017094017094017) .nil .nil)
    (Tr.node (0) branch5695 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    branch6693 .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-141442715700141442715700141`. -/
def branch7285 : Tr ℤ :=
  (Tr.node (-141442715700141442715700141) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `863921957671957671957671959`. -/
def branch7286 : Tr ℤ :=
  (Tr.node (863921957671957671957671959) (Tr.node (0) (Tr.node (-384615384615384615384615384)
    (Tr.node (218531468531468531468531468) .nil .nil) (Tr.node (0) branch6300 .nil)) (Tr.node (0)
    (Tr.node (252016129032258064516129032) branch7285 .nil) (Tr.node (0) branch5318 .nil)))
    (Tr.node (0) (Tr.node (520833333333333333333333333) (Tr.node (-220458553791887125220458553)
    .nil .nil) (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (385802469135802469135802469)
    branch6174 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1297949735449735449735449738`. -/
def branch7287 : Tr ℤ :=
  (Tr.node (-1297949735449735449735449738) (Tr.node (-574352548036758563074352548) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) (Tr.node (0)
    branch5887 .nil)) (Tr.node (0) (Tr.node (292397660818713450292397660) branch6932 .nil)
    (Tr.node (0) branch4966 .nil))) (Tr.node (0) (Tr.node (-337577160493827160493827161) .nil
    (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node (-321336760925449871465295630)
    branch6698 .nil) (Tr.node (0) branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7288 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-560094886663152345809172379) (Tr.node (398089171974522292993630573)
    (Tr.node (-276701715550636413945766463) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) branch6176 .nil) (Tr.node (0) branch4923 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5508 .nil))
    (Tr.node (0) (Tr.node (344669117647058823529411764) branch6495 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2028446724111704284719334262`. -/
def branch7289 : Tr ℤ :=
  (Tr.node (-2028446724111704284719334262) (Tr.node (-1370379512332919332391447215) (Tr.node (0)
    (Tr.node (1230089836860670194003527338) branch6895 branch6687) (Tr.node (0) branch7280
    branch7101)) (Tr.node (0) (Tr.node (0) branch6898 branch7102) (Tr.node (0) branch7281
    branch7103))) (Tr.node (0) (Tr.node (1816675278128513921982412950) (Tr.node
    (1157407407407407407407407409) branch7282 branch7104) (Tr.node (0) branch7284 branch7106))
    (Tr.node (0) (Tr.node (-957935210100433284976922554) branch7286 branch6697) (Tr.node (0)
    branch7287 branch7288))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `562169312169312169312169314`. -/
def branch7290 : Tr ℤ :=
  (Tr.node (562169312169312169312169314) (Tr.node (-536151960784313725490196078) (Tr.node
    (-369458128078817733990147783) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    .nil .nil) (Tr.node (0) branch5511 .nil))) (Tr.node (0) (Tr.node
    (469924812030075187969924812) (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch5903 .nil)) (Tr.node (0) (Tr.node (0) branch6907 .nil) (Tr.node (0) branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `821357071357071357071357074`. -/
def branch7291 : Tr ℤ :=
  (Tr.node (821357071357071357071357074) (Tr.node (-522019741837509491268033410) (Tr.node
    (-394321766561514195583596215) (Tr.node (231481481481481481481481481) .nil .nil) (Tr.node (0)
    branch6307 .nil)) (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0) branch5322 .nil)))
    (Tr.node (0) (Tr.node (448994252873563218390804598) (Tr.node (254065040650406504065040650)
    .nil .nil) (Tr.node (0) branch5703 .nil)) (Tr.node (0) (Tr.node (390625000000000000000000000)
    branch6909 .nil) (Tr.node (0) branch4732 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-108225108225108225108225108`. -/
def branch7292 : Tr ℤ :=
  (Tr.node (-108225108225108225108225108) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1054067460317460317460317461`. -/
def branch7293 : Tr ℤ :=
  (Tr.node (-1054067460317460317460317461) (Tr.node (-486553432413305024769992924) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) (Tr.node
    (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch7292 .nil) (Tr.node (0) branch5325
    .nil))) (Tr.node (0) (Tr.node (-515818431911966987620357634) .nil (Tr.node (0) branch4724
    .nil)) (Tr.node (0) (Tr.node (-403551251008878127522195318) branch6911 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `917658730158730158730158733`. -/
def branch7294 : Tr ℤ :=
  (Tr.node (917658730158730158730158733) (Tr.node (651041666666666666666666667) (Tr.node
    (372023809523809523809523810) (Tr.node (137061403508771929824561403) .nil .nil) (Tr.node (0)
    branch5499 .nil)) (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil .nil) (Tr.node
    (0) branch5327 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296384113811499703615886188) .nil
    .nil) (Tr.node (0) branch5705 .nil)) (Tr.node (0) (Tr.node (0) branch6705 .nil) (Tr.node (0)
    branch4735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-747268604411461554318697177`. -/
def branch7295 : Tr ℤ :=
  (Tr.node (-747268604411461554318697177) (Tr.node (520833333333333333333333334) (Tr.node
    (-375375375375375375375375375) (Tr.node (205761316872427983539094650) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5329
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) .nil .nil) (Tr.node
    (0) branch5910 .nil)) (Tr.node (0) (Tr.node (368188512518409425625920471) branch6914 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `137741046831955922865013774`. -/
def branch7296 : Tr ℤ :=
  (Tr.node (137741046831955922865013774) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7297 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) (Tr.node
    (-255232261357835630423685553) .nil .nil) (Tr.node (0) branch6312 .nil)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) branch7296 .nil) .nil)) (Tr.node (0) (Tr.node
    (405092592592592592592592593) (Tr.node (-182748538011695906432748538) .nil .nil) (Tr.node (0)
    branch4878 .nil)) (Tr.node (0) (Tr.node (-419815281276238455079764903) branch6176 .nil)
    (Tr.node (0) branch4739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `106292517006802721088435374`. -/
def branch7298 : Tr ℤ :=
  (Tr.node (106292517006802721088435374) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-727845577091808247587142061`. -/
def branch7299 : Tr ℤ :=
  (Tr.node (-727845577091808247587142061) (Tr.node (0) (Tr.node (-387797311271975180972078594)
    (Tr.node (188253012048192771084337349) .nil .nil) (Tr.node (0) branch6314 .nil)) (Tr.node (0)
    (Tr.node (-338066260987153482082488167) branch7298 .nil) (Tr.node (0) branch4764 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-288184438040345821325648414) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (-254065040650406504065040650) branch6916 .nil) (Tr.node (0) branch4741 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-849132863021751910640799532`. -/
def branch7300 : Tr ℤ :=
  (Tr.node (-849132863021751910640799532) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) .nil .nil) (Tr.node (0) branch6316 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132 .nil)))
    (Tr.node (0) (Tr.node (482253086419753086419753086) (Tr.node (276854928017718715393133997)
    .nil .nil) (Tr.node (0) branch5116 .nil)) (Tr.node (0) (Tr.node (282379518072289156626506024)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7301 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1194443200925682790168050242) (Tr.node
    (1165674603174603174603174606) branch7290 branch7109) (Tr.node (0) branch7291 branch7111))
    (Tr.node (0) (Tr.node (-1000465723696213714362534692) branch7293 branch7113) (Tr.node (0)
    branch7294 branch7115))) (Tr.node (0) (Tr.node (2117725326746307804265792219) (Tr.node
    (1232205845301083396321491562) branch7295 branch7117) (Tr.node (0) branch7297 branch7120))
    (Tr.node (0) (Tr.node (1509096980930862509809878237) branch7299 branch7123) (Tr.node (0)
    branch7300 branch6507))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `823767006802721088435374151`. -/
def branch7302 : Tr ℤ :=
  (Tr.node (823767006802721088435374151) (Tr.node (-452005259697567389875082183) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node
    (0) branch6509 .nil)) (Tr.node (0) (Tr.node (-326583932070542129327237099) .nil .nil)
    (Tr.node (0) branch4914 .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5325 .nil))
    (Tr.node (0) (Tr.node (-392156862745098039215686274) branch6920 .nil) (Tr.node (0) branch4936
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7303 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-604661389621811785400175903) (Tr.node (388198757763975155279503106)
    (Tr.node (228102189781021897810218978) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (192901234567901234567901234) branch6530 .nil) (Tr.node (0) branch5135 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (289351851851851851851851851) .nil .nil) (Tr.node (0) branch5711 .nil))
    (Tr.node (0) (Tr.node (-326939843068875326939843069) branch6713 .nil) (Tr.node (0) branch4744
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-640862405568287921229097701`. -/
def branch7304 : Tr ℤ :=
  (Tr.node (-640862405568287921229097701) (Tr.node (-607638888888888888888888889) (Tr.node
    (372023809523809523809523810) (Tr.node (189393939393939393939393939) .nil .nil) (Tr.node (0)
    branch6319 .nil)) (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0)
    branch4749 .nil))) (Tr.node (0) (Tr.node (379774305555555555555555556) (Tr.node
    (-220458553791887125220458553) .nil .nil) (Tr.node (0) branch5713 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4746 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7305 : Tr ℤ :=
  (Tr.node (0) (Tr.node (548245614035087719298245615) (Tr.node (-416666666666666666666666666)
    (Tr.node (-270124257158292814694759589) .nil .nil) (Tr.node (0) branch6121 .nil)) (Tr.node
    (0) (Tr.node (-373412994772218073188946975) branch6337 .nil) .nil)) (Tr.node (0) (Tr.node
    (444613821138211382113821139) (Tr.node (234962406015037593984962406) .nil .nil) (Tr.node (0)
    branch5528 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466) branch6512 .nil)
    (Tr.node (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `719246031746031746031746033`. -/
def branch7306 : Tr ℤ :=
  (Tr.node (719246031746031746031746033) (Tr.node (442406692406692406692406694) (Tr.node
    (-379939209726443768996960487) (Tr.node (-248632521133764296369965191) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch6337 .nil) (Tr.node (0) branch5336 .nil))) (Tr.node (0)
    (Tr.node (512295081967213114754098360) .nil (Tr.node (0) branch5919 .nil)) (Tr.node (0)
    (Tr.node (-289351851851851851851851851) branch6922 .nil) (Tr.node (0) branch4938 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1076961233211233211233211236`. -/
def branch7307 : Tr ℤ :=
  (Tr.node (1076961233211233211233211236) (Tr.node (-557583130575831305758313058) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) (Tr.node (0) branch6322 .nil)) (Tr.node (0)
    (Tr.node (328947368421052631578947368) branch6833 .nil) (Tr.node (0) branch5338 .nil)))
    (Tr.node (0) (Tr.node (414299242424242424242424242) .nil (Tr.node (0) branch4951 .nil))
    (Tr.node (0) (Tr.node (-318066157760814249363867684) .nil .nil) (Tr.node (0) branch4749
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `864408263305322128851540618`. -/
def branch7308 : Tr ℤ :=
  (Tr.node (864408263305322128851540618) (Tr.node (0) (Tr.node (310945273631840796019900497)
    (Tr.node (-161082474226804123711340206) .nil .nil) (Tr.node (0) branch6516 .nil)) (Tr.node
    (0) (Tr.node (305250305250305250305250305) .nil .nil) (Tr.node (0) branch5340 .nil)))
    (Tr.node (0) (Tr.node (-502008032128514056224899598) (Tr.node (-282326369282891022021456804)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (297619047619047619047619047) branch6925 .nil)
    (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-142897970848813946841954844`. -/
def branch7309 : Tr ℤ :=
  (Tr.node (-142897970848813946841954844) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `841187169312169312169312172`. -/
def branch7310 : Tr ℤ :=
  (Tr.node (841187169312169312169312172) (Tr.node (-536690085870413739266198283) (Tr.node
    (-399361022364217252396166134) .nil (Tr.node (0) branch6325 .nil)) (Tr.node (0) (Tr.node
    (258264462809917355371900826) branch7309 .nil) .nil)) (Tr.node (0) (Tr.node
    (372023809523809523809523809) (Tr.node (-292911540714704159343878148) .nil .nil) (Tr.node (0)
    branch5719 .nil)) (Tr.node (0) (Tr.node (-418410041841004184100418410) branch6720 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7311 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (385802469135802469135802469)
    (Tr.node (-250626566416040100250626566) .nil .nil) (Tr.node (0) branch6327 .nil)) (Tr.node
    (0) (Tr.node (280583613916947250280583613) branch5930 .nil) .nil)) (Tr.node (0) (Tr.node
    (-524475524475524475524475525) (Tr.node (-201612903225806451612903225) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (372023809523809523809523809) branch5921 .nil) (Tr.node (0) branch4942
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `108131487889273356401384083`. -/
def branch7312 : Tr ℤ :=
  (Tr.node (108131487889273356401384083) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-824697384949183510334589473`. -/
def branch7313 : Tr ℤ :=
  (Tr.node (-824697384949183510334589473) (Tr.node (670770202020202020202020202) (Tr.node (0)
    .nil (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node (-352360817477096546863988724)
    branch7312 .nil) (Tr.node (0) branch5146 .nil))) (Tr.node (0) (Tr.node
    (-448028673835125448028673836) (Tr.node (280583613916947250280583613) .nil .nil) (Tr.node (0)
    branch5721 .nil)) (Tr.node (0) (Tr.node (0) branch6722 .nil) (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4014703703205315498928387919`. -/
def branch7314 : Tr ℤ :=
  (Tr.node (4014703703205315498928387919) (Tr.node (-1792470407925574145995534703) (Tr.node (0)
    (Tr.node (0) branch7302 branch7303) (Tr.node (0) branch7304 branch7305)) (Tr.node (0)
    (Tr.node (-1087310767761895581444453628) branch7306 branch7127) (Tr.node (0) branch7307
    branch7129))) (Tr.node (0) (Tr.node (1905080752914217558328362439) (Tr.node
    (1186687059082892416225749564) branch7308 branch7131) (Tr.node (0) branch7310 branch6927))
    (Tr.node (0) (Tr.node (-870136199083567504620136202) branch7311 branch7133) (Tr.node (0)
    branch7313 branch6930))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `799724651765468091998704245`. -/
def branch7315 : Tr ℤ :=
  (Tr.node (799724651765468091998704245) (Tr.node (-459251837007348029392117569) (Tr.node
    (355113636363636363636363636) (Tr.node (227479526842584167424931756) .nil .nil) (Tr.node (0)
    branch6524 .nil)) (Tr.node (0) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch5344 .nil))) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (-281056773468240584598088813) .nil .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0)
    (Tr.node (370370370370370370370370370) branch6932 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-142571998859424009124607927`. -/
def branch7316 : Tr ℤ :=
  (Tr.node (-142571998859424009124607927) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1091269841269841269841269844`. -/
def branch7317 : Tr ℤ :=
  (Tr.node (-1091269841269841269841269844) (Tr.node (477430555555555555555555556) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0)
    branch6332 .nil)) (Tr.node (0) (Tr.node (-342700479780671692940370116) branch7316 .nil)
    (Tr.node (0) branch5346 .nil))) (Tr.node (0) (Tr.node (-422093584177520501688374337) .nil
    (Tr.node (0) branch5727 .nil)) (Tr.node (0) (Tr.node (-313283208020050125313283208)
    branch6934 .nil) (Tr.node (0) branch4757 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-92455621301775147928994082`. -/
def branch7318 : Tr ℤ :=
  (Tr.node (-92455621301775147928994082) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-818099751749040848566914920`. -/
def branch7319 : Tr ℤ :=
  (Tr.node (-818099751749040848566914920) (Tr.node (567574786324786324786324787) (Tr.node
    (360576923076923076923076923) .nil (Tr.node (0) branch6334 .nil)) (Tr.node (0) (Tr.node
    (306372549019607843137254901) branch7318 .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (250000000000000000000000000) .nil .nil) (Tr.node (0) branch5930 .nil))
    (Tr.node (0) (Tr.node (303398058252427184466019417) branch6936 .nil) (Tr.node (0) branch4949
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-143884892086330935251798561`. -/
def branch7320 : Tr ℤ :=
  (Tr.node (-143884892086330935251798561) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-779815894611812979159917938`. -/
def branch7321 : Tr ℤ :=
  (Tr.node (-779815894611812979159917938) (Tr.node (-651041666666666666666666667) (Tr.node
    (390625000000000000000000000) (Tr.node (-257864878803506962351727694) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (0) branch7320 .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (247279920870425321463897131) .nil .nil) (Tr.node (0)
    branch5730 .nil)) (Tr.node (0) (Tr.node (-320239111870196413321947054) branch6730 .nil)
    (Tr.node (0) branch4759 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7322 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-402792696025778732545649839) (Tr.node
    (191717791411042944785276073) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0) (Tr.node
    (288350634371395617070357554) branch6504 .nil) (Tr.node (0) branch5354 .nil))) (Tr.node (0)
    (Tr.node (405092592592592592592592593) (Tr.node (284090909090909090909090909) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807) branch6734 .nil) (Tr.node (0)
    branch4762 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `118203309692671394799054373`. -/
def branch7323 : Tr ℤ :=
  (Tr.node (118203309692671394799054373) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-742775742775742775742775744`. -/
def branch7324 : Tr ℤ :=
  (Tr.node (-742775742775742775742775744) (Tr.node (471536351165980795610425242) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) branch7323 .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288850375505488157134604274) .nil .nil) (Tr.node (0) branch5938
    .nil)) (Tr.node (0) (Tr.node (-410172272354388843314191960) branch6174 .nil) (Tr.node (0)
    branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7325 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-749684343434343434343434343) (Tr.node (-449101796407185628742514970)
    .nil (Tr.node (0) branch6143 .nil)) (Tr.node (0) (Tr.node (-371195248700816629547141796)
    branch7142 .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0) (Tr.node
    (462962962962962962962962963) (Tr.node (259605399792315680166147455) .nil .nil) (Tr.node (0)
    branch4966 .nil)) (Tr.node (0) (Tr.node (343406593406593406593406593) branch6535 .nil)
    (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-144550448106389129806302399`. -/
def branch7326 : Tr ℤ :=
  (Tr.node (-144550448106389129806302399) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7327 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-592161929371231696813092163) (Tr.node (416666666666666666666666666)
    (Tr.node (216450216450216450216450216) .nil .nil) (Tr.node (0) branch4938 .nil)) (Tr.node (0)
    (Tr.node (-279017857142857142857142857) branch7326 .nil) .nil)) (Tr.node (0) (Tr.node
    (484496124031007751937984496) (Tr.node (-204248366013071895424836601) .nil .nil) (Tr.node (0)
    branch5736 .nil)) (Tr.node (0) (Tr.node (-324675324675324675324675324) branch6738 .nil)
    (Tr.node (0) branch4766 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7328 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1871347348134883813126743464) (Tr.node (-1246073886426966638378078017)
    (Tr.node (-716011042097998619737750177) branch7315 branch6727) (Tr.node (0) branch7317
    branch7136)) (Tr.node (0) (Tr.node (-1801782246546500932465844751) branch7319 branch7137)
    (Tr.node (0) branch7321 branch6940))) (Tr.node (0) (Tr.node (2337136007685350087845890926)
    (Tr.node (-1042167708834375501042167713) branch7139 branch7140) (Tr.node (0) branch7322
    branch6736)) (Tr.node (0) (Tr.node (1555046668122326017062859171) branch7324 branch7325)
    (Tr.node (0) branch7327 branch7144))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `120598166907863000482392667`. -/
def branch7329 : Tr ℤ :=
  (Tr.node (120598166907863000482392667) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7330 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-601487314085739282589676292) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) (Tr.node (0) branch6147 .nil)) (Tr.node
    (0) (Tr.node (0) branch7329 .nil) (Tr.node (0) branch5157 .nil))) (Tr.node (0) (Tr.node
    (428921568627450980392156863) .nil (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node
    (-326370757180156657963446475) branch6741 .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `131787032156035846072746441`. -/
def branch7331 : Tr ℤ :=
  (Tr.node (131787032156035846072746441) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `859788359788359788359788361`. -/
def branch7332 : Tr ℤ :=
  (Tr.node (859788359788359788359788361) (Tr.node (569661458333333333333333334) (Tr.node
    (-391849529780564263322884013) (Tr.node (237416904083570750237416904) .nil .nil) (Tr.node (0)
    branch6341 .nil)) (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7331 .nil)
    (Tr.node (0) branch5359 .nil))) (Tr.node (0) (Tr.node (445156695156695156695156695) (Tr.node
    (-289855072463768115942028985) .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0)
    (Tr.node (0) branch6947 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7333 : Tr ℤ :=
  (Tr.node (0) (Tr.node (737028301886792452830188680) (Tr.node (-452352231604342581423401689)
    (Tr.node (148809523809523809523809523) .nil .nil) (Tr.node (0) branch5169 .nil)) (Tr.node (0)
    (Tr.node (325520833333333333333333333) .nil .nil) (Tr.node (0) branch5159 .nil))) (Tr.node
    (0) (Tr.node (543478260869565217391304348) (Tr.node (300480769230769230769230769) .nil .nil)
    (Tr.node (0) branch5552 .nil)) (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0)
    branch4564 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7334 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-480433263452131376659678547) (Tr.node (378787878787878787878787878)
    .nil (Tr.node (0) branch6343 .nil)) (Tr.node (0) (Tr.node (-333111259160559626915389740)
    branch5695 .nil) .nil)) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (213310580204778156996587030) .nil .nil) (Tr.node (0) branch4566 .nil)) (Tr.node (0) (Tr.node
    (378787878787878787878787878) branch6949 .nil) (Tr.node (0) branch4963 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-102124183006535947712418300`. -/
def branch7335 : Tr ℤ :=
  (Tr.node (-102124183006535947712418300) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-862842483065413001718734204`. -/
def branch7336 : Tr ℤ :=
  (Tr.node (-862842483065413001718734204) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch6159
    .nil)) (Tr.node (0) (Tr.node (0) branch7335 .nil) (Tr.node (0) branch5362 .nil))) (Tr.node
    (0) (Tr.node (379774305555555555555555556) (Tr.node (245821042281219272369714847) .nil .nil)
    (Tr.node (0) branch5743 .nil)) (Tr.node (0) (Tr.node (317258883248730964467005076) branch6425
    .nil) (Tr.node (0) branch4773 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `811688311688311688311688312`. -/
def branch7337 : Tr ℤ :=
  (Tr.node (811688311688311688311688312) (Tr.node (526094276094276094276094276) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) .nil .nil) (Tr.node (0) branch6542 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch5364 .nil))) (Tr.node (0) (Tr.node (500000000000000000000000000)
    (Tr.node (234741784037558685446009389) .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0)
    (Tr.node (-396510705789056304520222045) branch6953 .nil) (Tr.node (0) branch4968 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-142816338189088831762353613`. -/
def branch7338 : Tr ℤ :=
  (Tr.node (-142816338189088831762353613) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1067157186948853615520282190`. -/
def branch7339 : Tr ℤ :=
  (Tr.node (-1067157186948853615520282190) (Tr.node (-534188034188034188034188035) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) branch7338 .nil) (Tr.node (0) branch4885 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-204248366013071895424836601) .nil .nil) (Tr.node (0)
    branch5746 .nil)) (Tr.node (0) (Tr.node (-417710944026733500417710944) .nil .nil) (Tr.node
    (0) branch4776 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-706542779713511420828494002`. -/
def branch7340 : Tr ℤ :=
  (Tr.node (-706542779713511420828494002) (Tr.node (574945887445887445887445888) (Tr.node
    (320512820512820512820512821) .nil (Tr.node (0) branch6049 .nil)) (Tr.node (0) (Tr.node
    (-336700336700336700336700336) .nil .nil) (Tr.node (0) branch5367 .nil))) (Tr.node (0)
    (Tr.node (-523012552301255230125523013) .nil (Tr.node (0) branch5705 .nil)) (Tr.node (0)
    (Tr.node (0) branch6957 .nil) (Tr.node (0) branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `126008064516129032258064516`. -/
def branch7341 : Tr ℤ :=
  (Tr.node (126008064516129032258064516) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-812999549701677361251829340`. -/
def branch7342 : Tr ℤ :=
  (Tr.node (-812999549701677361251829340) (Tr.node (528033794162826420890937021) (Tr.node
    (390625000000000000000000000) (Tr.node (215331610680447889750215331) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) branch7341 .nil) (Tr.node (0) branch5164
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node
    (0) branch5288 .nil)) (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil) (Tr.node
    (0) branch4779 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7343 : Tr ℤ :=
  (Tr.node (0) (Tr.node (768849206349206349206349207) (Tr.node (418526785714285714285714286) .nil
    (Tr.node (0) branch5952 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    branch6934 .nil) (Tr.node (0) branch4973 .nil))) (Tr.node (0) (Tr.node
    (-555555555555555555555555556) (Tr.node (304878048780487804878048780) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (361271676300578034682080924) branch6549 .nil) (Tr.node (0) branch4576
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7344 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2518955785457101603254461691) (Tr.node (0) (Tr.node
    (1209372637944066515495086926) branch6946 branch7330) (Tr.node (0) branch7332 branch7333))
    (Tr.node (0) (Tr.node (1361911723753829016986911725) branch7334 branch7148) (Tr.node (0)
    branch7336 branch6747))) (Tr.node (0) (Tr.node (-1084597785331276237542535804) (Tr.node
    (1131572420634920634920634923) branch7337 branch7150) (Tr.node (0) branch7339 branch7151))
    (Tr.node (0) (Tr.node (0) branch7340 branch7152) (Tr.node (0) branch7342 branch7343))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `106837606837606837606837606`. -/
def branch7345 : Tr ℤ :=
  (Tr.node (106837606837606837606837606) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7346 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (344669117647058823529411764) (Tr.node
    (-157828282828282828282828282) .nil .nil) (Tr.node (0) branch6352 .nil)) (Tr.node (0)
    (Tr.node (325520833333333333333333333) branch7345 .nil) (Tr.node (0) branch5372 .nil)))
    (Tr.node (0) (Tr.node (449640287769784172661870504) (Tr.node (-291205591147350029120559114)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-281531531531531531531531531) branch6962 .nil)
    (Tr.node (0) branch4782 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `137892995035852178709321566`. -/
def branch7347 : Tr ℤ :=
  (Tr.node (137892995035852178709321566) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7348 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-488628287135749822316986498) (Tr.node (365497076023391812865497076)
    (Tr.node (235849056603773584905660377) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) branch7347 .nil) (Tr.node (0) branch4724 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (264550264550264550264550264) .nil .nil) (Tr.node (0) branch5958 .nil))
    (Tr.node (0) (Tr.node (-404203718674211802748585286) branch6964 .nil) (Tr.node (0) branch4977
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7349 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-565843621399176954732510289) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-349895031490552834149755073) branch6583 .nil) .nil)) (Tr.node (0) (Tr.node
    (-441250630358043368633383763) (Tr.node (222419928825622775800711743) .nil .nil) (Tr.node (0)
    branch5754 .nil)) (Tr.node (0) (Tr.node (-229779411764705882352941176) branch5921 .nil)
    (Tr.node (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `949694113756613756613756617`. -/
def branch7350 : Tr ℤ :=
  (Tr.node (949694113756613756613756617) (Tr.node (0) (Tr.node (334224598930481283422459893)
    (Tr.node (-202922077922077922077922077) .nil .nil) (Tr.node (0) branch6358 .nil)) (Tr.node
    (0) (Tr.node (0) branch6176 .nil) (Tr.node (0) branch5378 .nil))) (Tr.node (0) (Tr.node
    (-413359788359788359788359789) (Tr.node (277777777777777777777777777) .nil .nil) (Tr.node (0)
    branch5757 .nil)) (Tr.node (0) (Tr.node (-420521446593776282590412111) branch6759 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `943211880711880711880711882`. -/
def branch7351 : Tr ℤ :=
  (Tr.node (943211880711880711880711882) (Tr.node (572344322344322344322344323) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-338524035206499661475964793) branch5760 .nil) (Tr.node (0) branch5380
    .nil))) (Tr.node (0) (Tr.node (378787878787878787878787879) .nil (Tr.node (0) branch5964
    .nil)) (Tr.node (0) (Tr.node (-409500409500409500409500409) branch6970 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7352 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1730031904847315290780132999) (Tr.node (-2467325627825701688014015329)
    (Tr.node (-837318545651878985212318547) branch6754 branch7154) (Tr.node (0) branch7346
    branch7156)) (Tr.node (0) (Tr.node (0) branch7348 branch6757) (Tr.node (0) branch7349
    branch6968))) (Tr.node (0) (Tr.node (-1629383201341887193137710323) (Tr.node
    (1333085317460317460317460322) branch7157 branch7159) (Tr.node (0) branch7350 branch7162))
    (Tr.node (0) (Tr.node (-1046444338778434888274705212) branch7351 branch7164) (Tr.node (0)
    branch6762 branch7165))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `744047619047619047619047622`. -/
def branch7353 : Tr ℤ :=
  (Tr.node (744047619047619047619047622) (Tr.node (-453795379537953795379537955) (Tr.node
    (347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5572
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node
    (0) branch5970 .nil)) (Tr.node (0) (Tr.node (326797385620915032679738562) branch6975 .nil)
    (Tr.node (0) branch4987 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7354 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-519652305366591080876795164) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5741 .nil)) (Tr.node (0)
    (Tr.node (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (364583333333333333333333334) (Tr.node (-205592105263157894736842105) .nil .nil) (Tr.node (0)
    branch4796 .nil)) (Tr.node (0) (Tr.node (-413564929693961952026468155) branch6563 .nil)
    (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-795479482115426815887645382`. -/
def branch7355 : Tr ℤ :=
  (Tr.node (-795479482115426815887645382) (Tr.node (0) (Tr.node (347222222222222222222222222)
    (Tr.node (-171703296703296703296703296) .nil .nil) (Tr.node (0) branch6364 .nil)) (Tr.node
    (0) (Tr.node (321750321750321750321750321) branch6504 .nil) .nil)) (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301932367149758454106280193) branch6978 .nil) (Tr.node (0) branch4675
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-143636885952312553863832232`. -/
def branch7356 : Tr ℤ :=
  (Tr.node (-143636885952312553863832232) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `952327615634067246970472780`. -/
def branch7357 : Tr ℤ :=
  (Tr.node (952327615634067246970472780) (Tr.node (520833333333333333333333334) (Tr.node
    (355113636363636363636363636) (Tr.node (-257069408740359897172236503) .nil .nil) (Tr.node (0)
    branch6367 .nil)) (Tr.node (0) (Tr.node (-217013888888888888888888888) branch7356 .nil)
    .nil)) (Tr.node (0) (Tr.node (469219219219219219219219220) (Tr.node
    (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (294348508634222919937205652) branch6769 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-801575561190945806330421717`. -/
def branch7358 : Tr ℤ :=
  (Tr.node (-801575561190945806330421717) (Tr.node (623532863849765258215962442) (Tr.node
    (-400213447171824973319103522) (Tr.node (191131498470948012232415902) .nil .nil) (Tr.node (0)
    branch6371 .nil)) (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil .nil) (Tr.node
    (0) branch4584 .nil))) (Tr.node (0) (Tr.node (-428291727851199216837983358) (Tr.node
    (256147540983606557377049180) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node
    (0) branch6773 .nil) (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-141683196372910172853499574`. -/
def branch7359 : Tr ℤ :=
  (Tr.node (-141683196372910172853499574) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-720603332543631051093737663`. -/
def branch7360 : Tr ℤ :=
  (Tr.node (-720603332543631051093737663) (Tr.node (454695767195767195767195768) (Tr.node
    (357142857142857142857142857) (Tr.node (208855472013366750208855472) .nil .nil) (Tr.node (0)
    branch6373 .nil)) (Tr.node (0) (Tr.node (0) branch7359 .nil) (Tr.node (0) branch5389 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0)
    branch5979 .nil)) (Tr.node (0) (Tr.node (390625000000000000000000000) branch5891 .nil)
    (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1345486111111111111111111114`. -/
def branch7361 : Tr ℤ :=
  (Tr.node (-1345486111111111111111111114) (Tr.node (659282700421940928270042195) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) .nil .nil) (Tr.node (0) branch6375 .nil)) (Tr.node
    (0) (Tr.node (-352858151023288637967537050) .nil .nil) (Tr.node (0) branch5192 .nil)))
    (Tr.node (0) (Tr.node (-449409347714432460195172059) (Tr.node (-186011904761904761904761904)
    .nil .nil) (Tr.node (0) branch5770 .nil)) (Tr.node (0) (Tr.node (294811320754716981132075471)
    .nil .nil) (Tr.node (0) branch4798 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3035358675092327184520245697`. -/
def branch7362 : Tr ℤ :=
  (Tr.node (-3035358675092327184520245697) (Tr.node (0) (Tr.node (-1048105177167221071548954076)
    (Tr.node (-809638593729502820411911325) branch7353 branch6766) (Tr.node (0) branch7354
    branch7168)) (Tr.node (0) (Tr.node (1401180903648008911166805907) branch7355 branch7170)
    (Tr.node (0) branch7357 branch6570))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1241732804232804232804232807) branch7171 branch7173) (Tr.node (0) branch7358 branch7176))
    (Tr.node (0) (Tr.node (1489002388125195142739002393) branch7360 branch7179) (Tr.node (0)
    branch7361 branch6986))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `704887218045112781954887218`. -/
def branch7363 : Tr ℤ :=
  (Tr.node (704887218045112781954887218) (Tr.node (533383534136546184738955824) (Tr.node
    (-371655104063429137760158573) (Tr.node (-153186274509803921568627450) .nil .nil) (Tr.node
    (0) branch6576 .nil)) (Tr.node (0) (Tr.node (-328731097961867192636423405) .nil .nil)
    (Tr.node (0) branch5392 .nil))) (Tr.node (0) (Tr.node (-355113636363636363636363636) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5983 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `138580931263858093126385809`. -/
def branch7364 : Tr ℤ :=
  (Tr.node (138580931263858093126385809) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-677069321137117747287238816`. -/
def branch7365 : Tr ℤ :=
  (Tr.node (-677069321137117747287238816) (Tr.node (598659003831417624521072798) (Tr.node
    (-396825396825396825396825397) (Tr.node (244140625000000000000000000) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) branch7364 .nil) .nil)) (Tr.node (0)
    (Tr.node (0) .nil (Tr.node (0) branch5775 .nil)) (Tr.node (0) (Tr.node (0) branch5958 .nil)
    (Tr.node (0) branch4803 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `889314058956916099773242633`. -/
def branch7366 : Tr ℤ :=
  (Tr.node (889314058956916099773242633) (Tr.node (-492831541218637992831541219) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) .nil .nil) (Tr.node (0) branch5130 .nil)) (Tr.node
    (0) (Tr.node (310559006211180124223602484) branch6190 .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (214776632302405498281786941) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-308641975308641975308641975) .nil .nil) (Tr.node (0) branch5000
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-89798850574712643678160919`. -/
def branch7367 : Tr ℤ :=
  (Tr.node (-89798850574712643678160919) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7368 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) .nil .nil)
    (Tr.node (0) branch6371 .nil)) (Tr.node (0) (Tr.node (-274122807017543859649122807)
    branch7367 .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node
    (408496732026143790849673204) (Tr.node (-297441998810232004759071980) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-297619047619047619047619047) branch6784 .nil) (Tr.node (0) branch4806
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7369 : Tr ℤ :=
  (Tr.node (0) (Tr.node (712481962481962481962481964) (Tr.node (477099236641221374045801526)
    (Tr.node (-276395798783858485351022664) .nil .nil) (Tr.node (0) branch4966 .nil)) (Tr.node
    (0) (Tr.node (-385505011565150346954510408) branch6991 .nil) (Tr.node (0) branch4764 .nil)))
    (Tr.node (0) (Tr.node (479714912280701754385964913) .nil (Tr.node (0) branch5595 .nil))
    (Tr.node (0) (Tr.node (-360230547550432276657060518) branch5760 .nil) (Tr.node (0) branch4611
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-143307537976497563771854399`. -/
def branch7370 : Tr ℤ :=
  (Tr.node (-143307537976497563771854399) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1037073780129335684891240449`. -/
def branch7371 : Tr ℤ :=
  (Tr.node (1037073780129335684891240449) (Tr.node (0) (Tr.node (403225806451612903225806451)
    (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch6386 .nil)) (Tr.node
    (0) (Tr.node (334224598930481283422459893) branch7370 .nil) (Tr.node (0) branch5095 .nil)))
    (Tr.node (0) (Tr.node (462962962962962962962962963) .nil (Tr.node (0) branch5779 .nil))
    (Tr.node (0) (Tr.node (400641025641025641025641025) branch6788 .nil) (Tr.node (0) branch4808
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `106473594548551959114139693`. -/
def branch7372 : Tr ℤ :=
  (Tr.node (106473594548551959114139693) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1081624779541446208112874781`. -/
def branch7373 : Tr ℤ :=
  (Tr.node (-1081624779541446208112874781) (Tr.node (-527033730158730158730158731) (Tr.node
    (365497076023391812865497076) .nil (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7372 .nil) (Tr.node (0) branch5399 .nil))) (Tr.node (0)
    (Tr.node (-413711583924349881796690308) (Tr.node (-289184499710815500289184499) .nil .nil)
    (Tr.node (0) branch5990 .nil)) (Tr.node (0) (Tr.node (307881773399014778325123152) branch6995
    .nil) (Tr.node (0) branch4810 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7374 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-584112149532710280373831779) (Tr.node (0) (Tr.node
    (260416666666666666666666666) .nil .nil) (Tr.node (0) branch6194 .nil)) (Tr.node (0) (Tr.node
    (-371747211895910780669144981) branch5760 .nil) (Tr.node (0) branch5202 .nil))) (Tr.node (0)
    (Tr.node (-505488157134604274985557481) (Tr.node (-212585034013605442176870748) .nil .nil)
    (Tr.node (0) branch5395 .nil)) (Tr.node (0) (Tr.node (300480769230769230769230769) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `139508928571428571428571428`. -/
def branch7375 : Tr ℤ :=
  (Tr.node (139508928571428571428571428) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-888627414790205487879906487`. -/
def branch7376 : Tr ℤ :=
  (Tr.node (-888627414790205487879906487) (Tr.node (-595238095238095238095238096) (Tr.node
    (381097560975609756097560975) (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0)
    branch6196 .nil)) (Tr.node (0) (Tr.node (0) branch7375 .nil) (Tr.node (0) branch4878 .nil)))
    (Tr.node (0) (Tr.node (-420026881720430107526881720) (Tr.node (-300300300300300300300300300)
    .nil .nil) (Tr.node (0) branch5297 .nil)) (Tr.node (0) (Tr.node (270562770562770562770562770)
    branch6791 .nil) (Tr.node (0) branch4813 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7377 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3209974018950611608215958862) (Tr.node (-1017317694011716272573077099)
    (Tr.node (0) branch7363 branch7182) (Tr.node (0) branch7365 branch7185)) (Tr.node (0)
    (Tr.node (1385089044422926001873370298) branch7366 branch7187) (Tr.node (0) branch7368
    branch7369))) (Tr.node (0) (Tr.node (2079936300891501732449316924) (Tr.node
    (-1063655702830960562919325807) branch7188 branch6787) (Tr.node (0) branch7371 branch7189))
    (Tr.node (0) (Tr.node (1630743921039973671552618925) branch7373 branch7374) (Tr.node (0)
    branch7376 branch6999))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `2532687426205342588874198371`. -/
def branch7378 : Tr ℤ :=
  (Tr.node (2532687426205342588874198371) (Tr.node (-5042247374741297780575789709) (Tr.node
    (-4096245994303208873241876799) (Tr.node (4548976527132660206085908125) branch7200
    branch7214) (Tr.node (0) branch7227 branch7237)) (Tr.node (0) (Tr.node
    (-3084494737265161763739884131) branch7248 branch7257) (Tr.node (0) branch7268 branch7279)))
    (Tr.node (0) (Tr.node (-5365351103585982009316332974) (Tr.node
    (-3547673399145374200048170738) branch7289 branch7301) (Tr.node (0) branch7314 branch7328))
    (Tr.node (0) (Tr.node (0) branch7344 branch7352) (Tr.node (0) branch7362 branch7377))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `104602510460251046025104602`. -/
def branch7379 : Tr ℤ :=
  (Tr.node (104602510460251046025104602) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `723938223938223938223938226`. -/
def branch7380 : Tr ℤ :=
  (Tr.node (723938223938223938223938226) (Tr.node (-461154513888888888888888889) (Tr.node
    (347222222222222222222222222) .nil (Tr.node (0) branch4413 .nil)) (Tr.node (0) (Tr.node
    (313283208020050125313283208) branch7379 .nil) (Tr.node (0) branch4474 .nil))) (Tr.node (0)
    (Tr.node (405844155844155844155844156) (Tr.node (-279017857142857142857142857) .nil .nil)
    (Tr.node (0) branch5784 .nil)) (Tr.node (0) (Tr.node (292740046838407494145199063) .nil .nil)
    (Tr.node (0) branch4817 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-624173280423280423280423284`. -/
def branch7381 : Tr ℤ :=
  (Tr.node (-624173280423280423280423284) (Tr.node (578703703703703703703703704) (Tr.node
    (367647058823529411764705883) (Tr.node (-252016129032258064516129032) .nil .nil) (Tr.node (0)
    branch6200 .nil)) (Tr.node (0) (Tr.node (0) branch6028 .nil) (Tr.node (0) branch4413 .nil)))
    (Tr.node (0) (Tr.node (-382965686274509803921568627) (Tr.node (240847784200385356454720616)
    .nil .nil) (Tr.node (0) branch5786 .nil)) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) branch6402 .nil) (Tr.node (0) branch4623 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `114155251141552511415525114`. -/
def branch7382 : Tr ℤ :=
  (Tr.node (114155251141552511415525114) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7383 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-450721153846153846153846154) (Tr.node
    (201938610662358642972536348) .nil .nil) (Tr.node (0) branch4895 .nil)) (Tr.node (0) (Tr.node
    (-372023809523809523809523809) branch6470 .nil) (Tr.node (0) branch5010 .nil))) (Tr.node (0)
    (Tr.node (-506365740740740740740740742) (Tr.node (272925764192139737991266375) branch7382
    .nil) .nil) (Tr.node (0) (Tr.node (0) branch6394 .nil) (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `922619047619047619047619049`. -/
def branch7384 : Tr ℤ :=
  (Tr.node (922619047619047619047619049) (Tr.node (528381642512077294685990339) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) (Tr.node (0)
    branch5362 .nil)) (Tr.node (0) (Tr.node (318877551020408163265306122) branch5325 .nil)
    (Tr.node (0) branch5209 .nil))) (Tr.node (0) (Tr.node (-509510869565217391304347826) .nil
    (Tr.node (0) branch5640 .nil)) (Tr.node (0) (Tr.node (333333333333333333333333333) .nil .nil)
    (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `120889748549323017408123791`. -/
def branch7385 : Tr ℤ :=
  (Tr.node (120889748549323017408123791) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7386 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (239463601532567049808429118) .nil .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) (Tr.node
    (366568914956011730205278592) branch4878 .nil) .nil)) (Tr.node (0) (Tr.node
    (-536151960784313725490196079) (Tr.node (173611111111111111111111111) branch7385 .nil)
    (Tr.node (0) branch4703 .nil)) (Tr.node (0) (Tr.node (-355113636363636363636363636)
    branch6396 .nil) (Tr.node (0) branch4411 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-719246031746031746031746033`. -/
def branch7387 : Tr ℤ :=
  (Tr.node (-719246031746031746031746033) (Tr.node (-462029569892473118279569893) (Tr.node
    (-279017857142857142857142857) (Tr.node (231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) branch6622 .nil) (Tr.node (0) branch5214
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) .nil .nil) (Tr.node
    (0) branch5244 .nil)) (Tr.node (0) (Tr.node (0) branch5449 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7388 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-530478395061728395061728397) (Tr.node (-365497076023391812865497076)
    (Tr.node (211505922165820642978003384) .nil .nil) (Tr.node (0) branch6206 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-190548780487804878048780487) .nil .nil) (Tr.node (0) branch4415 .nil)) (Tr.node (0)
    (Tr.node (-312500000000000000000000000) branch6593 .nil) (Tr.node (0) branch4629 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `822782816830435878054925676`. -/
def branch7389 : Tr ℤ :=
  (Tr.node (822782816830435878054925676) (Tr.node (0) (Tr.node (-384221311475409836065573770)
    (Tr.node (-177556818181818181818181818) .nil .nil) (Tr.node (0) branch4528 .nil)) (Tr.node
    (0) (Tr.node (0) branch7196 .nil) (Tr.node (0) branch5216 .nil))) (Tr.node (0) (Tr.node
    (-405092592592592592592592593) (Tr.node (262054507337526205450733752) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (304136253041362530413625304) branch6800 .nil) (Tr.node (0) branch4820
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7390 : Tr ℤ :=
  (Tr.node (0) (Tr.node (760400313971742543171114602) (Tr.node (-478316326530612244897959183)
    (Tr.node (-172176308539944903581267217) .nil .nil) (Tr.node (0) branch5157 .nil)) (Tr.node
    (0) (Tr.node (-385802469135802469135802469) .nil .nil) (Tr.node (0) branch4823 .nil)))
    (Tr.node (0) (Tr.node (589622641509433962264150943) (Tr.node (308641975308641975308641975)
    branch6848 .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4417
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2033513708870792555721437395`. -/
def branch7391 : Tr ℤ :=
  (Tr.node (-2033513708870792555721437395) (Tr.node (0) (Tr.node (-1189685071264018632439685074)
    (Tr.node (-1455026455026455026455026457) branch7380 branch7193) (Tr.node (0) branch7381
    branch7383)) (Tr.node (0) (Tr.node (-937674046226677805625174050) branch7384 branch7003)
    (Tr.node (0) branch7004 branch7386))) (Tr.node (0) (Tr.node (1796417915718033897733621433)
    (Tr.node (-735189909297052154195011341) branch7387 branch7007) (Tr.node (0) branch7388
    branch7009)) (Tr.node (0) (Tr.node (1341419538605211119831002878) branch7389 branch7010)
    (Tr.node (0) branch7198 branch7390))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-139821029082774049217002237`. -/
def branch7392 : Tr ℤ :=
  (Tr.node (-139821029082774049217002237) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7393 : Tr ℤ :=
  (Tr.node (0) (Tr.node (424382716049382716049382717) (Tr.node (368731563421828908554572271)
    (Tr.node (-245098039215686274509803921) .nil .nil) (Tr.node (0) branch6402 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) branch7392 .nil) .nil)) (Tr.node (0) (Tr.node (0)
    (Tr.node (-198412698412698412698412698) .nil .nil) (Tr.node (0) branch5796 .nil)) (Tr.node
    (0) (Tr.node (-393081761006289308176100628) branch6805 .nil) (Tr.node (0) branch4826 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7394 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444445) (Tr.node (0) (Tr.node
    (225225225225225225225225225) .nil .nil) (Tr.node (0) branch6009 .nil)) (Tr.node (0) (Tr.node
    (-374251497005988023952095808) branch5422 .nil) .nil)) (Tr.node (0) (Tr.node
    (548245614035087719298245614) (Tr.node (235404896421845574387947269) branch5880 .nil)
    (Tr.node (0) branch5415 .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) .nil .nil)
    (Tr.node (0) branch4421 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `78320802005012531328320802`. -/
def branch7395 : Tr ℤ :=
  (Tr.node (78320802005012531328320802) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7396 : Tr ℤ :=
  (Tr.node (0) (Tr.node (608766233766233766233766236) (Tr.node (-473484848484848484848484849)
    (Tr.node (-275330396475770925110132158) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) branch7014 .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-320512820512820512820512820) branch7395 .nil) (Tr.node (0) branch5420 .nil)) (Tr.node (0)
    (Tr.node (297619047619047619047619047) branch5682 .nil) (Tr.node (0) branch4425 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `970422891378773731714908189`. -/
def branch7397 : Tr ℤ :=
  (Tr.node (970422891378773731714908189) (Tr.node (0) (Tr.node (-400641025641025641025641026)
    (Tr.node (-255102040816326530612244897) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) branch7209 .nil) (Tr.node (0) branch5226 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-293427230046948356807511737) .nil .nil) (Tr.node (0) branch5221
    .nil)) (Tr.node (0) (Tr.node (-314597315436241610738255034) branch5265 .nil) (Tr.node (0)
    branch4640 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-137969094922737306843267108`. -/
def branch7398 : Tr ℤ :=
  (Tr.node (-137969094922737306843267108) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7399 : Tr ℤ :=
  (Tr.node (0) (Tr.node (789141414141414141414141415) (Tr.node (-347222222222222222222222222)
    .nil (Tr.node (0) branch4715 .nil)) (Tr.node (0) (Tr.node (-297619047619047619047619047)
    branch7018 .nil) (Tr.node (0) branch4829 .nil))) (Tr.node (0) (Tr.node
    (-528381642512077294685990339) (Tr.node (301932367149758454106280193) branch7398 .nil)
    (Tr.node (0) branch5422 .nil)) (Tr.node (0) (Tr.node (352112676056338028169014084) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-973462301587301587301587304`. -/
def branch7400 : Tr ℤ :=
  (Tr.node (-973462301587301587301587304) (Tr.node (-502558479532163742690058480) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) (Tr.node (0) branch6220 .nil)) (Tr.node (0)
    (Tr.node (308641975308641975308641975) branch6817 .nil) (Tr.node (0) branch5228 .nil)))
    (Tr.node (0) (Tr.node (-409644194756554307116104870) (Tr.node (-198412698412698412698412698)
    .nil .nil) (Tr.node (0) branch5805 .nil)) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7401 : Tr ℤ :=
  (Tr.node (0) (Tr.node (683922558922558922558922560) (Tr.node (422297297297297297297297298)
    (Tr.node (-268240343347639484978540772) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) branch7021 .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (534188034188034188034188035) (Tr.node (258799171842650103519668737) .nil .nil)
    (Tr.node (0) branch5425 .nil)) (Tr.node (0) (Tr.node (298566878980891719745222930) branch6407
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7402 : Tr ℤ :=
  (Tr.node (0) (Tr.node (527033730158730158730158734) (Tr.node (-434027777777777777777777777)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5808 .nil)) (Tr.node (0)
    (Tr.node (0) branch6156 .nil) (Tr.node (0) branch4834 .nil))) (Tr.node (0) (Tr.node
    (-440705128205128205128205129) (Tr.node (0) branch6840 .nil) (Tr.node (0) branch4878 .nil))
    (Tr.node (0) (Tr.node (-363372093023255813953488372) branch6410 .nil) (Tr.node (0) branch4429
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7403 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1837284139469304060718245054) (Tr.node (1774398090983405075085890030)
    (Tr.node (-816385582010582010582010585) branch7393 branch7012) (Tr.node (0) branch7203
    branch7394)) (Tr.node (0) (Tr.node (0) branch7205 branch6603) (Tr.node (0) branch7207
    branch7396))) (Tr.node (0) (Tr.node (-1420238646063823333372918915) (Tr.node (0) branch7208
    branch7017) (Tr.node (0) branch7397 branch7399)) (Tr.node (0) (Tr.node
    (1550480638826503488157623498) branch7400 branch7401) (Tr.node (0) branch7213 branch7402))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-139664804469273743016759776`. -/
def branch7404 : Tr ℤ :=
  (Tr.node (-139664804469273743016759776) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-602324263038548752834467122`. -/
def branch7405 : Tr ℤ :=
  (Tr.node (-602324263038548752834467122) (Tr.node (-520833333333333333333333333) (Tr.node
    (-367647058823529411764705883) (Tr.node (237191650853889943074003795) .nil .nil) (Tr.node (0)
    branch6413 .nil)) (Tr.node (0) (Tr.node (244618395303326810176125244) branch7404 .nil)
    (Tr.node (0) branch5278 .nil))) (Tr.node (0) (Tr.node (490196078431372549019607843) .nil
    (Tr.node (0) branch5811 .nil)) (Tr.node (0) (Tr.node (-391849529780564263322884012) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7406 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-516141141141141141141141143) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) (Tr.node (0) branch6225 .nil)) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch6897 .nil) (Tr.node (0) branch5020 .nil))) (Tr.node (0)
    (Tr.node (-416666666666666666666666667) .nil (Tr.node (0) branch5501 .nil)) (Tr.node (0)
    (Tr.node (-309405940594059405940594059) branch6817 .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7407 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-593354430379746835443037976) (Tr.node (376506024096385542168674699)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0)
    branch4705 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-313283208020050125313283208)
    branch7367 .nil) .nil) (Tr.node (0) (Tr.node (315656565656565656565656565) branch6416 .nil)
    (Tr.node (0) branch4433 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-734826516076516076516076518`. -/
def branch7408 : Tr ℤ :=
  (Tr.node (-734826516076516076516076518) (Tr.node (-556229773462783171521035600) (Tr.node
    (-405844155844155844155844156) (Tr.node (-198412698412698412698412698) .nil .nil) (Tr.node
    (0) branch6229 .nil)) (Tr.node (0) (Tr.node (0) branch7219 .nil) (Tr.node (0) branch5234
    .nil))) (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node
    (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5626 .nil)) (Tr.node (0) (Tr.node
    (277366863905325443786982249) branch6614 .nil) (Tr.node (0) branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7409 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (448564593301435406698564593) (Tr.node
    (205930807248764415156507413) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318066157760814249363867684) branch7026 .nil) (Tr.node (0) branch4840 .nil))) (Tr.node (0)
    (Tr.node (496031746031746031746031747) (Tr.node (308641975308641975308641975) branch5903
    .nil) .nil) (Tr.node (0) (Tr.node (356125356125356125356125356) branch6418 .nil) (Tr.node (0)
    branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-140291806958473625140291806`. -/
def branch7410 : Tr ℤ :=
  (Tr.node (-140291806958473625140291806) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `875904159132007233273056059`. -/
def branch7411 : Tr ℤ :=
  (Tr.node (875904159132007233273056059) (Tr.node (-465785907859078590785907860) (Tr.node (0)
    (Tr.node (205254515599343185550082101) .nil .nil) (Tr.node (0) branch5157 .nil)) (Tr.node (0)
    (Tr.node (288018433179723502304147465) branch7410 .nil) (Tr.node (0) branch5236 .nil)))
    (Tr.node (0) (Tr.node (-372023809523809523809523810) (Tr.node (211505922165820642978003384)
    .nil .nil) (Tr.node (0) branch5816 .nil)) (Tr.node (0) (Tr.node (362318840579710144927536231)
    .nil .nil) (Tr.node (0) branch4842 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `114784205693296602387511478`. -/
def branch7412 : Tr ℤ :=
  (Tr.node (114784205693296602387511478) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7413 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-625000000000000000000000002) (Tr.node (461254612546125461254612546)
    (Tr.node (-272331154684095860566448801) .nil .nil) (Tr.node (0) branch6028 .nil)) (Tr.node
    (0) (Tr.node (-377643504531722054380664652) branch7032 .nil) (Tr.node (0) branch4844 .nil)))
    (Tr.node (0) (Tr.node (476579520697167755991285404) (Tr.node (0) branch7412 .nil) (Tr.node
    (0) branch5285 .nil)) (Tr.node (0) (Tr.node (-252016129032258064516129032) branch5839 .nil)
    (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7414 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539684) (Tr.node (387396694214876033057851239)
    .nil (Tr.node (0) branch6031 .nil)) (Tr.node (0) (Tr.node (-368731563421828908554572271)
    branch7034 .nil) (Tr.node (0) branch5045 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0) (Tr.node
    (340599455040871934604904632) branch5880 .nil) (Tr.node (0) branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1940562829728561474225189835`. -/
def branch7415 : Tr ℤ :=
  (Tr.node (-1940562829728561474225189835) (Tr.node (2543785125168166500149208351) (Tr.node
    (1625467524516642607568847905) (Tr.node (1133432539682539682539682541) branch7405 branch6613)
    (Tr.node (0) branch7406 branch7407)) (Tr.node (0) (Tr.node (1355981519659363462419489589)
    branch7218 branch7025) (Tr.node (0) branch7408 branch7409))) (Tr.node (0) (Tr.node
    (1838580614130732310432034134) (Tr.node (1176196488696488696488696492) branch7411 branch7030)
    (Tr.node (0) branch7222 branch7413)) (Tr.node (0) (Tr.node (-858687038569310037454081776)
    branch7224 branch7414) (Tr.node (0) branch7225 branch7226))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `104953820319059613769941225`. -/
def branch7416 : Tr ℤ :=
  (Tr.node (104953820319059613769941225) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-622072599531615925058548011`. -/
def branch7417 : Tr ℤ :=
  (Tr.node (-622072599531615925058548011) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) .nil .nil) (Tr.node (0) branch6243 .nil)) (Tr.node (0)
    (Tr.node (299760191846522781774580335) branch7416 .nil) (Tr.node (0) branch5244 .nil)))
    (Tr.node (0) (Tr.node (-496031746031746031746031746) (Tr.node (-280898876404494382022471910)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch6618 .nil) (Tr.node (0) branch4851 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-665784832451499118165784835`. -/
def branch7418 : Tr ℤ :=
  (Tr.node (-665784832451499118165784835) (Tr.node (481442577030812324929971990) (Tr.node
    (328947368421052631578947369) (Tr.node (-253549695740365111561866125) .nil .nil) (Tr.node (0)
    branch6233 .nil)) (Tr.node (0) (Tr.node (-223214285714285714285714285) branch7228 .nil)
    (Tr.node (0) branch5246 .nil))) (Tr.node (0) (Tr.node (450937950937950937950937951) (Tr.node
    (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5636 .nil)) (Tr.node (0) (Tr.node
    (297619047619047619047619047) branch6831 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `125881168177240684793554884`. -/
def branch7419 : Tr ℤ :=
  (Tr.node (125881168177240684793554884) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7420 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-785383597883597883597883599) (Tr.node (416666666666666666666666667)
    (Tr.node (203252032520325203252032520) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (-375375375375375375375375375) .nil .nil) (Tr.node (0) branch5050 .nil))) (Tr.node
    (0) (Tr.node (0) (Tr.node (0) branch7419 .nil) (Tr.node (0) branch5441 .nil)) (Tr.node (0)
    (Tr.node (0) branch6430 .nil) (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7421 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-482253086419753086419753087) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) .nil .nil) (Tr.node (0) branch5536 .nil)) (Tr.node
    (0) (Tr.node (316455696202531645569620253) branch7230 .nil) .nil)) (Tr.node (0) (Tr.node
    (-402854511970534069981583794) (Tr.node (-178062678062678062678062678) .nil .nil) (Tr.node
    (0) branch4813 .nil)) (Tr.node (0) (Tr.node (353107344632768361581920903) branch6833 .nil)
    (Tr.node (0) branch4854 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-138734739178690344062153163`. -/
def branch7422 : Tr ℤ :=
  (Tr.node (-138734739178690344062153163) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7423 : Tr ℤ :=
  (Tr.node (0) (Tr.node (505952380952380952380952383) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) .nil .nil) (Tr.node (0) branch5037 .nil)) (Tr.node (0)
    (Tr.node (365497076023391812865497076) branch6325 .nil) (Tr.node (0) branch4856 .nil)))
    (Tr.node (0) (Tr.node (-548245614035087719298245614) (Tr.node (-224014336917562724014336917)
    branch7422 .nil) (Tr.node (0) branch4834 .nil)) (Tr.node (0) (Tr.node
    (-359195402298850574712643678) .nil .nil) (Tr.node (0) branch4450 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `130344108446298227320125130`. -/
def branch7424 : Tr ℤ :=
  (Tr.node (130344108446298227320125130) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063493`. -/
def branch7425 : Tr ℤ :=
  (Tr.node (-992063492063492063492063493) (Tr.node (-473484848484848484848484849) (Tr.node
    (343406593406593406593406593) (Tr.node (216262975778546712802768166) .nil .nil) (Tr.node (0)
    branch6240 .nil)) (Tr.node (0) (Tr.node (0) branch7424 .nil) (Tr.node (0) branch5066 .nil)))
    (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node (-283446712018140589569160997)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-399361022364217252396166134) branch6838 .nil)
    (Tr.node (0) branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-97656250000000000000000000`. -/
def branch7426 : Tr ℤ :=
  (Tr.node (-97656250000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7427 : Tr ℤ :=
  (Tr.node (0) (Tr.node (707304526748971193415637861) (Tr.node (-466417910447761194029850747)
    (Tr.node (-210437710437710437710437710) .nil .nil) (Tr.node (0) branch6040 .nil)) (Tr.node
    (0) (Tr.node (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859 .nil)))
    (Tr.node (0) (Tr.node (-563063063063063063063063063) (Tr.node (277777777777777777777777777)
    branch7426 .nil) (Tr.node (0) branch5278 .nil)) (Tr.node (0) (Tr.node
    (326655052264808362369337979) branch6046 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7428 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-578703703703703703703703705) (Tr.node (448028673835125448028673835)
    (Tr.node (-268817204301075268817204301) .nil .nil) (Tr.node (0) branch5532 .nil)) (Tr.node
    (0) (Tr.node (0) branch7047 .nil) .nil)) (Tr.node (0) (Tr.node (470430107526881720430107528)
    (Tr.node (233644859813084112149532710) .nil .nil) (Tr.node (0) branch5447 .nil)) (Tr.node (0)
    (Tr.node (328947368421052631578947369) branch6300 .nil) (Tr.node (0) branch4456 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7429 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795361247947454844006568146) (Tr.node (-485751295336787564766839378)
    .nil (Tr.node (0) branch5832 .nil)) (Tr.node (0) (Tr.node (365497076023391812865497076)
    branch6843 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node
    (-444121447028423772609819122) (Tr.node (-324675324675324675324675324) .nil .nil) (Tr.node
    (0) branch5449 .nil)) (Tr.node (0) (Tr.node (-301932367149758454106280193) branch6438 .nil)
    (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7430 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2919348252233776231788397291) (Tr.node (-1222110927072601895332345750)
    (Tr.node (-1432550016534391534391534395) branch7417 branch7037) (Tr.node (0) branch7418
    branch7420)) (Tr.node (0) (Tr.node (-900915257118264637061629545) branch7421 branch7041)
    (Tr.node (0) branch7233 branch7423))) (Tr.node (0) (Tr.node (-1543691815361771898432969202)
    (Tr.node (-1031746031746031746031746033) branch7425 branch7045) (Tr.node (0) branch7235
    branch7427)) (Tr.node (0) (Tr.node (0) branch6841 branch7428) (Tr.node (0) branch7236
    branch7429))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7431 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-449346405228758169934640524) (Tr.node (0) (Tr.node
    (-244379276637341153470185728) .nil .nil) (Tr.node (0) branch6441 .nil)) (Tr.node (0)
    (Tr.node (-325945241199478487614080834) branch5477 .nil) (Tr.node (0) branch5252 .nil)))
    (Tr.node (0) (Tr.node (-489556135770234986945169713) (Tr.node (209380234505862646566164154)
    .nil .nil) (Tr.node (0) branch4623 .nil)) (Tr.node (0) (Tr.node
    (-281531531531531531531531531) .nil .nil) (Tr.node (0) branch4865 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-630743525480367585630743528`. -/
def branch7432 : Tr ℤ :=
  (Tr.node (-630743525480367585630743528) (Tr.node (0) (Tr.node (325520833333333333333333333)
    (Tr.node (189107413010590015128593040) .nil .nil) (Tr.node (0) branch6247 .nil)) (Tr.node (0)
    (Tr.node (-340136054421768707482993197) branch7240 .nil) (Tr.node (0) branch5259 .nil)))
    (Tr.node (0) (Tr.node (392025089605734767025089606) (Tr.node (-231481481481481481481481481)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (308641975308641975308641975) branch6217 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7433 : Tr ℤ :=
  (Tr.node (0) (Tr.node (705295138888888888888888890) (Tr.node (-390625000000000000000000000)
    (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch6049 .nil)) (Tr.node (0)
    (Tr.node (-372578241430700447093889716) branch7051 .nil) (Tr.node (0) branch4878 .nil)))
    (Tr.node (0) (Tr.node (479714912280701754385964913) (Tr.node (0) branch6156 .nil) .nil)
    (Tr.node (0) (Tr.node (318877551020408163265306122) branch6443 .nil) (Tr.node (0) branch4462
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `105130361648444070647603027`. -/
def branch7434 : Tr ℤ :=
  (Tr.node (105130361648444070647603027) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7435 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-542534722222222222222222222) (Tr.node (-372763419483101391650099403)
    .nil (Tr.node (0) branch5130 .nil)) (Tr.node (0) (Tr.node (274122807017543859649122807)
    branch7434 .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node
    (-500000000000000000000000000) (Tr.node (-281848928974069898534385569) .nil .nil) (Tr.node
    (0) branch5841 .nil)) (Tr.node (0) (Tr.node (0) branch6851 .nil) (Tr.node (0) branch4870
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-778541780696953110746214197`. -/
def branch7436 : Tr ℤ :=
  (Tr.node (-778541780696953110746214197) (Tr.node (-532945736434108527131782947) (Tr.node
    (347222222222222222222222222) (Tr.node (-254323499491353001017293997) .nil .nil) (Tr.node (0)
    branch6254 .nil)) (Tr.node (0) (Tr.node (0) branch6897 .nil) (Tr.node (0) branch4732 .nil)))
    (Tr.node (0) (Tr.node (454876273653566229985443960) (Tr.node (270562770562770562770562770)
    .nil .nil) (Tr.node (0) branch5095 .nil)) (Tr.node (0) (Tr.node (260416666666666666666666667)
    branch6639 .nil) (Tr.node (0) branch4677 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7437 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-460687960687960687960687961) .nil (Tr.node (0) branch5640
    .nil)) (Tr.node (0) (Tr.node (344352617079889807162534435) branch7058 .nil) (Tr.node (0)
    branch4573 .nil))) (Tr.node (0) (Tr.node (558035714285714285714285715) (Tr.node
    (-316055625790139064475347661) branch7228 .nil) .nil) (Tr.node (0) (Tr.node
    (-325520833333333333333333333) branch5813 .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7438 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) (Tr.node
    (263713080168776371308016877) .nil .nil) (Tr.node (0) branch5847 .nil)) (Tr.node (0) (Tr.node
    (357142857142857142857142857) branch5464 .nil) .nil)) (Tr.node (0) (Tr.node
    (-554499366286438529784537389) (Tr.node (241779497098646034816247582) branch5120 .nil)
    (Tr.node (0) branch5458 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4474 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7439 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1639966492834475766188349357) (Tr.node (1615634014991784415343312590)
    (Tr.node (-777510078105316200554295795) branch7431 branch7239) (Tr.node (0) branch7432
    branch7433)) (Tr.node (0) (Tr.node (1462713496704724774900213499) branch7243 branch7054)
    (Tr.node (0) branch7245 branch7055))) (Tr.node (0) (Tr.node (1801611315593585071834775795)
    (Tr.node (1154614435864435864435864440) branch7435 branch7056) (Tr.node (0) branch7436
    branch7437)) (Tr.node (0) (Tr.node (1385089044422926001873370299) branch7247 branch6855)
    (Tr.node (0) branch6856 branch7438))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `122309197651663405088062622`. -/
def branch7440 : Tr ℤ :=
  (Tr.node (122309197651663405088062622) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-617015098722415795586527297`. -/
def branch7441 : Tr ℤ :=
  (Tr.node (-617015098722415795586527297) (Tr.node (424382716049382716049382717) (Tr.node
    (-369822485207100591715976331) .nil (Tr.node (0) branch6453 .nil)) (Tr.node (0) (Tr.node (0)
    branch7440 .nil) (Tr.node (0) branch5269 .nil))) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0)
    branch5392 .nil)) (Tr.node (0) (Tr.node (-393700787401574803149606299) branch6859 .nil)
    (Tr.node (0) branch4878 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7442 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) .nil .nil)
    (Tr.node (0) branch5813 .nil)) (Tr.node (0) (Tr.node (328947368421052631578947368) branch7250
    .nil) (Tr.node (0) branch5271 .nil))) (Tr.node (0) (Tr.node (394144144144144144144144145)
    (Tr.node (-181159420289855072463768115) .nil .nil) (Tr.node (0) branch5658 .nil)) (Tr.node
    (0) (Tr.node (-310945273631840796019900497) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `836053507424475166410650284`. -/
def branch7443 : Tr ℤ :=
  (Tr.node (836053507424475166410650284) (Tr.node (563959660297239915074309979) (Tr.node
    (352443609022556390977443609) (Tr.node (-162760416666666666666666666) .nil .nil) (Tr.node (0)
    branch4895 .nil)) (Tr.node (0) (Tr.node (320512820512820512820512820) .nil .nil) (Tr.node (0)
    branch4867 .nil))) (Tr.node (0) (Tr.node (-401744719926538108356290175) (Tr.node
    (-285714285714285714285714285) .nil .nil) .nil) (Tr.node (0) (Tr.node (0) branch6861 .nil)
    (Tr.node (0) branch4880 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-138657792567942318358291735`. -/
def branch7444 : Tr ℤ :=
  (Tr.node (-138657792567942318358291735) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7445 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-789734753550543024227234754) (Tr.node (-474683544303797468354430380)
    .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) branch6470 .nil) (Tr.node (0)
    branch4882 .nil))) (Tr.node (0) (Tr.node (496031746031746031746031747) (Tr.node
    (-231481481481481481481481481) branch7444 .nil) (Tr.node (0) branch5464 .nil)) (Tr.node (0)
    (Tr.node (-330687830687830687830687830) branch5157 .nil) (Tr.node (0) branch4480 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `117041198501872659176029962`. -/
def branch7446 : Tr ℤ :=
  (Tr.node (117041198501872659176029962) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7447 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-471536351165980795610425242) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) .nil .nil) (Tr.node (0) branch6263 .nil)) (Tr.node (0)
    (Tr.node (-331125827814569536423841059) branch7446 .nil) .nil)) (Tr.node (0) (Tr.node
    (-505390835579514824797843666) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch5682 .nil)) (Tr.node (0) (Tr.node (378787878787878787878787878) branch6176 .nil)
    (Tr.node (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-138045278851463279955825510`. -/
def branch7448 : Tr ℤ :=
  (Tr.node (-138045278851463279955825510) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7449 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-637755102040816326530612247) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node (0)
    (Tr.node (-289351851851851851851851851) branch6049 .nil) (Tr.node (0) branch4885 .nil)))
    (Tr.node (0) (Tr.node (461497890295358649789029536) (Tr.node (238095238095238095238095238)
    branch7448 .nil) (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node
    (322164948453608247422680413) .nil .nil) (Tr.node (0) branch4485 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7450 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-732421875000000000000000001) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) .nil .nil) (Tr.node (0) branch4796 .nil)) (Tr.node (0)
    (Tr.node (-370370370370370370370370370) .nil .nil) (Tr.node (0) branch4817 .nil))) (Tr.node
    (0) (Tr.node (-501145475372279495990836198) .nil (Tr.node (0) branch5469 .nil)) (Tr.node (0)
    (Tr.node (0) branch6461 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `104427736006683375104427736`. -/
def branch7451 : Tr ℤ :=
  (Tr.node (104427736006683375104427736) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7452 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-579334787350054525627044712) (Tr.node (-372023809523809523809523810)
    (Tr.node (231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (291375291375291375291375291) branch5449 .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-324254215304798962386511024) branch7451 .nil) (Tr.node (0) branch5471
    .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch5930 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7453 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1763563139288194084542186283) (Tr.node (-1080396942119295652295345292)
    (Tr.node (1005842151675485008818342156) branch7441 branch7062) (Tr.node (0) branch7442
    branch7064)) (Tr.node (0) (Tr.node (0) branch7443 branch7066) (Tr.node (0) branch7252
    branch7445))) (Tr.node (0) (Tr.node (0) (Tr.node (1302496693121693121693121695) branch7447
    branch7068) (Tr.node (0) branch7254 branch7449)) (Tr.node (0) (Tr.node
    (-1031495133938742961299352280) branch7255 branch7450) (Tr.node (0) branch7256 branch7452))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `844172545561434450323339214`. -/
def branch7454 : Tr ℤ :=
  (Tr.node (844172545561434450323339214) (Tr.node (-518476621417797888386123681) (Tr.node
    (-393081761006289308176100629) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) branch7259 .nil) (Tr.node (0) branch5285
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (297619047619047619047619047) branch6871 .nil) (Tr.node (0) branch4696
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-137287204832509610104338275`. -/
def branch7455 : Tr ℤ :=
  (Tr.node (-137287204832509610104338275) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7456 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737847222222222222222222222) (Tr.node (418526785714285714285714286)
    .nil (Tr.node (0) branch6075 .nil)) (Tr.node (0) (Tr.node (0) branch7075 .nil) (Tr.node (0)
    branch5081 .nil))) (Tr.node (0) (Tr.node (476579520697167755991285404) (Tr.node
    (-313676286072772898368883312) branch7455 .nil) (Tr.node (0) branch5477 .nil)) (Tr.node (0)
    (Tr.node (-300480769230769230769230769) branch5449 .nil) (Tr.node (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1000330687830687830687830688`. -/
def branch7457 : Tr ℤ :=
  (Tr.node (-1000330687830687830687830688) (Tr.node (-483473980309423347398030944) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) .nil .nil) (Tr.node (0) branch6267 .nil)) (Tr.node
    (0) (Tr.node (277777777777777777777777777) branch6383 .nil) .nil)) (Tr.node (0) (Tr.node
    (-399543378995433789954337899) (Tr.node (-186011904761904761904761904) .nil .nil) (Tr.node
    (0) branch5411 .nil)) (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) (Tr.node
    (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-138504155124653739612188365`. -/
def branch7458 : Tr ℤ :=
  (Tr.node (-138504155124653739612188365) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7459 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-664893617021276595744680853) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5865 .nil)) (Tr.node (0) (Tr.node
    (334224598930481283422459893) branch7079 .nil) (Tr.node (0) branch4895 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (0) branch7458 .nil) (Tr.node (0) branch5482 .nil)) (Tr.node (0)
    (Tr.node (-357142857142857142857142857) branch6470 .nil) (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-737688237688237688237688238`. -/
def branch7460 : Tr ℤ :=
  (Tr.node (-737688237688237688237688238) (Tr.node (424382716049382716049382717) (Tr.node
    (-374251497005988023952095808) (Tr.node (-246791707798617966436327739) .nil .nil) (Tr.node
    (0) branch5760 .nil)) (Tr.node (0) (Tr.node (247524752475247524752475247) branch5880 .nil)
    .nil)) (Tr.node (0) (Tr.node (-434027777777777777777777777) (Tr.node
    (-282485875706214689265536723) .nil .nil) (Tr.node (0) branch5867 .nil)) (Tr.node (0)
    (Tr.node (330687830687830687830687830) branch6875 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `982490949596212754107490951`. -/
def branch7461 : Tr ℤ :=
  (Tr.node (982490949596212754107490951) (Tr.node (502558479532163742690058480) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) (Tr.node (0) branch6273 .nil)) (Tr.node
    (0) (Tr.node (318877551020408163265306122) branch6547 .nil) (Tr.node (0) branch4686 .nil)))
    (Tr.node (0) (Tr.node (405092592592592592592592593) .nil (Tr.node (0) branch5275 .nil))
    (Tr.node (0) (Tr.node (-244140625000000000000000000) branch6668 .nil) (Tr.node (0) branch4703
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `103391232423490488006617038`. -/
def branch7462 : Tr ℤ :=
  (Tr.node (103391232423490488006617038) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7463 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604939) (Tr.node (-462962962962962962962962963)
    (Tr.node (257731958762886597938144329) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) branch6425 .nil) (Tr.node (0) branch4897 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (263713080168776371308016877) branch7462 .nil) .nil) (Tr.node (0)
    (Tr.node (-351782363977485928705440900) branch6174 .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `806051587301587301587301589`. -/
def branch7464 : Tr ℤ :=
  (Tr.node (806051587301587301587301589) (Tr.node (-588037634408602150537634408) (Tr.node
    (337230215827338129496402878) .nil (Tr.node (0) branch5768 .nil)) (Tr.node (0) (Tr.node
    (-337381916329284750337381916) branch7265 .nil) (Tr.node (0) branch5292 .nil))) (Tr.node (0)
    (Tr.node (-408496732026143790849673204) .nil (Tr.node (0) branch5869 .nil)) (Tr.node (0)
    (Tr.node (-284090909090909090909090909) branch6878 .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7465 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-568181818181818181818181820) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch6083 .nil)) (Tr.node (0)
    (Tr.node (-369276218611521418020679468) branch7085 .nil) (Tr.node (0) branch5089 .nil)))
    (Tr.node (0) (Tr.node (-497724687144482366325369739) (Tr.node (-219298245614035087719298245)
    .nil .nil) (Tr.node (0) branch4891 .nil)) (Tr.node (0) (Tr.node (284090909090909090909090909)
    .nil .nil) (Tr.node (0) branch4495 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-139120756816917084028937117`. -/
def branch7466 : Tr ℤ :=
  (Tr.node (-139120756816917084028937117) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7467 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (400641025641025641025641026) (Tr.node
    (207986688851913477537437603) .nil .nil) (Tr.node (0) branch5872 .nil)) (Tr.node (0) (Tr.node
    (-387596899224806201550387596) .nil .nil) (Tr.node (0) branch4900 .nil))) (Tr.node (0)
    (Tr.node (486111111111111111111111112) (Tr.node (295508274231678486997635933) branch7466
    .nil) .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) branch6473 .nil) (Tr.node
    (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2410852592225746340423492300`. -/
def branch7468 : Tr ℤ :=
  (Tr.node (-2410852592225746340423492300) (Tr.node (2522590797832296448794793916) (Tr.node
    (1746030796121580879173786176) (Tr.node (0) branch7258 branch7074) (Tr.node (0) branch7454
    branch7456)) (Tr.node (0) (Tr.node (-1099391998514805532349392002) branch7457 branch7078)
    (Tr.node (0) branch7262 branch7459))) (Tr.node (0) (Tr.node (-1371504681814374452040723985)
    (Tr.node (-875074872716382150344414500) branch7460 branch6667) (Tr.node (0) branch7461
    branch7463)) (Tr.node (0) (Tr.node (0) branch7464 branch7465) (Tr.node (0) branch7267
    branch7467))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-689720332577475434618291763`. -/
def branch7469 : Tr ℤ :=
  (Tr.node (-689720332577475434618291763) (Tr.node (0) (Tr.node (-289351851851851851851851852)
    (Tr.node (-249750249750249750249750249) .nil .nil) (Tr.node (0) branch6280 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4445 .nil))) (Tr.node (0) (Tr.node (-391604010025062656641604010)
    (Tr.node (-286368843069873997709049255) .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node
    (0) (Tr.node (-405186385737439222042139384) branch6882 .nil) (Tr.node (0) branch4905 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7470 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-553962460896767466110531804) (Tr.node (-477099236641221374045801526)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch5880 .nil)) (Tr.node
    (0) (Tr.node (-239463601532567049808429118) branch6885 .nil) (Tr.node (0) branch4907 .nil)))
    (Tr.node (0) (Tr.node (588512241054613935969868173) (Tr.node (297619047619047619047619047)
    .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-359884836852207293666026872) branch5682 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `850340136054421768707482994`. -/
def branch7471 : Tr ℤ :=
  (Tr.node (850340136054421768707482994) (Tr.node (0) (Tr.node (-377263581488933601609657948)
    (Tr.node (-154320987654320987654320987) .nil .nil) (Tr.node (0) branch5265 .nil)) (Tr.node
    (0) (Tr.node (-332005312084993359893758300) branch6888 .nil) (Tr.node (0) branch5302 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (262605042016806722689075630) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (0) branch6367 .nil) (Tr.node (0) branch4909 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1045800264550264550264550265`. -/
def branch7472 : Tr ℤ :=
  (Tr.node (1045800264550264550264550265) (Tr.node (620039682539682539682539683) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) .nil .nil) (Tr.node (0) branch6288 .nil)) (Tr.node
    (0) (Tr.node (0) branch7272 .nil) (Tr.node (0) branch5304 .nil))) (Tr.node (0) (Tr.node
    (462962962962962962962962963) (Tr.node (-212585034013605442176870748) .nil .nil) (Tr.node (0)
    branch5684 .nil)) (Tr.node (0) (Tr.node (-316188870151770657672849915) branch6174 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `115101289134438305709023941`. -/
def branch7473 : Tr ℤ :=
  (Tr.node (115101289134438305709023941) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7474 : Tr ℤ :=
  (Tr.node (0) (Tr.node (805412371134020618556701032) (Tr.node (407608695652173913043478261)
    (Tr.node (205254515599343185550082101) .nil .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0)
    (Tr.node (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-534188034188034188034188035) (Tr.node (307125307125307125307125307) branch7473 .nil)
    (Tr.node (0) branch5493 .nil)) (Tr.node (0) (Tr.node (0) branch6482 .nil) (Tr.node (0)
    branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7475 : Tr ℤ :=
  (Tr.node (0) (Tr.node (753586691086691086691086693) (Tr.node (0) (Tr.node
    (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (356125356125356125356125356) branch6891 .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (409226190476190476190476192) (Tr.node (0) branch6476 .nil) (Tr.node (0) branch4959
    .nil)) (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4335
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7476 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3075006523249261839323806388) (Tr.node (0) (Tr.node
    (-722291840712893344472291842) branch7269 branch7089) (Tr.node (0) branch7090 branch7091))
    (Tr.node (0) (Tr.node (-922888799974807676989961975) branch7469 branch7093) (Tr.node (0)
    branch7271 branch7470))) (Tr.node (0) (Tr.node (-1292350396501803768995075762) (Tr.node
    (-1647456314397103870788081317) branch7471 branch7095) (Tr.node (0) branch7472 branch7474))
    (Tr.node (0) (Tr.node (-1058937038801472613274846135) branch7275 branch7276) (Tr.node (0)
    branch7278 branch7475))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `116225011622501162250116225`. -/
def branch7477 : Tr ℤ :=
  (Tr.node (116225011622501162250116225) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-595238095238095238095238096`. -/
def branch7478 : Tr ℤ :=
  (Tr.node (-595238095238095238095238096) (Tr.node (-448467058056099151989562949) (Tr.node
    (304878048780487804878048780) (Tr.node (-244259892525647288715192965) .nil .nil) (Tr.node (0)
    branch5760 .nil)) (Tr.node (0) (Tr.node (0) branch7477 .nil) (Tr.node (0) branch4584 .nil)))
    (Tr.node (0) (Tr.node (-422297297297297297297297297) (Tr.node (-279173646007816862088218872)
    .nil .nil) (Tr.node (0) branch5887 .nil)) (Tr.node (0) (Tr.node
    (-390930414386239249413604378) branch6894 .nil) (Tr.node (0) branch4914 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `875031001984126984126984129`. -/
def branch7479 : Tr ℤ :=
  (Tr.node (875031001984126984126984129) (Tr.node (477430555555555555555555556) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) .nil .nil) (Tr.node (0) branch6293 .nil)) (Tr.node
    (0) (Tr.node (319284802043422733077905491) branch5695 .nil) (Tr.node (0) branch5309 .nil)))
    (Tr.node (0) (Tr.node (443262411347517730496453901) (Tr.node (217013888888888888888888888)
    .nil .nil) (Tr.node (0) branch5889 .nil)) (Tr.node (0) (Tr.node (269396551724137931034482759)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7480 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (411184210526315789473684211) (Tr.node
    (-269541778975741239892183288) .nil .nil) (Tr.node (0) branch6098 .nil)) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) branch7100 .nil) (Tr.node (0) branch5108 .nil)))
    (Tr.node (0) (Tr.node (542534722222222222222222222) (Tr.node (297619047619047619047619047)
    branch7110 .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node
    (330687830687830687830687831) branch6489 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-720961864829789358091244887`. -/
def branch7481 : Tr ℤ :=
  (Tr.node (-720961864829789358091244887) (Tr.node (-552208835341365461847389559) (Tr.node
    (378787878787878787878787879) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) branch6784 .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-294985250737463126843657817) .nil .nil) (Tr.node (0) branch5693
    .nil)) (Tr.node (0) (Tr.node (-236742424242424242424242424) branch5436 .nil) (Tr.node (0)
    branch4722 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-138312586445366528354080221`. -/
def branch7482 : Tr ℤ :=
  (Tr.node (-138312586445366528354080221) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7483 : Tr ℤ :=
  (Tr.node (0) (Tr.node (813802083333333333333333335) (Tr.node (-469336670838548185231539424)
    .nil (Tr.node (0) branch5894 .nil)) (Tr.node (0) (Tr.node (-381388253241800152555301296)
    branch5493 .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0) (Tr.node
    (-488281250000000000000000000) (Tr.node (295159386068476977567886658) branch7482 .nil)
    (Tr.node (0) branch5501 .nil)) (Tr.node (0) (Tr.node (-328947368421052631578947368)
    branch6491 .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7484 : Tr ℤ :=
  (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node (-336021505376344086021505376)
    (Tr.node (236742424242424242424242424) .nil .nil) (Tr.node (0) branch5499 .nil)) (Tr.node (0)
    (Tr.node (-329163923633969716919025674) branch6524 .nil) .nil)) (Tr.node (0) (Tr.node
    (468750000000000000000000000) .nil (Tr.node (0) branch5896 .nil)) (Tr.node (0) (Tr.node (0)
    branch6900 .nil) (Tr.node (0) branch4918 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `134192163177670424047235641`. -/
def branch7485 : Tr ℤ :=
  (Tr.node (134192163177670424047235641) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7486 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328947368421052631578947368) branch6312 .nil) (Tr.node (0) branch5114
    .nil))) (Tr.node (0) (Tr.node (-521765056648777579010137150) (Tr.node
    (-196540880503144654088050314) branch7485 .nil) (Tr.node (0) branch4929 .nil)) (Tr.node (0)
    (Tr.node (-350140056022408963585434174) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `863921957671957671957671959`. -/
def branch7487 : Tr ℤ :=
  (Tr.node (863921957671957671957671959) (Tr.node (0) (Tr.node (-384615384615384615384615384)
    (Tr.node (218531468531468531468531468) .nil .nil) (Tr.node (0) branch6300 .nil)) (Tr.node (0)
    (Tr.node (252016129032258064516129032) branch7285 .nil) (Tr.node (0) branch5318 .nil)))
    (Tr.node (0) (Tr.node (434027777777777777777777778) (Tr.node (-220458553791887125220458553)
    .nil .nil) (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (385802469135802469135802469)
    branch6174 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `104166666666666666666666666`. -/
def branch7488 : Tr ℤ :=
  (Tr.node (104166666666666666666666666) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7489 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-560094886663152345809172379) (Tr.node (398089171974522292993630573)
    (Tr.node (-276701715550636413945766463) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) branch6176 .nil) (Tr.node (0) branch4923 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (281531531531531531531531531) branch7488 .nil) (Tr.node (0) branch5508
    .nil)) (Tr.node (0) (Tr.node (344669117647058823529411764) branch6495 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2114425560090540263555313098`. -/
def branch7490 : Tr ℤ :=
  (Tr.node (-2114425560090540263555313098) (Tr.node (-1482386680791700694398615673) (Tr.node (0)
    (Tr.node (1230089836860670194003527338) branch7478 branch6687) (Tr.node (0) branch7479
    branch7480)) (Tr.node (0) (Tr.node (0) branch6898 branch7102) (Tr.node (0) branch7481
    branch7483))) (Tr.node (0) (Tr.node (1898055486461847255315746283) (Tr.node
    (1240079365079365079365079366) branch7484 branch7104) (Tr.node (0) branch7284 branch7486))
    (Tr.node (0) (Tr.node (-957935210100433284976922554) branch7487 branch6697) (Tr.node (0)
    branch7287 branch7489))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `104865771812080536912751677`. -/
def branch7491 : Tr ℤ :=
  (Tr.node (104865771812080536912751677) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `562169312169312169312169314`. -/
def branch7492 : Tr ℤ :=
  (Tr.node (562169312169312169312169314) (Tr.node (-536151960784313725490196078) (Tr.node
    (-369458128078817733990147783) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    branch7491 .nil) (Tr.node (0) branch5511 .nil))) (Tr.node (0) (Tr.node
    (469924812030075187969924812) (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch5903 .nil)) (Tr.node (0) (Tr.node (0) branch6907 .nil) (Tr.node (0) branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `821357071357071357071357074`. -/
def branch7493 : Tr ℤ :=
  (Tr.node (821357071357071357071357074) (Tr.node (-522019741837509491268033410) (Tr.node
    (-394321766561514195583596215) (Tr.node (231481481481481481481481481) .nil .nil) (Tr.node (0)
    branch6307 .nil)) (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0) branch5322 .nil)))
    (Tr.node (0) (Tr.node (448994252873563218390804598) (Tr.node (254065040650406504065040650)
    .nil .nil) (Tr.node (0) branch5703 .nil)) (Tr.node (0) (Tr.node (292968750000000000000000000)
    branch6909 .nil) (Tr.node (0) branch4732 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7494 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (202922077922077922077922077) .nil .nil) (Tr.node (0) branch6112 .nil)) (Tr.node (0) (Tr.node
    (351617440225035161744022503) branch7110 .nil) (Tr.node (0) branch4918 .nil))) (Tr.node (0)
    (Tr.node (467414529914529914529914531) (Tr.node (-314267756128221244500314267) branch4759
    .nil) .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-971395502645502645502645504`. -/
def branch7495 : Tr ℤ :=
  (Tr.node (-971395502645502645502645504) (Tr.node (-486553432413305024769992924) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) (Tr.node
    (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch7292 .nil) (Tr.node (0) branch5325
    .nil))) (Tr.node (0) (Tr.node (-401192113709307657038055938) .nil (Tr.node (0) branch4724
    .nil)) (Tr.node (0) (Tr.node (-403551251008878127522195318) branch6911 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-138619351261436096479068477`. -/
def branch7496 : Tr ℤ :=
  (Tr.node (-138619351261436096479068477) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7497 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-544034818228366615463389659) (Tr.node (-434027777777777777777777777)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0)
    (Tr.node (319284802043422733077905491) branch7114 .nil) .nil)) (Tr.node (0) (Tr.node
    (-545171339563862928348909658) (Tr.node (240384615384615384615384615) branch7496 .nil)
    (Tr.node (0) branch5515 .nil)) (Tr.node (0) (Tr.node (-279017857142857142857142857)
    branch6499 .nil) (Tr.node (0) branch4526 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-747268604411461554318697177`. -/
def branch7498 : Tr ℤ :=
  (Tr.node (-747268604411461554318697177) (Tr.node (520833333333333333333333334) (Tr.node
    (-375375375375375375375375375) (Tr.node (205761316872427983539094650) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7122 .nil) (Tr.node (0) branch5329
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) .nil .nil) (Tr.node
    (0) branch5910 .nil)) (Tr.node (0) (Tr.node (368188512518409425625920471) branch6914 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7499 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) (Tr.node
    (-255232261357835630423685553) .nil .nil) (Tr.node (0) branch6312 .nil)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) branch7296 .nil) .nil)) (Tr.node (0) (Tr.node
    (405092592592592592592592593) (Tr.node (-182748538011695906432748538) .nil .nil) (Tr.node (0)
    branch4878 .nil)) (Tr.node (0) (Tr.node (-314861460957178841309823678) branch6176 .nil)
    (Tr.node (0) branch4739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7500 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-573394495412844036697247708) (Tr.node (-405844155844155844155844155)
    .nil (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (355618776671408250355618776)
    branch7122 .nil) (Tr.node (0) branch5130 .nil))) (Tr.node (0) (Tr.node
    (534188034188034188034188034) .nil (Tr.node (0) branch5521 .nil)) (Tr.node (0) (Tr.node
    (312500000000000000000000000) branch6504 .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7501 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-483870967741935483870967742) (Tr.node
    (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch5914 .nil)) (Tr.node (0)
    (Tr.node (372023809523809523809523809) .nil .nil) (Tr.node (0) branch4933 .nil))) (Tr.node
    (0) (Tr.node (410692951015531660692951017) (Tr.node (269687162891046386192017259) branch5930
    .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0) (Tr.node (0) branch5130 .nil) (Tr.node (0)
    branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7502 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1194443200925682790168050242) (Tr.node
    (1165674603174603174603174606) branch7492 branch7109) (Tr.node (0) branch7493 branch7494))
    (Tr.node (0) (Tr.node (-1000465723696213714362534692) branch7495 branch7113) (Tr.node (0)
    branch7294 branch7497))) (Tr.node (0) (Tr.node (2199105535079641137599125552) (Tr.node
    (1232205845301083396321491562) branch7498 branch7117) (Tr.node (0) branch7499 branch7120))
    (Tr.node (0) (Tr.node (1509096980930862509809878237) branch7299 branch7500) (Tr.node (0)
    branch7300 branch7501))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `131648235913638757240652975`. -/
def branch7503 : Tr ℤ :=
  (Tr.node (131648235913638757240652975) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `823767006802721088435374151`. -/
def branch7504 : Tr ℤ :=
  (Tr.node (823767006802721088435374151) (Tr.node (-452005259697567389875082183) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) (Tr.node
    (0) branch6509 .nil)) (Tr.node (0) (Tr.node (-326583932070542129327237099) branch7503 .nil)
    (Tr.node (0) branch4914 .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5325 .nil))
    (Tr.node (0) (Tr.node (-392156862745098039215686274) branch6920 .nil) (Tr.node (0) branch4936
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7505 : Tr ℤ :=
  (Tr.node (0) (Tr.node (548245614035087719298245615) (Tr.node (-416666666666666666666666666)
    (Tr.node (-270124257158292814694759589) .nil .nil) (Tr.node (0) branch6121 .nil)) (Tr.node
    (0) (Tr.node (-373412994772218073188946975) branch6337 .nil) .nil)) (Tr.node (0) (Tr.node
    (444613821138211382113821139) (Tr.node (234962406015037593984962406) branch6176 .nil)
    (Tr.node (0) branch5528 .nil)) (Tr.node (0) (Tr.node (288018433179723502304147466) branch6512
    .nil) (Tr.node (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `976800976800976800976800980`. -/
def branch7506 : Tr ℤ :=
  (Tr.node (976800976800976800976800980) (Tr.node (-557583130575831305758313058) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) (Tr.node (0) branch6322 .nil)) (Tr.node (0)
    (Tr.node (328947368421052631578947368) branch6833 .nil) (Tr.node (0) branch5338 .nil)))
    (Tr.node (0) (Tr.node (414299242424242424242424242) .nil (Tr.node (0) branch4951 .nil))
    (Tr.node (0) (Tr.node (-318066157760814249363867684) .nil .nil) (Tr.node (0) branch4749
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7507 : Tr ℤ :=
  (Tr.node (0) (Tr.node (791910331384015594541910332) (Tr.node (411184210526315789473684211)
    (Tr.node (-274876305662451896646509070) .nil .nil) (Tr.node (0) branch5921 .nil)) (Tr.node
    (0) (Tr.node (-262605042016806722689075630) branch7128 .nil) (Tr.node (0) branch4609 .nil)))
    (Tr.node (0) (Tr.node (578703703703703703703703704) (Tr.node (0) branch6504 .nil) (Tr.node
    (0) branch5532 .nil)) (Tr.node (0) (Tr.node (325520833333333333333333333) branch6514 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `922567377645502645502645505`. -/
def branch7508 : Tr ℤ :=
  (Tr.node (922567377645502645502645505) (Tr.node (-536690085870413739266198283) (Tr.node
    (-399361022364217252396166134) .nil (Tr.node (0) branch6325 .nil)) (Tr.node (0) (Tr.node
    (258264462809917355371900826) branch7309 .nil) .nil)) (Tr.node (0) (Tr.node
    (372023809523809523809523809) (Tr.node (-292911540714704159343878148) .nil .nil) (Tr.node (0)
    branch5719 .nil)) (Tr.node (0) (Tr.node (-313807531380753138075313808) branch6720 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-137854976564653984008822718`. -/
def branch7509 : Tr ℤ :=
  (Tr.node (-137854976564653984008822718) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7510 : Tr ℤ :=
  (Tr.node (0) (Tr.node (781250000000000000000000001) (Tr.node (-462392108508014796547472256)
    (Tr.node (204248366013071895424836601) .nil .nil) (Tr.node (0) branch6128 .nil)) .nil)
    (Tr.node (0) (Tr.node (-525525525525525525525525525) (Tr.node (-248015873015873015873015873)
    branch7509 .nil) (Tr.node (0) branch5536 .nil)) (Tr.node (0) (Tr.node (0) branch6519 .nil)
    (Tr.node (0) branch4542 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7511 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (385802469135802469135802469)
    (Tr.node (-250626566416040100250626566) .nil .nil) (Tr.node (0) branch6327 .nil)) (Tr.node
    (0) (Tr.node (280583613916947250280583613) branch5930 .nil) .nil)) (Tr.node (0) (Tr.node
    (-407925407925407925407925409) (Tr.node (-201612903225806451612903225) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (372023809523809523809523809) branch5921 .nil) (Tr.node (0) branch4942
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7512 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-566465256797583081570996980) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) .nil .nil) (Tr.node (0) branch5436 .nil)) (Tr.node
    (0) (Tr.node (0) branch7132 .nil) (Tr.node (0) branch4817 .nil))) (Tr.node (0) (Tr.node
    (-482253086419753086419753086) (Tr.node (-310366232153941651148355058) .nil .nil) (Tr.node
    (0) branch4724 .nil)) (Tr.node (0) (Tr.node (0) branch5265 .nil) (Tr.node (0) branch4545
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-111607142857142857142857142`. -/
def branch7513 : Tr ℤ :=
  (Tr.node (-111607142857142857142857142) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7514 : Tr ℤ :=
  (Tr.node (0) (Tr.node (637755102040816326530612247) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) .nil .nil) (Tr.node (0) branch5926 .nil)) (Tr.node (0)
    (Tr.node (370370370370370370370370370) branch5695 .nil) (Tr.node (0) branch4945 .nil)))
    (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node (242248062015503875968992248)
    branch7513 .nil) (Tr.node (0) branch4749 .nil)) (Tr.node (0) (Tr.node
    (-362318840579710144927536232) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4006285060963936188583560333`. -/
def branch7515 : Tr ℤ :=
  (Tr.node (4006285060963936188583560333) (Tr.node (-1658278244747903721948299062) (Tr.node (0)
    (Tr.node (0) branch7504 branch7303) (Tr.node (0) branch7304 branch7505)) (Tr.node (0)
    (Tr.node (-1087310767761895581444453628) branch7306 branch7127) (Tr.node (0) branch7506
    branch7507))) (Tr.node (0) (Tr.node (1905080752914217558328362439) (Tr.node
    (1186687059082892416225749564) branch7308 branch7131) (Tr.node (0) branch7508 branch7510))
    (Tr.node (0) (Tr.node (-870136199083567504620136202) branch7511 branch7512) (Tr.node (0)
    branch7313 branch7514))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `135648399348887683125339120`. -/
def branch7516 : Tr ℤ :=
  (Tr.node (135648399348887683125339120) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `799724651765468091998704245`. -/
def branch7517 : Tr ℤ :=
  (Tr.node (799724651765468091998704245) (Tr.node (-459251837007348029392117569) (Tr.node
    (355113636363636363636363636) (Tr.node (227479526842584167424931756) .nil .nil) (Tr.node (0)
    branch6524 .nil)) (Tr.node (0) (Tr.node (173611111111111111111111111) branch7516 .nil)
    (Tr.node (0) branch5344 .nil))) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (-281056773468240584598088813) .nil .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0)
    (Tr.node (370370370370370370370370370) branch6932 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1091269841269841269841269844`. -/
def branch7518 : Tr ℤ :=
  (Tr.node (-1091269841269841269841269844) (Tr.node (477430555555555555555555556) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) (Tr.node (0)
    branch6332 .nil)) (Tr.node (0) (Tr.node (-342700479780671692940370116) branch7316 .nil)
    (Tr.node (0) branch5346 .nil))) (Tr.node (0) (Tr.node (-422093584177520501688374337) .nil
    (Tr.node (0) branch5727 .nil)) (Tr.node (0) (Tr.node (-234962406015037593984962406)
    branch6934 .nil) (Tr.node (0) branch4757 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `103135313531353135313531353`. -/
def branch7519 : Tr ℤ :=
  (Tr.node (103135313531353135313531353) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7520 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-610749185667752442996742671) (Tr.node (-457875457875457875457875458)
    (Tr.node (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) branch6925 .nil) (Tr.node (0) branch5151 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (297619047619047619047619047) branch7519 .nil) (Tr.node (0) branch4560
    .nil)) (Tr.node (0) (Tr.node (304383116883116883116883117) branch6527 .nil) (Tr.node (0)
    branch4551 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-686451515835402091326261945`. -/
def branch7521 : Tr ℤ :=
  (Tr.node (-686451515835402091326261945) (Tr.node (567574786324786324786324787) (Tr.node
    (360576923076923076923076923) .nil (Tr.node (0) branch6334 .nil)) (Tr.node (0) (Tr.node
    (306372549019607843137254901) branch7318 .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (250000000000000000000000000) .nil .nil) (Tr.node (0) branch5930 .nil))
    (Tr.node (0) (Tr.node (303398058252427184466019417) branch6936 .nil) (Tr.node (0) branch4949
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7522 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) .nil .nil)
    (Tr.node (0) branch5933 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0)
    branch4951 .nil))) (Tr.node (0) (Tr.node (-549278091650973006905210296) (Tr.node
    (-321543408360128617363344051) branch6934 .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) branch6530 .nil) (Tr.node (0) branch4555 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-140646976090014064697609001`. -/
def branch7523 : Tr ℤ :=
  (Tr.node (-140646976090014064697609001) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `910479323308270676691729324`. -/
def branch7524 : Tr ℤ :=
  (Tr.node (910479323308270676691729324) (Tr.node (536941580756013745704467355) (Tr.node (0)
    (Tr.node (226449275362318840579710144) .nil .nil) (Tr.node (0) branch6337 .nil)) (Tr.node (0)
    (Tr.node (315656565656565656565656565) branch7523 .nil) (Tr.node (0) branch5351 .nil)))
    (Tr.node (0) (Tr.node (442216981132075471698113208) .nil (Tr.node (0) branch5935 .nil))
    (Tr.node (0) (Tr.node (384024577572964669738863287) .nil .nil) (Tr.node (0) branch4953
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-138159712627797734180712904`. -/
def branch7525 : Tr ℤ :=
  (Tr.node (-138159712627797734180712904) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7526 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047620) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) (Tr.node (0) branch6140 .nil)) (Tr.node (0)
    (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4955 .nil))) (Tr.node
    (0) (Tr.node (-533211456429006703229737965) (Tr.node (0) branch7525 .nil) (Tr.node (0)
    branch5546 .nil)) (Tr.node (0) (Tr.node (337837837837837837837837838) branch6533 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7527 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1524470119136113848540175515) (Tr.node (-1109908309084918708094853617)
    (Tr.node (-716011042097998619737750177) branch7517 branch6727) (Tr.node (0) branch7518
    branch7520)) (Tr.node (0) (Tr.node (-1801782246546500932465844751) branch7521 branch7137)
    (Tr.node (0) branch7321 branch7522))) (Tr.node (0) (Tr.node (2236975751275093677589480670)
    (Tr.node (-909259681189505750909259686) branch7524 branch7140) (Tr.node (0) branch7322
    branch7526)) (Tr.node (0) (Tr.node (1555046668122326017062859171) branch7324 branch7325)
    (Tr.node (0) branch7327 branch7144))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `81380208333333333333333333`. -/
def branch7528 : Tr ℤ :=
  (Tr.node (81380208333333333333333333) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `768362900715841892312480550`. -/
def branch7529 : Tr ℤ :=
  (Tr.node (768362900715841892312480550) (Tr.node (0) (Tr.node (339059674502712477396021700)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (271444082519001085776330076) branch7528 .nil) (Tr.node (0) branch5550 .nil))) (Tr.node (0)
    (Tr.node (446428571428571428571428572) .nil .nil) (Tr.node (0) (Tr.node
    (-274122807017543859649122807) branch6945 .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `740740740740740740740740742`. -/
def branch7530 : Tr ℤ :=
  (Tr.node (740740740740740740740740742) (Tr.node (569661458333333333333333334) (Tr.node
    (-391849529780564263322884013) (Tr.node (237416904083570750237416904) .nil .nil) (Tr.node (0)
    branch6341 .nil)) (Tr.node (0) (Tr.node (-231481481481481481481481481) branch7331 .nil)
    (Tr.node (0) branch5359 .nil))) (Tr.node (0) (Tr.node (445156695156695156695156695) (Tr.node
    (-289855072463768115942028985) .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0)
    (Tr.node (0) branch6947 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `132908027644869750132908027`. -/
def branch7531 : Tr ℤ :=
  (Tr.node (132908027644869750132908027) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7532 : Tr ℤ :=
  (Tr.node (0) (Tr.node (737028301886792452830188680) (Tr.node (-452352231604342581423401689)
    (Tr.node (148809523809523809523809523) .nil .nil) (Tr.node (0) branch5169 .nil)) (Tr.node (0)
    (Tr.node (325520833333333333333333333) .nil .nil) (Tr.node (0) branch5159 .nil))) (Tr.node
    (0) (Tr.node (543478260869565217391304348) (Tr.node (300480769230769230769230769) branch7531
    .nil) (Tr.node (0) branch5552 .nil)) (Tr.node (0) (Tr.node (0) branch5760 .nil) (Tr.node (0)
    branch4564 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-730146092407238904054190680`. -/
def branch7533 : Tr ℤ :=
  (Tr.node (-730146092407238904054190680) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch6159
    .nil)) (Tr.node (0) (Tr.node (0) branch7335 .nil) (Tr.node (0) branch5362 .nil))) (Tr.node
    (0) (Tr.node (379774305555555555555555556) (Tr.node (245821042281219272369714847) .nil .nil)
    (Tr.node (0) branch5743 .nil)) (Tr.node (0) (Tr.node (317258883248730964467005076) branch6425
    .nil) (Tr.node (0) branch4773 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-140252454417952314165497896`. -/
def branch7534 : Tr ℤ :=
  (Tr.node (-140252454417952314165497896) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `811688311688311688311688312`. -/
def branch7535 : Tr ℤ :=
  (Tr.node (811688311688311688311688312) (Tr.node (526094276094276094276094276) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) .nil .nil) (Tr.node (0) branch6542 .nil)) (Tr.node
    (0) (Tr.node (0) branch7534 .nil) (Tr.node (0) branch5364 .nil))) (Tr.node (0) (Tr.node
    (500000000000000000000000000) (Tr.node (234741784037558685446009389) .nil .nil) (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (-396510705789056304520222045) branch6953 .nil)
    (Tr.node (0) branch4968 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1067157186948853615520282190`. -/
def branch7536 : Tr ℤ :=
  (Tr.node (-1067157186948853615520282190) (Tr.node (-534188034188034188034188035) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) (Tr.node (0) branch5642 .nil)) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) branch7338 .nil) (Tr.node (0) branch4885 .nil)))
    (Tr.node (0) (Tr.node (0) (Tr.node (-204248366013071895424836601) .nil .nil) (Tr.node (0)
    branch5746 .nil)) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil .nil) (Tr.node
    (0) branch4776 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7537 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-622923588039867109634551497) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) .nil .nil) (Tr.node (0) branch6156 .nil)) (Tr.node (0)
    (Tr.node (282805429864253393665158371) branch5760 .nil) (Tr.node (0) branch4597 .nil)))
    (Tr.node (0) (Tr.node (-482253086419753086419753086) (Tr.node (303030303030303030303030303)
    branch6504 .nil) (Tr.node (0) branch5557 .nil)) (Tr.node (0) (Tr.node
    (-350795135640785781103835360) branch5648 .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-706542779713511420828494002`. -/
def branch7538 : Tr ℤ :=
  (Tr.node (-706542779713511420828494002) (Tr.node (574945887445887445887445888) (Tr.node
    (320512820512820512820512821) .nil (Tr.node (0) branch6049 .nil)) (Tr.node (0) (Tr.node
    (-336700336700336700336700336) .nil .nil) (Tr.node (0) branch5367 .nil))) (Tr.node (0)
    (Tr.node (-406787540678754067875406788) .nil (Tr.node (0) branch5705 .nil)) (Tr.node (0)
    (Tr.node (0) branch6957 .nil) (Tr.node (0) branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-139004726160689463441757019`. -/
def branch7539 : Tr ℤ :=
  (Tr.node (-139004726160689463441757019) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7540 : Tr ℤ :=
  (Tr.node (0) (Tr.node (768849206349206349206349207) (Tr.node (418526785714285714285714286) .nil
    (Tr.node (0) branch5952 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    branch6934 .nil) (Tr.node (0) branch4973 .nil))) (Tr.node (0) (Tr.node
    (-555555555555555555555555556) (Tr.node (304878048780487804878048780) branch7539 .nil) .nil)
    (Tr.node (0) (Tr.node (361271676300578034682080924) branch6549 .nil) (Tr.node (0) branch4576
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7541 : Tr ℤ :=
  (Tr.node (0) (Tr.node (2421299535457101603254461691) (Tr.node (0) (Tr.node
    (1110166288737717309145880577) branch7529 branch7330) (Tr.node (0) branch7530 branch7532))
    (Tr.node (0) (Tr.node (1440232525758841548315232527) branch7334 branch7148) (Tr.node (0)
    branch7533 branch6747))) (Tr.node (0) (Tr.node (-1084597785331276237542535804) (Tr.node
    (1212952628968253968253968256) branch7535 branch7150) (Tr.node (0) branch7536 branch7537))
    (Tr.node (0) (Tr.node (0) branch7538 branch7152) (Tr.node (0) branch7342 branch7540))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `116550116550116550116550116`. -/
def branch7542 : Tr ℤ :=
  (Tr.node (116550116550116550116550116) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `843858885017421602787456447`. -/
def branch7543 : Tr ℤ :=
  (Tr.node (843858885017421602787456447) (Tr.node (-434027777777777777777777779) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) .nil .nil) (Tr.node (0) branch6552 .nil)) (Tr.node
    (0) (Tr.node (-327868852459016393442622950) branch7542 .nil) (Tr.node (0) branch5370 .nil)))
    (Tr.node (0) (Tr.node (462962962962962962962962963) (Tr.node (210437710437710437710437710)
    .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node (378787878787878787878787878)
    .nil .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `120192307692307692307692307`. -/
def branch7544 : Tr ℤ :=
  (Tr.node (120192307692307692307692307) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7545 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-606796116504854368932038838) (Tr.node (456204379562043795620437956)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch6163 .nil)) (Tr.node
    (0) (Tr.node (-283446712018140589569160997) branch7155 .nil) (Tr.node (0) branch5169 .nil)))
    (Tr.node (0) (Tr.node (-516224188790560471976401181) (Tr.node (0) branch7544 .nil) .nil)
    (Tr.node (0) (Tr.node (-348189415041782729805013928) branch6555 .nil) (Tr.node (0) branch4580
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7546 : Tr ℤ :=
  (Tr.node (0) (Tr.node (669642857142857142857142859) (Tr.node (446428571428571428571428572) .nil
    (Tr.node (0) branch5961 .nil)) (Tr.node (0) (Tr.node (0) branch6967 .nil) (Tr.node (0)
    branch4979 .nil))) (Tr.node (0) (Tr.node (-578703703703703703703703703) (Tr.node
    (293427230046948356807511737) .nil .nil) (Tr.node (0) branch5565 .nil)) (Tr.node (0) (Tr.node
    (-358851674641148325358851675) branch6557 .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `105396290050590219224283305`. -/
def branch7547 : Tr ℤ :=
  (Tr.node (105396290050590219224283305) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-753794967768766895404449991`. -/
def branch7548 : Tr ℤ :=
  (Tr.node (-753794967768766895404449991) (Tr.node (-491898148148148148148148149) (Tr.node
    (-376128385155466399197592779) .nil (Tr.node (0) branch6356 .nil)) (Tr.node (0) (Tr.node
    (289351851851851851851851851) branch7547 .nil) (Tr.node (0) branch5375 .nil))) (Tr.node (0)
    (Tr.node (-506072874493927125506072874) (Tr.node (-283286118980169971671388101) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-248015873015873015873015873) branch5436 .nil) (Tr.node (0)
    branch4981 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `949694113756613756613756617`. -/
def branch7549 : Tr ℤ :=
  (Tr.node (949694113756613756613756617) (Tr.node (0) (Tr.node (334224598930481283422459893)
    (Tr.node (-202922077922077922077922077) .nil .nil) (Tr.node (0) branch6358 .nil)) (Tr.node
    (0) (Tr.node (0) branch6176 .nil) (Tr.node (0) branch5378 .nil))) (Tr.node (0) (Tr.node
    (-413359788359788359788359789) (Tr.node (277777777777777777777777777) .nil .nil) (Tr.node (0)
    branch5757 .nil)) (Tr.node (0) (Tr.node (-315391084945332211942809084) branch6759 .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7550 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-465838509316770186335403726) (Tr.node
    (-192901234567901234567901234) .nil .nil) (Tr.node (0) branch5687 .nil)) (Tr.node (0)
    (Tr.node (-379650721336370539104024297) branch7161 .nil) (Tr.node (0) branch4573 .nil)))
    (Tr.node (0) (Tr.node (-531268973891924711596842745) (Tr.node (-243664717348927875243664717)
    branch6962 .nil) .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) branch6560 .nil)
    (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-139314572304263025912510448`. -/
def branch7551 : Tr ℤ :=
  (Tr.node (-139314572304263025912510448) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7552 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-581554460864805692391899292) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) .nil .nil) (Tr.node (0) branch5967 .nil)) (Tr.node
    (0) (Tr.node (339673913043478260869565217) branch5869 .nil) .nil)) (Tr.node (0) (Tr.node
    (-443262411347517730496453901) (Tr.node (-223214285714285714285714285) branch7551 .nil)
    (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (0) branch6563 .nil) (Tr.node (0)
    branch4593 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7553 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1829238254053664497129339348) (Tr.node (-2467325627825701688014015329)
    (Tr.node (-703771537104870438203771539) branch7543 branch7154) (Tr.node (0) branch7346
    branch7545)) (Tr.node (0) (Tr.node (0) branch7348 branch6757) (Tr.node (0) branch7349
    branch7546))) (Tr.node (0) (Tr.node (-1629383201341887193137710323) (Tr.node
    (1333085317460317460317460322) branch7548 branch7159) (Tr.node (0) branch7549 branch7550))
    (Tr.node (0) (Tr.node (-912252175600764464227469571) branch7351 branch7164) (Tr.node (0)
    branch6762 branch7552))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `744047619047619047619047622`. -/
def branch7554 : Tr ℤ :=
  (Tr.node (744047619047619047619047622) (Tr.node (-453795379537953795379537955) (Tr.node
    (347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) branch5903 .nil) (Tr.node (0) branch5572
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node
    (0) branch5970 .nil)) (Tr.node (0) (Tr.node (326797385620915032679738562) branch6975 .nil)
    (Tr.node (0) branch4987 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7555 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-519652305366591080876795164) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5741 .nil)) (Tr.node (0)
    (Tr.node (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (364583333333333333333333334) (Tr.node (-205592105263157894736842105) .nil .nil) (Tr.node (0)
    branch4796 .nil)) (Tr.node (0) (Tr.node (-310173697270471464019851117) branch6563 .nil)
    (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-795479482115426815887645382`. -/
def branch7556 : Tr ℤ :=
  (Tr.node (-795479482115426815887645382) (Tr.node (0) (Tr.node (347222222222222222222222222)
    (Tr.node (-171703296703296703296703296) .nil .nil) (Tr.node (0) branch6364 .nil)) (Tr.node
    (0) (Tr.node (321750321750321750321750321) branch6504 .nil) .nil)) (Tr.node (0) (Tr.node
    (379774305555555555555555556) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301932367149758454106280193) branch6978 .nil) (Tr.node (0) branch4675
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch7557 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737158289241622574955908291) (Tr.node (393081761006289308176100629)
    (Tr.node (-179597701149425287356321839) .nil .nil) (Tr.node (0) branch4878 .nil)) (Tr.node
    (0) (Tr.node (-383141762452107279693486590) .nil .nil) (Tr.node (0) branch4990 .nil)))
    (Tr.node (0) (Tr.node (511695906432748538011695907) (Tr.node (-320307495195387572069186418)
    branch6499 .nil) (Tr.node (0) branch5580 .nil)) (Tr.node (0) (Tr.node (0) branch6569 .nil)
    (Tr.node (0) branch4601 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-140409997191800056163998876`. -/
def branch7558 : Tr ℤ :=
  (Tr.node (-140409997191800056163998876) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-937810019841269841269841271`. -/
def branch7559 : Tr ℤ :=
  (Tr.node (-937810019841269841269841271) (Tr.node (-468643490115882753919563737) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) (Tr.node
    (0) branch6369 .nil)) (Tr.node (0) (Tr.node (0) branch7558 .nil) (Tr.node (0) branch5338
    .nil))) (Tr.node (0) (Tr.node (-503355704697986577181208054) .nil (Tr.node (0) branch5976
    .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) branch6981 .nil) (Tr.node (0)
    branch4992 .nil))))

end TernaryGoldbach.MinorArcs.SmallG2
