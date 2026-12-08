/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup007
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup008
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup009
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1178075396825396825396825398`. -/
def branch5400 : Tr ℤ :=
  (Tr.node (-1178075396825396825396825398) (Tr.node (-620039682539682539682539683) (Tr.node
    (487329434697855750487329434) .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    .nil .nil) (Tr.node (0) branch5399 .nil))) (Tr.node (0) (Tr.node
    (-531914893617021276595744681) (Tr.node (-289184499710815500289184499) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (307881773399014778325123152) .nil .nil) (Tr.node (0) branch4810
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5401 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3909583832040378210739763506) (Tr.node (-1473564477055347087570503255)
    (Tr.node (0) branch5393 branch4802) (Tr.node (0) branch4999 branch5196)) (Tr.node (0)
    (Tr.node (1563016699735449735449735453) branch5001 branch5394) (Tr.node (0) branch5198
    branch5002))) (Tr.node (0) (Tr.node (2881645775288801259800865080) (Tr.node
    (-1181782850597283586974308626) branch5396 branch5397) (Tr.node (0) branch5398 branch5201))
    (Tr.node (0) (Tr.node (1910701232247284878863826236) branch5400 branch5203) (Tr.node (0)
    branch5204 branch5005))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5260637282426378831295844402`. -/
def branch5402 : Tr ℤ :=
  (Tr.node (5260637282426378831295844402) (Tr.node (-5769831659498656818233496811) (Tr.node
    (-4835840585161050099011900738) (Tr.node (5831525460443827072779992757) branch5218
    branch5231) (Tr.node (0) branch5243 branch5257)) (Tr.node (0) (Tr.node
    (-3565835814896317266806030614) branch5268 branch5283) (Tr.node (0) branch5294 branch5308)))
    (Tr.node (0) (Tr.node (-5329500633293773122217247505) (Tr.node
    (-3631767730157950321774824456) branch5321 branch5333) (Tr.node (0) branch5343 branch5358))
    (Tr.node (0) (Tr.node (0) branch5369 branch5384) (Tr.node (0) branch5391 branch5401))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `985360360360360360360360361`. -/
def branch5403 : Tr ℤ :=
  (Tr.node (985360360360360360360360361) (Tr.node (-542534722222222222222222222) (Tr.node
    (462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) (Tr.node (0) branch4474 .nil))) (Tr.node (0) (Tr.node
    (405844155844155844155844156) (Tr.node (-279017857142857142857142857) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (292740046838407494145199063) .nil .nil) (Tr.node (0) branch4817
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5404 : Tr ℤ :=
  (Tr.node (0) (Tr.node (603070175438596491228070176) (Tr.node (395569620253164556962025317) .nil
    .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch5013
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-446428571428571428571428571) .nil .nil) (Tr.node (0) branch4408
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5405 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (239463601532567049808429118) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (366568914956011730205278592) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-689338235294117647058823529) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4703 .nil)) (Tr.node (0) (Tr.node (-473484848484848484848484848) .nil .nil) (Tr.node
    (0) branch4411 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-781250000000000000000000001`. -/
def branch5406 : Tr ℤ :=
  (Tr.node (-781250000000000000000000001) (Tr.node (-588037634408602150537634409) (Tr.node
    (-372023809523809523809523809) (Tr.node (231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch5214
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5407 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-426136363636363636363636364) .nil .nil) (Tr.node (0) .nil
    (Tr.node (0) branch5016 .nil))) (Tr.node (0) (Tr.node (568181818181818181818181818) (Tr.node
    (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (329815303430079155672823218) .nil .nil) (Tr.node (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5408 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-753837719298245614035087720) (Tr.node (400641025641025641025641026)
    (Tr.node (251509054325955734406438631) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5018 .nil))) (Tr.node (0) (Tr.node (668449197860962566844919786) (Tr.node
    (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0)
    (Tr.node (-466417910447761194029850746) .nil .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-189393939393939393939393939`. -/
def branch5409 : Tr ℤ :=
  (Tr.node (-189393939393939393939393939) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5410 : Tr ℤ :=
  (Tr.node (0) (Tr.node (616039426523297491039426524) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-367647058823529411764705882) .nil .nil) (Tr.node (0) branch5020 .nil))) (Tr.node (0)
    (Tr.node (0) .nil (Tr.node (0) branch5409 .nil)) (Tr.node (0) (Tr.node
    (-452898550724637681159420289) .nil .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-136165577342047930283224400`. -/
def branch5411 : Tr ℤ :=
  (Tr.node (-136165577342047930283224400) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5412 : Tr ℤ :=
  (Tr.node (0) (Tr.node (972985347985347985347985349) (Tr.node (-478316326530612244897959183)
    (Tr.node (-172176308539944903581267217) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-385802469135802469135802469) .nil .nil) (Tr.node (0) branch4823 .nil))) (Tr.node (0)
    (Tr.node (589622641509433962264150943) (Tr.node (308641975308641975308641975) .nil .nil)
    (Tr.node (0) branch5411 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4417 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2461890320309145654124294013`. -/
def branch5413 : Tr ℤ :=
  (Tr.node (-2461890320309145654124294013) (Tr.node (0) (Tr.node (-1360008093149540517961570595)
    (Tr.node (-1551477072310405643738977074) branch5403 branch5009) (Tr.node (0) branch5207
    branch5208)) (Tr.node (0) (Tr.node (-1194093088624338624338624342) branch5210 branch5404)
    (Tr.node (0) branch5213 branch5405))) (Tr.node (0) (Tr.node (2333812224163101356083812228)
    (Tr.node (-1023508361678004535147392292) branch5406 branch5407) (Tr.node (0) branch4630
    branch5408)) (Tr.node (0) (Tr.node (1582249412110523221634332750) branch5217 branch5410)
    (Tr.node (0) branch5022 branch5412))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5414 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-609485815602836879432624115) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch5025
    .nil))) (Tr.node (0) (Tr.node (592417061611374407582938388) (Tr.node
    (-236742424242424242424242424) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-437062937062937062937062937) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-191131498470948012232415902`. -/
def branch5415 : Tr ℤ :=
  (Tr.node (-191131498470948012232415902) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5416 : Tr ℤ :=
  (Tr.node (0) (Tr.node (810185185185185185185185185) (Tr.node (0) (Tr.node
    (225225225225225225225225225) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-374251497005988023952095808) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (548245614035087719298245614) (Tr.node (235404896421845574387947269) .nil .nil) (Tr.node (0)
    branch5415 .nil)) (Tr.node (0) (Tr.node (434027777777777777777777777) .nil .nil) (Tr.node (0)
    branch4421 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-117702448210922787193973634`. -/
def branch5417 : Tr ℤ :=
  (Tr.node (-117702448210922787193973634) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5418 : Tr ℤ :=
  (Tr.node (0) (Tr.node (769927536231884057971014494) (Tr.node (416666666666666666666666667)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (304136253041362530413625304) .nil .nil) (Tr.node (0) branch5029 .nil))) (Tr.node (0)
    (Tr.node (568181818181818181818181818) (Tr.node (289351851851851851851851851) .nil .nil)
    (Tr.node (0) branch5417 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4423 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1220627139744786803610333025`. -/
def branch5419 : Tr ℤ :=
  (Tr.node (1220627139744786803610333025) (Tr.node (762195121951219512195121951) (Tr.node
    (407166123778501628664495114) .nil .nil) (Tr.node (0) (Tr.node (304878048780487804878048780)
    .nil .nil) (Tr.node (0) branch5221 .nil))) (Tr.node (0) (Tr.node
    (-564759036144578313253012048) .nil .nil) (Tr.node (0) (Tr.node
    (-425170068027210884353741496) .nil .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-193498452012383900928792569`. -/
def branch5420 : Tr ℤ :=
  (Tr.node (-193498452012383900928792569) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5421 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047621) (Tr.node (-473484848484848484848484849)
    (Tr.node (-275330396475770925110132158) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-320512820512820512820512820) .nil .nil) (Tr.node (0) branch5420 .nil)) (Tr.node (0)
    (Tr.node (396825396825396825396825396) .nil .nil) (Tr.node (0) branch4425 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `144175317185697808535178777`. -/
def branch5422 : Tr ℤ :=
  (Tr.node (144175317185697808535178777) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5423 : Tr ℤ :=
  (Tr.node (0) (Tr.node (894360269360269360269360270) (Tr.node (-347222222222222222222222222)
    .nil .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) (Tr.node (0)
    branch4829 .nil))) (Tr.node (0) (Tr.node (-679347826086956521739130435) (Tr.node
    (301932367149758454106280193) .nil .nil) (Tr.node (0) branch5422 .nil)) (Tr.node (0) (Tr.node
    (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1060267857142857142857142859`. -/
def branch5424 : Tr ℤ :=
  (Tr.node (-1060267857142857142857142859) (Tr.node (-639619883040935672514619883) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (308641975308641975308641975) .nil .nil) (Tr.node (0) branch5228 .nil))) (Tr.node (0)
    (Tr.node (-526685393258426966292134832) (Tr.node (-198412698412698412698412698) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-408496732026143790849673202) .nil .nil) (Tr.node (0) branch4642
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `179856115107913669064748201`. -/
def branch5425 : Tr ℤ :=
  (Tr.node (179856115107913669064748201) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5426 : Tr ℤ :=
  (Tr.node (0) (Tr.node (789141414141414141414141415) (Tr.node (422297297297297297297297298)
    (Tr.node (-268240343347639484978540772) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5033 .nil))) (Tr.node (0)
    (Tr.node (641025641025641025641025641) (Tr.node (258799171842650103519668737) .nil .nil)
    (Tr.node (0) branch5425 .nil)) (Tr.node (0) (Tr.node (398089171974522292993630573) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-881185807656395891690009340`. -/
def branch5427 : Tr ℤ :=
  (Tr.node (-881185807656395891690009340) (Tr.node (0) (Tr.node (510204081632653061224489795)
    (Tr.node (-161498708010335917312661498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (333333333333333333333333333) .nil .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-411184210526315789473684211) (Tr.node (-299043062200956937799043062) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) (Tr.node (0) branch4644
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5428 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795717592592592592592592595) (Tr.node (-434027777777777777777777777)
    (Tr.node (268817204301075268817204301) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4834 .nil))) (Tr.node (0) (Tr.node (-560897435897435897435897436) .nil (Tr.node (0)
    branch4878 .nil)) (Tr.node (0) (Tr.node (-484496124031007751937984496) .nil .nil) (Tr.node
    (0) branch4429 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5429 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1906152421250557809935380999) (Tr.node (1942296555783397888661046557)
    (Tr.node (-1128885582010582010582010584) branch5219 branch5414) (Tr.node (0) branch5027
    branch5416)) (Tr.node (0) (Tr.node (0) branch5220 branch5418) (Tr.node (0) branch5419
    branch5421))) (Tr.node (0) (Tr.node (-1458535871861049130598716141) (Tr.node (0) branch5224
    branch5225) (Tr.node (0) branch5227 branch5423)) (Tr.node (0) (Tr.node
    (1868821358952937900306321360) branch5424 branch5426) (Tr.node (0) branch5427 branch5428))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-909391534391534391534391535`. -/
def branch5430 : Tr ℤ :=
  (Tr.node (-909391534391534391534391535) (Tr.node (-520833333333333333333333333) (Tr.node
    (-490196078431372549019607843) (Tr.node (237191650853889943074003795) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (244618395303326810176125244) .nil .nil) (Tr.node (0) branch5278
    .nil))) (Tr.node (0) (Tr.node (490196078431372549019607843) .nil .nil) (Tr.node (0) (Tr.node
    (-391849529780564263322884012) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-928469678469678469678469680`. -/
def branch5431 : Tr ℤ :=
  (Tr.node (-928469678469678469678469680) (Tr.node (-707928802588996763754045308) (Tr.node
    (-541125541125541125541125541) (Tr.node (-198412698412698412698412698) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5234 .nil))) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (277777777777777777777777777) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (369822485207100591715976331) .nil .nil) (Tr.node (0) branch4651
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `988924050632911392405063292`. -/
def branch5432 : Tr ℤ :=
  (Tr.node (988924050632911392405063292) (Tr.node (-592818428184281842818428185) (Tr.node (0)
    (Tr.node (205254515599343185550082101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (288018433179723502304147465) .nil .nil) (Tr.node (0) branch5236 .nil))) (Tr.node (0)
    (Tr.node (-372023809523809523809523810) (Tr.node (211505922165820642978003384) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) (Tr.node (0) branch4842
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5433 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-629578754578754578754578756) (Tr.node (400641025641025641025641026)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4528 .nil))) (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node
    (287356321839080459770114942) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (422297297297297297297297297) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5434 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-763888888888888888888888890) (Tr.node (461254612546125461254612546)
    (Tr.node (-272331154684095860566448801) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-377643504531722054380664652) .nil .nil) (Tr.node (0) branch4844 .nil))) (Tr.node (0)
    (Tr.node (612745098039215686274509804) .nil (Tr.node (0) branch5285 .nil)) (Tr.node (0)
    (Tr.node (-336021505376344086021505376) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `848475355054302422723475355`. -/
def branch5435 : Tr ℤ :=
  (Tr.node (848475355054302422723475355) (Tr.node (-634057971014492753623188407) (Tr.node
    (490196078431372549019607843) (Tr.node (231910946196660482374768089) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) .nil (Tr.node (0) (Tr.node (338753387533875338753387533) .nil .nil)
    (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-124007936507936507936507936`. -/
def branch5436 : Tr ℤ :=
  (Tr.node (-124007936507936507936507936) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5437 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-702711640211640211640211641) (Tr.node (387396694214876033057851239)
    .nil .nil) (Tr.node (0) (Tr.node (-368731563421828908554572271) .nil .nil) (Tr.node (0)
    branch5045 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil
    .nil) (Tr.node (0) branch5436 .nil)) (Tr.node (0) (Tr.node (340599455040871934604904632) .nil
    .nil) (Tr.node (0) branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5438 : Tr ℤ :=
  (Tr.node (0) (Tr.node (964506172839506172839506173) (Tr.node (-480769230769230769230769231)
    (Tr.node (-277161862527716186252771618) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4848 .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095) (Tr.node
    (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5212 .nil)) (Tr.node (0) (Tr.node
    (454545454545454545454545454) .nil .nil) (Tr.node (0) branch4445 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3052174706557068136973312541`. -/
def branch5439 : Tr ℤ :=
  (Tr.node (-3052174706557068136973312541) (Tr.node (3196231689336052968885841712) (Tr.node
    (1943236009847851953115111012) (Tr.node (1401289682539682539682539683) branch5430 branch5038)
    (Tr.node (0) branch5232 branch5233)) (Tr.node (0) (Tr.node (1638504864311315924219150029)
    branch5040 branch5042) (Tr.node (0) branch5431 branch5043))) (Tr.node (0) (Tr.node
    (2341252700353577546560002707) (Tr.node (1341916185666185666185666189) branch5432 branch5433)
    (Tr.node (0) branch5240 branch5434)) (Tr.node (0) (Tr.node (-1357560568086883876357560568)
    branch5435 branch5437) (Tr.node (0) branch4293 branch5438))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5440 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-616039426523297491039426524) (Tr.node (-390625000000000000000000000)
    (Tr.node (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-358166189111747851002865329) .nil .nil) (Tr.node (0) branch5048 .nil))) (Tr.node (0)
    (Tr.node (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node
    (420875420875420875420875420) .nil .nil) (Tr.node (0) branch4657 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `143513203214695752009184845`. -/
def branch5441 : Tr ℤ :=
  (Tr.node (143513203214695752009184845) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5442 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (416666666666666666666666667)
    (Tr.node (203252032520325203252032520) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-375375375375375375375375375) .nil .nil) (Tr.node (0) branch5050 .nil))) (Tr.node (0)
    (Tr.node (0) .nil (Tr.node (0) branch5441 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4448
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5443 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047619) (Tr.node (405844155844155844155844156) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (628140703517587939698492462) (Tr.node
    (297619047619047619047619047) .nil .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0) (Tr.node
    (375375375375375375375375375) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5444 : Tr ℤ :=
  (Tr.node (0) (Tr.node (763888888888888888888888890) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) (Tr.node (0) branch4856 .nil))) (Tr.node (0)
    (Tr.node (-704887218045112781954887218) (Tr.node (-224014336917562724014336917) .nil .nil)
    (Tr.node (0) branch4834 .nil)) (Tr.node (0) (Tr.node (-478927203065134099616858237) .nil
    .nil) (Tr.node (0) branch4450 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5445 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (359195402298850574712643678) (Tr.node
    (-182215743440233236151603498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0)
    (Tr.node (-612745098039215686274509804) (Tr.node (-305623471882640586797066014) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4452
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5446 : Tr ℤ :=
  (Tr.node (0) (Tr.node (707304526748971193415637861) (Tr.node (-466417910447761194029850747)
    (Tr.node (-210437710437710437710437710) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (284738041002277904328018223) .nil .nil) (Tr.node (0) branch4859 .nil))) (Tr.node (0)
    (Tr.node (-563063063063063063063063063) (Tr.node (277777777777777777777777777) .nil .nil)
    (Tr.node (0) branch5278 .nil)) (Tr.node (0) (Tr.node (435540069686411149825783972) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `158428390367553865652724968`. -/
def branch5447 : Tr ℤ :=
  (Tr.node (158428390367553865652724968) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5448 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-707304526748971193415637861) (Tr.node (448028673835125448028673835)
    (Tr.node (-268817204301075268817204301) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (604838709677419354838709678) (Tr.node (233644859813084112149532710) .nil .nil) (Tr.node (0)
    branch5447 .nil)) (Tr.node (0) (Tr.node (438596491228070175438596491) .nil .nil) (Tr.node (0)
    branch4456 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `146198830409356725146198830`. -/
def branch5449 : Tr ℤ :=
  (Tr.node (146198830409356725146198830) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5450 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1017720306513409961685823755) (Tr.node (-485751295336787564766839378)
    .nil .nil) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil) (Tr.node (0)
    branch4528 .nil))) (Tr.node (0) (Tr.node (-565245478036175710594315246) (Tr.node
    (-324675324675324675324675324) .nil .nil) (Tr.node (0) branch5449 .nil)) (Tr.node (0)
    (Tr.node (-301932367149758454106280193) .nil .nil) (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5451 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3594763869453249662039459799) (Tr.node (-1388551141840615524826051146)
    (Tr.node (-1709242724867724867724867727) branch5245 branch5440) (Tr.node (0) branch5247
    branch5442)) (Tr.node (0) (Tr.node (-980253212396069538926681786) branch4855 branch5443)
    (Tr.node (0) branch5250 branch5444))) (Tr.node (0) (Tr.node (-1577583651417181716681256172)
    (Tr.node (-1146329365079365079365079367) branch5251 branch5445) (Tr.node (0) branch5253
    branch5446)) (Tr.node (0) (Tr.node (0) branch5255 branch5448) (Tr.node (0) branch5256
    branch5450))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5452 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-571895424836601307189542484) (Tr.node (0) (Tr.node
    (-244379276637341153470185728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-325945241199478487614080834) .nil .nil) (Tr.node (0) branch5252 .nil))) (Tr.node (0)
    (Tr.node (-489556135770234986945169713) (Tr.node (209380234505862646566164154) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil .nil) (Tr.node (0) branch4865
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5453 : Tr ℤ :=
  (Tr.node (0) (Tr.node (756766381766381766381766382) (Tr.node (-435034802784222737819025522)
    .nil .nil) (Tr.node (0) (Tr.node (350140056022408963585434173) .nil .nil) (Tr.node (0)
    branch4977 .nil))) (Tr.node (0) (Tr.node (538793103448275862068965517) (Tr.node
    (-306748466257668711656441717) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-277777777777777777777777777) .nil .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-193050193050193050193050193`. -/
def branch5454 : Tr ℤ :=
  (Tr.node (-193050193050193050193050193) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5455 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-801282051282051282051282052) (Tr.node (-347222222222222222222222222)
    (Tr.node (-274423710208562019758507135) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4501 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (306372549019607843137254901) .nil
    .nil) (Tr.node (0) branch5454 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4467 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5456 : Tr ℤ :=
  (Tr.node (0) (Tr.node (578703703703703703703703705) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (314070351758793969849246231) .nil .nil) (Tr.node (0) branch5063 .nil))) (Tr.node (0)
    (Tr.node (548245614035087719298245614) (Tr.node (227686703096539162112932604) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-440917107583774250440917107) .nil .nil) (Tr.node (0) branch4675
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063494`. -/
def branch5457 : Tr ℤ :=
  (Tr.node (-992063492063492063492063494) (Tr.node (-678294573643410852713178295) (Tr.node
    (462962962962962962962962962) (Tr.node (-254323499491353001017293997) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4732 .nil))) (Tr.node (0) (Tr.node
    (545851528384279475982532751) (Tr.node (270562770562770562770562770) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4677
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-194250194250194250194250194`. -/
def branch5458 : Tr ℤ :=
  (Tr.node (-194250194250194250194250194) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5459 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) (Tr.node
    (263713080168776371308016877) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-554499366286438529784537389) (Tr.node (241779497098646034816247582) .nil .nil) (Tr.node (0)
    branch5458 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4474 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5460 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1814286448720018412751193474) (Tr.node (1866405619930056020281584194)
    (Tr.node (-1075129125724363819601914842) branch5452 branch5058) (Tr.node (0) branch5260
    branch5059)) (Tr.node (0) (Tr.node (1704420194003527336860670195) branch5262 branch5453)
    (Tr.node (0) branch4673 branch5455))) (Tr.node (0) (Tr.node (2488998074641871634352837361)
    (Tr.node (1372801372801372801372801376) branch5263 branch5456) (Tr.node (0) branch5457
    branch5065)) (Tr.node (0) (Tr.node (1780030588624338624338624342) branch5266 branch5267)
    (Tr.node (0) branch5069 branch5459))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-191277735271614384085692425`. -/
def branch5461 : Tr ℤ :=
  (Tr.node (-191277735271614384085692425) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5462 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-739247311827956989247311829) (Tr.node (434027777777777777777777778)
    (Tr.node (-270855904658721560130010834) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-244140625000000000000000000) .nil .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-595238095238095238095238095) .nil (Tr.node (0) branch5461 .nil)) (Tr.node (0)
    (Tr.node (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5463 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-670077972709551656920077973) (Tr.node (438596491228070175438596491)
    (Tr.node (221631205673758865248226950) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-366032210834553440702781844) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch4651 .nil)) (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) (Tr.node (0)
    branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `145180023228803716608594657`. -/
def branch5464 : Tr ℤ :=
  (Tr.node (145180023228803716608594657) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5465 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-959429824561403508771929825) (Tr.node (-474683544303797468354430380)
    .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) (Tr.node (0)
    branch4882 .nil))) (Tr.node (0) (Tr.node (637755102040816326530612245) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5464 .nil)) (Tr.node (0)
    (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch4480 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5466 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539683) (Tr.node (411184210526315789473684211)
    (Tr.node (230627306273062730627306273) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5076 .nil))) (Tr.node (0) (Tr.node (609756097560975609756097560) .nil .nil) (Tr.node
    (0) (Tr.node (-444049733570159857904085257) .nil .nil) (Tr.node (0) branch4482 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5467 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-779478458049886621315192745) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4885 .nil))) (Tr.node (0)
    (Tr.node (593354430379746835443037974) (Tr.node (238095238095238095238095238) .nil .nil)
    (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node (429553264604810996563573883) .nil .nil)
    (Tr.node (0) branch4485 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `979662698412698412698412700`. -/
def branch5468 : Tr ℤ :=
  (Tr.node (979662698412698412698412700) (Tr.node (-642437591776798825256975037) (Tr.node
    (-517598343685300207039337474) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) .nil .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-473484848484848484848484848) (Tr.node
    (-288350634371395617070357554) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `142531356898517673888255416`. -/
def branch5469 : Tr ℤ :=
  (Tr.node (142531356898517673888255416) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5470 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-813802083333333333333333334) (Tr.node (0) (Tr.node
    (-187687687687687687687687687) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-370370370370370370370370370) .nil .nil) (Tr.node (0) branch4817 .nil))) (Tr.node (0)
    (Tr.node (-644329896907216494845360825) .nil (Tr.node (0) branch5469 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `170299727520435967302452316`. -/
def branch5471 : Tr ℤ :=
  (Tr.node (170299727520435967302452316) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5472 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-874681933842239185750636133) (Tr.node (-372023809523809523809523810)
    (Tr.node (231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (291375291375291375291375291) .nil .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-324254215304798962386511024) .nil .nil) (Tr.node (0) branch5471
    .nil)) (Tr.node (0) (Tr.node (462962962962962962962962962) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5473 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2374058991606241058576399261) (Tr.node (-1208522498727177089750189170)
    (Tr.node (1374765762786596119929453265) branch5270 branch5071) (Tr.node (0) branch5272
    branch5462)) (Tr.node (0) (Tr.node (0) branch5274 branch5463) (Tr.node (0) branch5276
    branch5465))) (Tr.node (0) (Tr.node (0) (Tr.node (1345899470899470899470899473) branch5075
    branch5466) (Tr.node (0) branch5279 branch5467)) (Tr.node (0) (Tr.node
    (-1285952977682300990571667266) branch5468 branch5470) (Tr.node (0) branch5282 branch5472))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-195771339075959279561472200`. -/
def branch5474 : Tr ℤ :=
  (Tr.node (-195771339075959279561472200) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-916666666666666666666666667`. -/
def branch5475 : Tr ℤ :=
  (Tr.node (-916666666666666666666666667) (Tr.node (616370808678500986193293885) (Tr.node
    (-365497076023391812865497076) (Tr.node (183553597650513950073421439) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0) branch5474
    .nil))) (Tr.node (0) (Tr.node (-492125984251968503937007874) (Tr.node
    (-279955207166853303471444568) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4891
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5476 : Tr ℤ :=
  (Tr.node (0) (Tr.node (685307017543859649122807018) (Tr.node (420875420875420875420875420)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-356633380884450784593437945) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (515109890109890109890109890) (Tr.node (165343915343915343915343915) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (416666666666666666666666666) .nil .nil) (Tr.node (0) branch4694
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-119047619047619047619047619`. -/
def branch5477 : Tr ℤ :=
  (Tr.node (-119047619047619047619047619) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5478 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737847222222222222222222222) (Tr.node (418526785714285714285714286)
    .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch5081 .nil))) (Tr.node (0) (Tr.node
    (612745098039215686274509804) (Tr.node (-313676286072772898368883312) .nil .nil) (Tr.node (0)
    branch5477 .nil)) (Tr.node (0) (Tr.node (-300480769230769230769230769) .nil .nil) (Tr.node
    (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `164907651715039577836411609`. -/
def branch5479 : Tr ℤ :=
  (Tr.node (164907651715039577836411609) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5480 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-662331406551059730250481697) (Tr.node (0) (Tr.node
    (257201646090534979423868312) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5084 .nil))) (Tr.node (0)
    (Tr.node (621890547263681592039800995) (Tr.node (-307503075030750307503075030) .nil .nil)
    (Tr.node (0) branch5479 .nil)) (Tr.node (0) (Tr.node (420875420875420875420875420) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-940527726242011956297670585`. -/
def branch5481 : Tr ℤ :=
  (Tr.node (-940527726242011956297670585) (Tr.node (0) (Tr.node (510204081632653061224489795)
    (Tr.node (192604006163328197226502311) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (336021505376344086021505376) .nil .nil) (Tr.node (0) branch5288 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-263713080168776371308016877) .nil .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-193348801237432327919566898`. -/
def branch5482 : Tr ℤ :=
  (Tr.node (-193348801237432327919566898) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5483 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-812647754137115839243498819) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) (Tr.node (0) branch4895 .nil))) (Tr.node (0)
    (Tr.node (0) .nil (Tr.node (0) branch5482 .nil)) (Tr.node (0) (Tr.node
    (-476190476190476190476190476) .nil .nil) (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-801282051282051282051282051`. -/
def branch5484 : Tr ℤ :=
  (Tr.node (-801282051282051282051282051) (Tr.node (540123456790123456790123457) (Tr.node
    (-499001996007984031936127744) (Tr.node (-246791707798617966436327739) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (247524752475247524752475247) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-434027777777777777777777777) (Tr.node (-282485875706214689265536723) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5485 : Tr ℤ :=
  (Tr.node (0) (Tr.node (731749311294765840220385675) (Tr.node (-429061784897025171624713959)
    (Tr.node (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4730 .nil))) (Tr.node (0)
    (Tr.node (-446428571428571428571428572) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch4701
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5486 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-694444444444444444444444446) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-369276218611521418020679468) .nil .nil) (Tr.node (0) branch5089 .nil))) (Tr.node (0)
    (Tr.node (-639931740614334470989761092) (Tr.node (-219298245614035087719298245) .nil .nil)
    (Tr.node (0) branch4891 .nil)) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil)
    (Tr.node (0) branch4495 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5487 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (400641025641025641025641026) (Tr.node
    (207986688851913477537437603) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-387596899224806201550387596) .nil .nil) (Tr.node (0) branch4900 .nil))) (Tr.node (0)
    (Tr.node (486111111111111111111111112) (Tr.node (295508274231678486997635933) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch4497
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2638567592231250585728832055`. -/
def branch5488 : Tr ℤ :=
  (Tr.node (-2638567592231250585728832055) (Tr.node (3046934746556091981641941306) (Tr.node
    (2063799281452790224720049283) (Tr.node (0) branch5475 branch5476) (Tr.node (0) branch5286
    branch5478)) (Tr.node (0) (Tr.node (-1088514109347442680776014114) branch5083 branch5480)
    (Tr.node (0) branch5481 branch5483))) (Tr.node (0) (Tr.node (-1422428454726942882816437674)
    (Tr.node (-1081442797244684037136867329) branch5484 branch5485) (Tr.node (0) branch5291
    branch5088)) (Tr.node (0) (Tr.node (0) branch5293 branch5486) (Tr.node (0) branch5091
    branch5487))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5489 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-619369369369369369369369371) (Tr.node (405844155844155844155844156)
    (Tr.node (253036437246963562753036437) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) .nil .nil) (Tr.node (0) branch4813 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-303030303030303030303030303) .nil .nil) .nil) (Tr.node (0) .nil
    (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5490 : Tr ℤ :=
  (Tr.node (0) (Tr.node (682043650793650793650793652) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-375939849624060150375939849) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-667259786476868327402135232) (Tr.node (-205592105263157894736842105) .nil .nil) (Tr.node
    (0) branch5223 .nil)) (Tr.node (0) (Tr.node (438596491228070175438596491) .nil .nil) (Tr.node
    (0) branch4501 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `161498708010335917312661498`. -/
def branch5491 : Tr ℤ :=
  (Tr.node (161498708010335917312661498) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5492 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-836374695863746958637469586) (Tr.node (-477099236641221374045801526)
    (Tr.node (-217013888888888888888888888) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-239463601532567049808429118) .nil .nil) (Tr.node (0) branch4907 .nil))) (Tr.node (0)
    (Tr.node (588512241054613935969868173) (Tr.node (297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node (-479846449136276391554702495) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `111607142857142857142857142`. -/
def branch5493 : Tr ℤ :=
  (Tr.node (111607142857142857142857142) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5494 : Tr ℤ :=
  (Tr.node (0) (Tr.node (912800687285223367697594502) (Tr.node (407608695652173913043478261)
    (Tr.node (205254515599343185550082101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-686813186813186813186813187) (Tr.node (307125307125307125307125307) .nil .nil) (Tr.node (0)
    branch5493 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5495 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-711697722567287784679089028) (Tr.node (-449640287769784172661870504)
    (Tr.node (224014336917562724014336917) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5102 .nil))) (Tr.node (0) (Tr.node (434027777777777777777777777) (Tr.node
    (-312109862671660424469413233) .nil .nil) (Tr.node (0) branch5278 .nil)) (Tr.node (0)
    (Tr.node (-458715596330275229357798165) .nil .nil) (Tr.node (0) branch4510 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5496 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1001602564102564102564102565) (Tr.node (0) (Tr.node
    (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (356125356125356125356125356) .nil .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333334) .nil (Tr.node (0) branch4959 .nil)) (Tr.node (0)
    (Tr.node (425170068027210884353741496) .nil .nil) (Tr.node (0) branch4335 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5497 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3792820404901402826150343827) (Tr.node (0) (Tr.node
    (-1005552074631021999443052075) branch5296 branch5489) (Tr.node (0) branch5298 branch5490))
    (Tr.node (0) (Tr.node (-1004161827332559039876113050) branch5299 branch5300) (Tr.node (0)
    branch5301 branch5492))) (Tr.node (0) (Tr.node (-1651760044599353497785536138) (Tr.node
    (-1917989417989417989417989420) branch5303 branch5099) (Tr.node (0) branch5305 branch5494))
    (Tr.node (0) (Tr.node (-1499170907065643907749170910) branch4714 branch5495) (Tr.node (0)
    branch5307 branch5496))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-898692810457516339869281046`. -/
def branch5498 : Tr ℤ :=
  (Tr.node (-898692810457516339869281046) (Tr.node (-570776255707762557077625571) (Tr.node
    (406504065040650406504065040) (Tr.node (-244259892525647288715192965) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4584 .nil))) (Tr.node (0) (Tr.node
    (-422297297297297297297297297) (Tr.node (-279173646007816862088218872) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-390930414386239249413604378) .nil .nil) (Tr.node (0) branch4914
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `158730158730158730158730158`. -/
def branch5499 : Tr ℤ :=
  (Tr.node (158730158730158730158730158) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5500 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (411184210526315789473684211) (Tr.node
    (-269541778975741239892183288) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5108 .nil))) (Tr.node (0)
    (Tr.node (651041666666666666666666666) (Tr.node (297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch5499 .nil)) (Tr.node (0) (Tr.node (440917107583774250440917107) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-131856540084388185654008438`. -/
def branch5501 : Tr ℤ :=
  (Tr.node (-131856540084388185654008438) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5502 : Tr ℤ :=
  (Tr.node (0) (Tr.node (922309027777777777777777779) (Tr.node (-469336670838548185231539424)
    .nil .nil) (Tr.node (0) (Tr.node (-381388253241800152555301296) .nil .nil) (Tr.node (0)
    branch4642 .nil))) (Tr.node (0) (Tr.node (-488281250000000000000000000) (Tr.node
    (295159386068476977567886658) .nil .nil) (Tr.node (0) branch5501 .nil)) (Tr.node (0) (Tr.node
    (-328947368421052631578947368) .nil .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5503 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-624432334241598546775658492) (Tr.node (372023809523809523809523810)
    (Tr.node (218722659667541557305336832) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4959 .nil))) (Tr.node (0) (Tr.node (-496031746031746031746031746) (Tr.node
    (292397660818713450292397660) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-440528634361233480176211453) .nil .nil) (Tr.node (0) branch4724 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-986394557823129251700680273`. -/
def branch5504 : Tr ℤ :=
  (Tr.node (-986394557823129251700680273) (Tr.node (-620039682539682539682539683) (Tr.node
    (-396825396825396825396825396) .nil .nil) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) (Tr.node (0) branch5316 .nil))) (Tr.node (0)
    (Tr.node (-545851528384279475982532751) (Tr.node (267094017094017094017094017) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4413
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5505 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil) (Tr.node (0) branch5114
    .nil))) (Tr.node (0) (Tr.node (-670840787119856887298747764) (Tr.node
    (-196540880503144654088050314) .nil .nil) (Tr.node (0) branch4929 .nil)) (Tr.node (0)
    (Tr.node (-466853408029878618113912231) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `142045454545454545454545454`. -/
def branch5506 : Tr ℤ :=
  (Tr.node (142045454545454545454545454) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5507 : Tr ℤ :=
  (Tr.node (0) (Tr.node (790550595238095238095238096) (Tr.node (-442739079102715466351829988)
    (Tr.node (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch5116 .nil))) (Tr.node (0)
    (Tr.node (-634517766497461928934010152) (Tr.node (-309597523219814241486068111) .nil .nil)
    (Tr.node (0) branch5506 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `183823529411764705882352941`. -/
def branch5508 : Tr ℤ :=
  (Tr.node (183823529411764705882352941) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5509 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-845633456334563345633456335) (Tr.node (398089171974522292993630573)
    (Tr.node (-276701715550636413945766463) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (289351851851851851851851851) .nil .nil) (Tr.node (0) branch4923 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5508 .nil))
    (Tr.node (0) (Tr.node (459558823529411764705882352) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2245508240249814870665649768`. -/
def branch5510 : Tr ℤ :=
  (Tr.node (-2245508240249814870665649768) (Tr.node (-1791892424070592451697015766) (Tr.node (0)
    (Tr.node (1121582892416225749559082894) branch5498 branch5107) (Tr.node (0) branch5310
    branch5500)) (Tr.node (0) (Tr.node (0) branch5313 branch5314) (Tr.node (0) branch5111
    branch5502))) (Tr.node (0) (Tr.node (2308856698248145616566669203) (Tr.node
    (1413690476190476190476190477) branch5315 branch5503) (Tr.node (0) branch5504 branch5505))
    (Tr.node (0) (Tr.node (-1174151095037170986538075148) branch5319 branch5507) (Tr.node (0)
    branch5118 branch5509))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-196001568012544100352802822`. -/
def branch5511 : Tr ℤ :=
  (Tr.node (-196001568012544100352802822) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `848765432098765432098765433`. -/
def branch5512 : Tr ℤ :=
  (Tr.node (848765432098765432098765433) (Tr.node (-612745098039215686274509803) (Tr.node
    (-492610837438423645320197044) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    .nil .nil) (Tr.node (0) branch5511 .nil))) (Tr.node (0) (Tr.node
    (469924812030075187969924812) (Tr.node (-217013888888888888888888888) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5513 : Tr ℤ :=
  (Tr.node (0) (Tr.node (754830917874396135265700483) (Tr.node (-438596491228070175438596491)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0)
    branch4560 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil
    .nil) (Tr.node (0) branch5508 .nil)) (Tr.node (0) (Tr.node (-450045004500450045004500450)
    .nil .nil) (Tr.node (0) branch4524 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1178075396825396825396825399`. -/
def branch5514 : Tr ℤ :=
  (Tr.node (1178075396825396825396825399) (Tr.node (765931372549019607843137255) (Tr.node
    (496031746031746031746031746) (Tr.node (137061403508771929824561403) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil .nil) (Tr.node (0) branch5327
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296384113811499703615886188) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `161186331399097356544165054`. -/
def branch5515 : Tr ℤ :=
  (Tr.node (161186331399097356544165054) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5516 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-821385902031063321385902032) (Tr.node (-434027777777777777777777777)
    (Tr.node (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-700934579439252336448598131) (Tr.node (240384615384615384615384615) .nil .nil) (Tr.node (0)
    branch5515 .nil)) (Tr.node (0) (Tr.node (-372023809523809523809523809) .nil .nil) (Tr.node
    (0) branch4526 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5517 : Tr ℤ :=
  (Tr.node (0) (Tr.node (737847222222222222222222222) (Tr.node (-430539609644087256027554535)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0)
    branch5127 .nil))) (Tr.node (0) (Tr.node (-609756097560975609756097561) (Tr.node
    (292397660818713450292397660) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (332446808510638297872340425) .nil .nil) (Tr.node (0) branch4737 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192381685263562908811081185`. -/
def branch5518 : Tr ℤ :=
  (Tr.node (-192381685263562908811081185) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5519 : Tr ℤ :=
  (Tr.node (0) (Tr.node (716145833333333333333333334) (Tr.node (-464684014869888475836431227)
    (Tr.node (238549618320610687022900763) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4929 .nil))) (Tr.node (0) (Tr.node (679347826086956521739130434) (Tr.node
    (306372549019607843137254901) .nil .nil) (Tr.node (0) branch5518 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-762742282842785355348169420`. -/
def branch5520 : Tr ℤ :=
  (Tr.node (-762742282842785355348169420) (Tr.node (0) (Tr.node (-517063081695966907962771458)
    (Tr.node (188253012048192771084337349) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-338066260987153482082488167) .nil .nil) (Tr.node (0) branch4764 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288184438040345821325648414) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-254065040650406504065040650) .nil .nil) (Tr.node (0) branch4741 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-190041809198023565184340554`. -/
def branch5521 : Tr ℤ :=
  (Tr.node (-190041809198023565184340554) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5522 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-700815494393476044852191642) (Tr.node (-405844155844155844155844155)
    .nil .nil) (Tr.node (0) (Tr.node (355618776671408250355618776) .nil .nil) (Tr.node (0)
    branch5130 .nil))) (Tr.node (0) (Tr.node (534188034188034188034188034) .nil (Tr.node (0)
    branch5521 .nil)) (Tr.node (0) (Tr.node (416666666666666666666666666) .nil .nil) (Tr.node (0)
    branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-887713109935332157554379779`. -/
def branch5523 : Tr ℤ :=
  (Tr.node (-887713109935332157554379779) (Tr.node (675154320987654320987654322) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132 .nil))) (Tr.node (0)
    (Tr.node (578703703703703703703703703) (Tr.node (276854928017718715393133997) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (376506024096385542168674698) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5524 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-483870967741935483870967742) (Tr.node
    (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (372023809523809523809523809) .nil .nil) (Tr.node (0) branch4933 .nil))) (Tr.node (0)
    (Tr.node (522700119474313022700119475) (Tr.node (269687162891046386192017259) .nil .nil)
    (Tr.node (0) branch5338 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5525 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1186549362386682960845640274) (Tr.node
    (1400049603174603174603174605) branch5512 branch5121) (Tr.node (0) branch5323 branch5324))
    (Tr.node (0) (Tr.node (-1126049078635285531837255978) branch5326 branch5513) (Tr.node (0)
    branch5514 branch5516))) (Tr.node (0) (Tr.node (2481360911736059460684115302) (Tr.node
    (1405816956412194507432602673) branch5330 branch5517) (Tr.node (0) branch4740 branch5519))
    (Tr.node (0) (Tr.node (1751476129560011138958507385) branch5520 branch5522) (Tr.node (0)
    branch5523 branch5524))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1054067460317460317460317461`. -/
def branch5526 : Tr ℤ :=
  (Tr.node (1054067460317460317460317461) (Tr.node (-575279421433267587113740960) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-326583932070542129327237099) .nil .nil) (Tr.node (0) branch4914
    .nil))) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-392156862745098039215686274) .nil .nil)
    (Tr.node (0) branch4936 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5527 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-604661389621811785400175903) (Tr.node (517598343685300207039337474)
    (Tr.node (228102189781021897810218978) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (192901234567901234567901234) .nil .nil) (Tr.node (0) branch5135 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (289351851851851851851851851) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-435919790758500435919790758) .nil .nil) (Tr.node (0) branch4744 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-190912562046582665139366170`. -/
def branch5528 : Tr ℤ :=
  (Tr.node (-190912562046582665139366170) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5529 : Tr ℤ :=
  (Tr.node (0) (Tr.node (670077972709551656920077973) (Tr.node (-416666666666666666666666666)
    (Tr.node (-270124257158292814694759589) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-373412994772218073188946975) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (571646341463414634146341464) (Tr.node (234962406015037593984962406) .nil .nil) (Tr.node (0)
    branch5528 .nil)) (Tr.node (0) (Tr.node (384024577572964669738863287) .nil .nil) (Tr.node (0)
    branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5530 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (408496732026143790849673203) (Tr.node
    (-165343915343915343915343915) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-364697301239970824215900802) .nil .nil) (Tr.node (0) branch5139 .nil))) (Tr.node (0)
    (Tr.node (516528925619834710743801653) (Tr.node (-307314074984634296250768285) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil) (Tr.node (0) branch4538
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1197153540903540903540903543`. -/
def branch5531 : Tr ℤ :=
  (Tr.node (1197153540903540903540903543) (Tr.node (-709651257096512570965125710) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (328947368421052631578947368) .nil .nil) (Tr.node (0) branch5338 .nil))) (Tr.node (0)
    (Tr.node (532670454545454545454545454) .nil .nil) (Tr.node (0) (Tr.node
    (-424088210347752332485156912) .nil .nil) (Tr.node (0) branch4749 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `168918918918918918918918918`. -/
def branch5532 : Tr ℤ :=
  (Tr.node (168918918918918918918918918) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5533 : Tr ℤ :=
  (Tr.node (0) (Tr.node (913742690058479532163742690) (Tr.node (411184210526315789473684211)
    (Tr.node (-274876305662451896646509070) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-262605042016806722689075630) .nil .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (694444444444444444444444444) .nil (Tr.node (0) branch5532 .nil)) (Tr.node (0)
    (Tr.node (434027777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `919117647058823529411764708`. -/
def branch5534 : Tr ℤ :=
  (Tr.node (919117647058823529411764708) (Tr.node (0) (Tr.node (414593698175787728026533996)
    (Tr.node (-161082474226804123711340206) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (305250305250305250305250305) .nil .nil) (Tr.node (0) branch5340 .nil))) (Tr.node (0)
    (Tr.node (-502008032128514056224899598) (Tr.node (-282326369282891022021456804) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch4528
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1116071428571428571428571430`. -/
def branch5535 : Tr ℤ :=
  (Tr.node (1116071428571428571428571430) (Tr.node (-683060109289617486338797814) (Tr.node
    (-532481363152289669861554845) .nil .nil) (Tr.node (0) (Tr.node (258264462809917355371900826)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (372023809523809523809523809) (Tr.node
    (-292911540714704159343878148) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-418410041841004184100418410) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-119731800766283524904214559`. -/
def branch5536 : Tr ℤ :=
  (Tr.node (-119731800766283524904214559) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5537 : Tr ℤ :=
  (Tr.node (0) (Tr.node (885416666666666666666666667) (Tr.node (-462392108508014796547472256)
    (Tr.node (204248366013071895424836601) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-675675675675675675675675675) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node
    (0) branch5536 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4542 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5538 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-692346424974823766364551864) (Tr.node (369822485207100591715976331)
    (Tr.node (-267809319764327798607391537) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4817 .nil))) (Tr.node (0) (Tr.node (-578703703703703703703703703) (Tr.node
    (-310366232153941651148355058) .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4545 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-862167408929998858056412015`. -/
def branch5539 : Tr ℤ :=
  (Tr.node (-862167408929998858056412015) (Tr.node (789141414141414141414141414) .nil (Tr.node
    (0) (Tr.node (-352360817477096546863988724) .nil .nil) (Tr.node (0) branch5146 .nil)))
    (Tr.node (0) (Tr.node (-576036866359447004608294931) (Tr.node (280583613916947250280583613)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5540 : Tr ℤ :=
  (Tr.node (0) (Tr.node (779478458049886621315192745) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (370370370370370370370370370) .nil .nil) (Tr.node (0) branch4945 .nil))) (Tr.node (0)
    (Tr.node (-520833333333333333333333333) (Tr.node (242248062015503875968992248) .nil .nil)
    (Tr.node (0) branch4749 .nil)) (Tr.node (0) (Tr.node (-483091787439613526570048309) .nil
    .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4791400257578474784144884061`. -/
def branch5541 : Tr ℤ :=
  (Tr.node (4791400257578474784144884061) (Tr.node (-2325543738968604764762880908) (Tr.node (0)
    (Tr.node (0) branch5526 branch5527) (Tr.node (0) branch5335 branch5529)) (Tr.node (0)
    (Tr.node (-1076552415838130123844409562) branch5337 branch5530) (Tr.node (0) branch5531
    branch5533))) (Tr.node (0) (Tr.node (2328041061495441172231714902) (Tr.node
    (1410934744268077601410934748) branch5534 branch5143) (Tr.node (0) branch5535 branch5537))
    (Tr.node (0) (Tr.node (-1375661375661375661375661376) branch4943 branch5538) (Tr.node (0)
    branch5539 branch5540))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5542 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-632440476190476190476190477) (Tr.node (353107344632768361581920904)
    (Tr.node (-186011904761904761904761904) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-358422939068100358422939068) .nil .nil) (Tr.node (0) branch5149 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (-302846759539672925499697153) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5543 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-746471226927252985884907709) (Tr.node (-457875457875457875457875458)
    (Tr.node (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5151 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch4560 .nil))
    (Tr.node (0) (Tr.node (405844155844155844155844155) .nil .nil) (Tr.node (0) branch4551
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5544 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-676007866273352999016715832) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch5153
    .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095) (Tr.node
    (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (-451671183378500451671183378) .nil .nil) (Tr.node (0) branch4553 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5545 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-645539906103286384976525823) (Tr.node (-432525951557093425605536332)
    (Tr.node (250000000000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (271739130434782608695652173) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-548245614035087719298245614) (Tr.node (267094017094017094017094017) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192678227360308285163776493`. -/
def branch5546 : Tr ℤ :=
  (Tr.node (-192678227360308285163776493) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5547 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4955 .nil))) (Tr.node (0)
    (Tr.node (-685557586837294332723948812) .nil (Tr.node (0) branch5546 .nil)) (Tr.node (0)
    (Tr.node (450450450450450450450450450) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5548 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-828598484848484848484848484) (Tr.node (-449101796407185628742514970)
    .nil .nil) (Tr.node (0) (Tr.node (-371195248700816629547141796) .nil .nil) (Tr.node (0)
    branch4675 .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095) (Tr.node
    (259605399792315680166147455) .nil .nil) (Tr.node (0) branch4966 .nil)) (Tr.node (0) (Tr.node
    (343406593406593406593406593) .nil .nil) (Tr.node (0) branch4558 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5549 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2494294893315489032067613950) (Tr.node (-1415777634817882495901071755)
    (Tr.node (-996808143547273982056590755) branch5345 branch5542) (Tr.node (0) branch5347
    branch5543)) (Tr.node (0) (Tr.node (-2054742614638447971781305118) branch5349 branch5544)
    (Tr.node (0) branch5350 branch4952))) (Tr.node (0) (Tr.node (2530740648615796340420995041)
    (Tr.node (-1157908449575116241782908453) branch5352 branch5545) (Tr.node (0) branch5355
    branch5547)) (Tr.node (0) (Tr.node (2005045164995822890559732666) branch5356 branch5548)
    (Tr.node (0) branch4767 branch4960))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-195541650371529135705905357`. -/
def branch5550 : Tr ℤ :=
  (Tr.node (-195541650371529135705905357) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1021241830065359477124183007`. -/
def branch5551 : Tr ℤ :=
  (Tr.node (1021241830065359477124183007) (Tr.node (0) (Tr.node (452079566003616636528028933)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (271444082519001085776330076) .nil .nil) (Tr.node (0) branch5550 .nil))) (Tr.node (0)
    (Tr.node (446428571428571428571428572) .nil .nil) (Tr.node (0) (Tr.node
    (-274122807017543859649122807) .nil .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `143020594965675057208237986`. -/
def branch5552 : Tr ℤ :=
  (Tr.node (143020594965675057208237986) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5553 : Tr ℤ :=
  (Tr.node (0) (Tr.node (835298742138364779874213837) (Tr.node (-452352231604342581423401689)
    (Tr.node (148809523809523809523809523) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (325520833333333333333333333) .nil .nil) (Tr.node (0) branch5159 .nil))) (Tr.node (0)
    (Tr.node (543478260869565217391304348) (Tr.node (300480769230769230769230769) .nil .nil)
    (Tr.node (0) branch5552 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4564 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5554 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (-435540069686411149825783972)
    (Tr.node (-265251989389920424403183023) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5162 .nil))) (Tr.node (0) (Tr.node (-558035714285714285714285714) (Tr.node
    (-306936771025168815224063842) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4566 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5555 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-804093567251461988304093568) (Tr.node (0) (Tr.node
    (251004016064257028112449799) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) (Tr.node (0) branch4966 .nil))) (Tr.node (0)
    (Tr.node (651041666666666666666666667) (Tr.node (-208333333333333333333333333) .nil .nil)
    (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (394944707740916271721958925) .nil .nil)
    (Tr.node (0) branch4568 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5556 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-427594070695553021664766248) (Tr.node
    (-171703296703296703296703296) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-359971202303815694744420446) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (563063063063063063063063063) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) (Tr.node (0) branch4589
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-191938579654510556621880998`. -/
def branch5557 : Tr ℤ :=
  (Tr.node (-191938579654510556621880998) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5558 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-761351052048726467331118495) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (282805429864253393665158371) .nil .nil) (Tr.node (0) branch4597 .nil))) (Tr.node (0)
    (Tr.node (-578703703703703703703703703) (Tr.node (303030303030303030303030303) .nil .nil)
    (Tr.node (0) branch5557 .nil)) (Tr.node (0) (Tr.node (-467726847521047708138447146) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-189609404626469472885855138`. -/
def branch5559 : Tr ℤ :=
  (Tr.node (-189609404626469472885855138) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5560 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (443262411347517730496453900)
    (Tr.node (257997936016511867905056759) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-368459837877671333824613117) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703704) .nil (Tr.node (0) branch5559 .nil)) (Tr.node (0) (Tr.node
    (434027777777777777777777777) .nil .nil) (Tr.node (0) branch4573 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5561 : Tr ℤ :=
  (Tr.node (0) (Tr.node (983796296296296296296296296) (Tr.node (418526785714285714285714286) .nil
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4973
    .nil))) (Tr.node (0) (Tr.node (-555555555555555555555555556) (Tr.node
    (304878048780487804878048780) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (361271676300578034682080924) .nil .nil) (Tr.node (0) branch4576 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5562 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3054663249238426507976093521) (Tr.node (0) (Tr.node
    (1333380574452003023431594862) branch5551 branch5158) (Tr.node (0) branch5360 branch5553))
    (Tr.node (0) (Tr.node (1553797688666109718741297689) branch5161 branch5554) (Tr.node (0)
    branch5363 branch5555))) (Tr.node (0) (Tr.node (-1506811360612530203173478032) (Tr.node
    (1261780753968253968253968256) branch5365 branch5556) (Tr.node (0) branch5366 branch5558))
    (Tr.node (0) (Tr.node (0) branch5368 branch5560) (Tr.node (0) branch5165 branch5561))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5563 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444446) (Tr.node (537634408602150537634408602)
    (Tr.node (239463601532567049808429118) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5167 .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095) (Tr.node
    (251762336354481369587109768) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-438212094653812445223488168) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5564 : Tr ℤ :=
  (Tr.node (0) (Tr.node (776681286549707602339181287) (Tr.node (-325520833333333333333333333)
    .nil .nil) (Tr.node (0) (Tr.node (-366300366300366300366300366) .nil .nil) (Tr.node (0)
    branch5171 .nil))) (Tr.node (0) (Tr.node (-628140703517587939698492462) (Tr.node
    (269396551724137931034482758) .nil .nil) (Tr.node (0) branch4914 .nil)) (Tr.node (0) (Tr.node
    (337837837837837837837837837) .nil .nil) (Tr.node (0) branch4582 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `179468772433596554199569274`. -/
def branch5565 : Tr ℤ :=
  (Tr.node (179468772433596554199569274) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5566 : Tr ℤ :=
  (Tr.node (0) (Tr.node (911458333333333333333333334) (Tr.node (446428571428571428571428572) .nil
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4979 .nil))) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) (Tr.node (293427230046948356807511737) .nil .nil) (Tr.node (0)
    branch5565 .nil)) (Tr.node (0) (Tr.node (-478468899521531100478468899) .nil .nil) (Tr.node
    (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1048430735930735930735930737`. -/
def branch5567 : Tr ℤ :=
  (Tr.node (1048430735930735930735930737) (Tr.node (686813186813186813186813187) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-338524035206499661475964793) .nil .nil) (Tr.node (0) branch5380
    .nil))) (Tr.node (0) (Tr.node (487012987012987012987012987) .nil .nil) (Tr.node (0) (Tr.node
    (-409500409500409500409500409) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `166223404255319148936170212`. -/
def branch5568 : Tr ℤ :=
  (Tr.node (166223404255319148936170212) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5569 : Tr ℤ :=
  (Tr.node (0) (Tr.node (636574074074074074074074074) (Tr.node (390625000000000000000000000) .nil
    .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0) branch5178
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-311526479750778816199376947) .nil .nil) (Tr.node
    (0) branch5568 .nil)) (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil)
    (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5570 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-878033205619412515964240104) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (339673913043478260869565217) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-564152159896840747904577692) (Tr.node (-223214285714285714285714285) .nil .nil) (Tr.node
    (0) branch5285 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4593 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5571 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2320423427199117101563648949) (Tr.node (-2811180314264195843143211570)
    (Tr.node (-1157831366164699498032831367) branch5371 branch5563) (Tr.node (0) branch5373
    branch5170)) (Tr.node (0) (Tr.node (0) branch5374 branch5564) (Tr.node (0) branch4785
    branch5566))) (Tr.node (0) (Tr.node (-1529873615225158219265879309) (Tr.node
    (1493930905695611577964519145) branch5376 branch5377) (Tr.node (0) branch5379 branch5177))
    (Tr.node (0) (Tr.node (-1304589977358856077391546502) branch5567 branch5569) (Tr.node (0)
    branch5383 branch5570))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `163078930202217873450750163`. -/
def branch5572 : Tr ℤ :=
  (Tr.node (163078930202217873450750163) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1012731481481481481481481483`. -/
def branch5573 : Tr ℤ :=
  (Tr.node (1012731481481481481481481483) (Tr.node (-577557755775577557755775578) (Tr.node
    (462962962962962962962962962) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5572
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (326797385620915032679738562) .nil .nil) (Tr.node (0) branch4987
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5574 : Tr ℤ :=
  (Tr.node (0) (Tr.node (702711640211640211640211641) (Tr.node (-562429696287964004499437570)
    .nil .nil) (Tr.node (0) (Tr.node (-356887937187723054960742326) .nil .nil) (Tr.node (0)
    branch5182 .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778) (Tr.node
    (-301750150875075437537718768) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-284090909090909090909090909) .nil .nil) (Tr.node (0) branch4789 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-191058463889950324799388612`. -/
def branch5575 : Tr ℤ :=
  (Tr.node (-191058463889950324799388612) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5576 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (425170068027210884353741497) (Tr.node
    (-270416441319632233639805300) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch5184
    .nil))) (Tr.node (0) (Tr.node (657894736842105263157894736) .nil (Tr.node (0) branch5575
    .nil)) (Tr.node (0) (Tr.node (-462534690101757631822386679) .nil .nil) (Tr.node (0)
    branch4597 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-188750471876179690449226123`. -/
def branch5577 : Tr ℤ :=
  (Tr.node (-188750471876179690449226123) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5578 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (437062937062937062937062937)
    (Tr.node (-265816055289739500265816055) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch5120 .nil))) (Tr.node (0)
    (Tr.node (-623960066555740432612312812) .nil (Tr.node (0) branch5577 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4599 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1114738009899300221880867044`. -/
def branch5579 : Tr ℤ :=
  (Tr.node (1114738009899300221880867044) (Tr.node (662878787878787878787878788) (Tr.node
    (473484848484848484848484848) (Tr.node (-257069408740359897172236503) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-217013888888888888888888888) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (563063063063063063063063063) (Tr.node (270562770562770562770562770) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (392464678178963893249607535) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `145011600928074245939675174`. -/
def branch5580 : Tr ℤ :=
  (Tr.node (145011600928074245939675174) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5581 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-819830246913580246913580248) (Tr.node (393081761006289308176100629)
    (Tr.node (-179597701149425287356321839) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-383141762452107279693486590) .nil .nil) (Tr.node (0) branch4990 .nil))) (Tr.node (0)
    (Tr.node (657894736842105263157894737) (Tr.node (-320307495195387572069186418) .nil .nil)
    (Tr.node (0) branch5580 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4601 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1030815972222222222222222223`. -/
def branch5582 : Tr ℤ :=
  (Tr.node (-1030815972222222222222222223) (Tr.node (-596455351056578050443081119) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5338 .nil))) (Tr.node (0) (Tr.node
    (-503355704697986577181208054) .nil .nil) (Tr.node (0) (Tr.node (347222222222222222222222222)
    .nil .nil) (Tr.node (0) branch4992 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5583 : Tr ℤ :=
  (Tr.node (0) (Tr.node (701121794871794871794871795) (Tr.node (357142857142857142857142857)
    (Tr.node (-263574064312071692145492883) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5190 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (286368843069873997709049255) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (424448217317487266553480475) .nil .nil) (Tr.node (0) branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5584 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604940) (Tr.node (0) (Tr.node
    (227066303360581289736603088) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (237642585551330798479087452) .nil .nil) (Tr.node (0)
    branch4732 .nil)) (Tr.node (0) (Tr.node (-469483568075117370892018779) .nil .nil) (Tr.node
    (0) branch4604 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-755152807391613361762615496`. -/
def branch5585 : Tr ℤ :=
  (Tr.node (-755152807391613361762615496) (Tr.node (578703703703703703703703704) (Tr.node
    (476190476190476190476190476) (Tr.node (208855472013366750208855472) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5389 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (274122807017543859649122807) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (390625000000000000000000000) .nil .nil) (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1438492063492063492063492066`. -/
def branch5586 : Tr ℤ :=
  (Tr.node (-1438492063492063492063492066) (Tr.node (791139240506329113924050633) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-352858151023288637967537050) .nil .nil) (Tr.node (0) branch5192 .nil))) (Tr.node (0)
    (Tr.node (-577812018489984591679506933) (Tr.node (-186011904761904761904761904) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) (Tr.node (0) branch4798
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5587 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-482625482625482625482625483) (Tr.node
    (256937307297019527235354573) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (290697674418604651162790697) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (598659003831417624521072797) (Tr.node (-323624595469255663430420711) .nil .nil) (Tr.node (0)
    branch5275 .nil)) (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3301886668523145793078805008`. -/
def branch5588 : Tr ℤ :=
  (Tr.node (-3301886668523145793078805008) (Tr.node (0) (Tr.node (-1327664589437442623038190908)
    (Tr.node (-1119555949101403646858192316) branch5573 branch5574) (Tr.node (0) branch4791
    branch5576)) (Tr.node (0) (Tr.node (1554232804232804232804232807) branch5186 branch5578)
    (Tr.node (0) branch5579 branch5581))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1510830026455026455026455028) branch5582 branch5583) (Tr.node (0) branch5388 branch5584))
    (Tr.node (0) (Tr.node (1910273368606701940035273372) branch5585 branch4607) (Tr.node (0)
    branch5586 branch5587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `704887218045112781954887218`. -/
def branch5589 : Tr ℤ :=
  (Tr.node (704887218045112781954887218) (Tr.node (627510040160642570281124498) (Tr.node
    (-495540138751238850346878097) (Tr.node (-153186274509803921568627450) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-328731097961867192636423405) .nil .nil) (Tr.node (0) branch5392
    .nil))) (Tr.node (0) (Tr.node (-355113636363636363636363636) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4609
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5590 : Tr ℤ :=
  (Tr.node (0) (Tr.node (561683006535947712418300655) (Tr.node (425170068027210884353741496)
    (Tr.node (242954324586977648202137998) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (298685782556750298685782556) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-600000000000000000000000000) (Tr.node (-197784810126582278481012658) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-439753737906772207563764291) .nil .nil) (Tr.node (0) branch4801
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-975248856604788808178638689`. -/
def branch5591 : Tr ℤ :=
  (Tr.node (-975248856604788808178638689) (Tr.node (718390804597701149425287357) (Tr.node
    (-529100529100529100529100529) (Tr.node (244140625000000000000000000) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) .nil
    (Tr.node (0) .nil (Tr.node (0) branch4803 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5592 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (434027777777777777777777778)
    .nil .nil) (Tr.node (0) (Tr.node (-376222723852520692249811888) .nil .nil) (Tr.node (0)
    branch5195 .nil))) (Tr.node (0) (Tr.node (625000000000000000000000000) (Tr.node
    (-315457413249211356466876971) .nil .nil) (Tr.node (0) branch5020 .nil)) (Tr.node (0)
    (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-189322226429382809541840212`. -/
def branch5593 : Tr ℤ :=
  (Tr.node (-189322226429382809541840212) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5594 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-680019782393669634025717113) (Tr.node (-441696113074204946996466431)
    (Tr.node (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (275330396475770925110132158) .nil .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0)
    (Tr.node (-520833333333333333333333333) (Tr.node (298685782556750298685782556) .nil .nil)
    (Tr.node (0) branch5593 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-194024058983313930927435001`. -/
def branch5595 : Tr ℤ :=
  (Tr.node (-194024058983313930927435001) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5596 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969698) (Tr.node (477099236641221374045801526)
    (Tr.node (-276395798783858485351022664) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-385505011565150346954510408) .nil .nil) (Tr.node (0) branch4764 .nil))) (Tr.node (0)
    (Tr.node (479714912280701754385964913) .nil (Tr.node (0) branch5595 .nil)) (Tr.node (0)
    (Tr.node (-480307396733909702209414024) .nil .nil) (Tr.node (0) branch4611 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5597 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-759548611111111111111111111) (Tr.node (-334821428571428571428571429)
    (Tr.node (198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-363108206245461147421931735) .nil .nil) (Tr.node (0) branch5199 .nil))) (Tr.node (0)
    (Tr.node (-615763546798029556650246306) (Tr.node (254841997961264016309887869) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4613 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-149342891278375149342891278`. -/
def branch5598 : Tr ℤ :=
  (Tr.node (-149342891278375149342891278) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5599 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-792964244521337946943483276) (Tr.node (-468164794007490636704119850)
    (Tr.node (264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5003 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-318674314850223072020395156) .nil
    .nil) (Tr.node (0) branch5598 .nil)) (Tr.node (0) (Tr.node (-473036896877956480605487228)
    .nil .nil) (Tr.node (0) branch4616 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5600 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-713914849428868120456905506) (Tr.node (0) (Tr.node
    (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-371747211895910780669144981) .nil .nil) (Tr.node (0) branch5202 .nil))) (Tr.node (0)
    (Tr.node (-649913344887348353552859618) (Tr.node (-212585034013605442176870748) .nil .nil)
    (Tr.node (0) branch5395 .nil)) (Tr.node (0) (Tr.node (400641025641025641025641025) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5601 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3886234236400434469530199512) (Tr.node (-1284600002376586694524395924)
    (Tr.node (0) branch5589 branch5590) (Tr.node (0) branch5591 branch5592)) (Tr.node (0)
    (Tr.node (1563016699735449735449735453) branch5001 branch5594) (Tr.node (0) branch5198
    branch5596))) (Tr.node (0) (Tr.node (2732836251479277450277055557) (Tr.node
    (-1181782850597283586974308626) branch5396 branch5597) (Tr.node (0) branch5398 branch5599))
    (Tr.node (0) (Tr.node (1775419846965899597478544851) branch5400 branch5600) (Tr.node (0)
    branch5204 branch5005))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5953772957738587559582081039`. -/
def branch5602 : Tr ℤ :=
  (Tr.node (5953772957738587559582081039) (Tr.node (-5826613184287431903939860741) (Tr.node
    (-4596845773449705662365751812) (Tr.node (5583550536863446157507201389) branch5413
    branch5429) (Tr.node (0) branch5439 branch5451)) (Tr.node (0) (Tr.node
    (-3547339499882300818451689873) branch5460 branch5473) (Tr.node (0) branch5488 branch5497)))
    (Tr.node (0) (Tr.node (-5188399335393939815540901714) (Tr.node
    (-3603741314464236037701044554) branch5510 branch5525) (Tr.node (0) branch5541 branch5549))
    (Tr.node (0) (Tr.node (0) branch5562 branch5571) (Tr.node (0) branch5588 branch5601))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5603 : Tr ℤ :=
  (Tr.node (0) (Tr.node (545634920634920634920634922) (Tr.node (0) (Tr.node
    (238095238095238095238095238) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (295508274231678486997635933) .nil .nil) (Tr.node (0) branch5008 .nil))) (Tr.node (0)
    (Tr.node (-585937500000000000000000000) (Tr.node (225225225225225225225225225) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4621 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5604 : Tr ℤ :=
  (Tr.node (0) (Tr.node (603070175438596491228070176) (Tr.node (395569620253164556962025317) .nil
    .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch5013
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) (Tr.node
    (0) branch4560 .nil)) (Tr.node (0) (Tr.node (-446428571428571428571428571) .nil .nil)
    (Tr.node (0) branch4408 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1036155202821869488536155204`. -/
def branch5605 : Tr ℤ :=
  (Tr.node (1036155202821869488536155204) (Tr.node (749400479616306954436450840) (Tr.node
    (-385802469135802469135802469) (Tr.node (192012288786482334869431643) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch5212
    .nil))) (Tr.node (0) (Tr.node (520833333333333333333333333) (Tr.node
    (-294811320754716981132075471) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4626
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5606 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (239463601532567049808429118) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (366568914956011730205278592) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-536151960784313725490196079) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4703 .nil)) (Tr.node (0) (Tr.node (-473484848484848484848484848) .nil .nil) (Tr.node
    (0) branch4411 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-129399585921325051759834368`. -/
def branch5607 : Tr ℤ :=
  (Tr.node (-129399585921325051759834368) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5608 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-426136363636363636363636364) .nil .nil) (Tr.node (0) .nil
    (Tr.node (0) branch5016 .nil))) (Tr.node (0) (Tr.node (568181818181818181818181818) (Tr.node
    (252525252525252525252525252) .nil .nil) (Tr.node (0) branch5607 .nil)) (Tr.node (0) (Tr.node
    (329815303430079155672823218) .nil .nil) (Tr.node (0) branch4497 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5609 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-675154320987654320987654322) (Tr.node (-365497076023391812865497076)
    (Tr.node (211505922165820642978003384) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-190548780487804878048780487) .nil .nil) (Tr.node (0) branch4415 .nil)) (Tr.node (0)
    (Tr.node (-416666666666666666666666666) .nil .nil) (Tr.node (0) branch4629 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `933012093726379440665154952`. -/
def branch5610 : Tr ℤ :=
  (Tr.node (933012093726379440665154952) (Tr.node (0) (Tr.node (-512295081967213114754098360)
    (Tr.node (-177556818181818181818181818) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5216 .nil))) (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node
    (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (304136253041362530413625304) .nil .nil) (Tr.node (0) branch4820 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-184911242603550295857988165`. -/
def branch5611 : Tr ℤ :=
  (Tr.node (-184911242603550295857988165) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1085364701436130007558578988`. -/
def branch5612 : Tr ℤ :=
  (Tr.node (1085364701436130007558578988) (Tr.node (675154320987654320987654322) (Tr.node
    (-411184210526315789473684211) .nil .nil) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) .nil .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (-520833333333333333333333333) (Tr.node (-297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch5611 .nil)) (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2412500952493053700101305507`. -/
def branch5613 : Tr ℤ :=
  (Tr.node (-2412500952493053700101305507) (Tr.node (0) (Tr.node (-1182451274967722336143388777)
    (Tr.node (-1551477072310405643738977074) branch5403 branch5603) (Tr.node (0) branch5207
    branch5208)) (Tr.node (0) (Tr.node (-1194093088624338624338624342) branch5210 branch5604)
    (Tr.node (0) branch5605 branch5606))) (Tr.node (0) (Tr.node (2333812224163101356083812228)
    (Tr.node (-1023508361678004535147392292) branch5406 branch5608) (Tr.node (0) branch5609
    branch5408)) (Tr.node (0) (Tr.node (1582249412110523221634332750) branch5610 branch5410)
    (Tr.node (0) branch5612 branch5412))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5614 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-609485815602836879432624115) (Tr.node (0) (Tr.node
    (-261506276150627615062761506) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch5025
    .nil))) (Tr.node (0) (Tr.node (592417061611374407582938388) (Tr.node
    (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch5275 .nil)) (Tr.node (0)
    (Tr.node (-437062937062937062937062937) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-824922360248447204968944103`. -/
def branch5615 : Tr ℤ :=
  (Tr.node (-824922360248447204968944103) (Tr.node (708616780045351473922902495) (Tr.node
    (478927203065134099616858237) .nil .nil) (Tr.node (0) (Tr.node (-341530054644808743169398907)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (274725274725274725274725274) .nil .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node
    (217013888888888888888888888) .nil .nil) (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1220627139744786803610333025`. -/
def branch5616 : Tr ℤ :=
  (Tr.node (1220627139744786803610333025) (Tr.node (762195121951219512195121951) (Tr.node
    (407166123778501628664495114) .nil .nil) (Tr.node (0) (Tr.node (304878048780487804878048780)
    .nil .nil) (Tr.node (0) branch5221 .nil))) (Tr.node (0) (Tr.node
    (-564759036144578313253012048) .nil (Tr.node (0) branch4867 .nil)) (Tr.node (0) (Tr.node
    (-425170068027210884353741496) .nil .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5617 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-636574074074074074074074074) (Tr.node (-372023809523809523809523809)
    (Tr.node (248015873015873015873015873) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-361271676300578034682080924) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-608766233766233766233766234) (Tr.node (228519195612431444241316270) .nil .nil) (Tr.node (0)
    branch4968 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node
    (0) branch4638 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1152544351073762838468720824`. -/
def branch5618 : Tr ℤ :=
  (Tr.node (1152544351073762838468720824) (Tr.node (0) (Tr.node (-534188034188034188034188034)
    (Tr.node (-255102040816326530612244897) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) .nil .nil) (Tr.node (0) branch5226 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-293427230046948356807511737) .nil .nil) (Tr.node (0) branch5221
    .nil)) (Tr.node (0) (Tr.node (-419463087248322147651006711) .nil .nil) (Tr.node (0)
    branch4640 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-881185807656395891690009340`. -/
def branch5619 : Tr ℤ :=
  (Tr.node (-881185807656395891690009340) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (-161498708010335917312661498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (333333333333333333333333333) .nil .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-411184210526315789473684211) (Tr.node (-299043062200956937799043062) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) (Tr.node (0) branch4644
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5620 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1868079809164787829428558386) (Tr.node (1942296555783397888661046557)
    (Tr.node (-955274470899470899470899473) branch5219 branch5614) (Tr.node (0) branch5615
    branch5416)) (Tr.node (0) (Tr.node (0) branch5220 branch5418) (Tr.node (0) branch5616
    branch5421))) (Tr.node (0) (Tr.node (-1588744205194382463932049474) (Tr.node (0) branch5224
    branch5617) (Tr.node (0) branch5618 branch5423)) (Tr.node (0) (Tr.node
    (1868821358952937900306321360) branch5424 branch5426) (Tr.node (0) branch5619 branch5428))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `139664804469273743016759776`. -/
def branch5621 : Tr ℤ :=
  (Tr.node (139664804469273743016759776) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5622 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-614872685185185185185185186) (Tr.node (-420403587443946188340807175)
    (Tr.node (195618153364632237871674491) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (310945273631840796019900497) .nil .nil) (Tr.node (0) branch5037 .nil))) (Tr.node (0)
    (Tr.node (558035714285714285714285715) (Tr.node (-301204819277108433734939759) .nil .nil)
    (Tr.node (0) branch5621 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5623 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-656906906906906906906906908) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) (Tr.node (0) branch5020 .nil))) (Tr.node (0)
    (Tr.node (-535714285714285714285714286) .nil (Tr.node (0) branch5501 .nil)) (Tr.node (0)
    (Tr.node (-412541254125412541254125412) .nil .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-188536953242835595776772247`. -/
def branch5624 : Tr ℤ :=
  (Tr.node (-188536953242835595776772247) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5625 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047620) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (336927223719676549865229110) .nil .nil) (Tr.node (0) branch5041 .nil))) (Tr.node (0)
    (Tr.node (578703703703703703703703704) (Tr.node (162760416666666666666666666) .nil .nil)
    (Tr.node (0) branch5624 .nil)) (Tr.node (0) (Tr.node (425170068027210884353741496) .nil .nil)
    (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-184094256259204712812960235`. -/
def branch5626 : Tr ℤ :=
  (Tr.node (-184094256259204712812960235) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-928469678469678469678469680`. -/
def branch5627 : Tr ℤ :=
  (Tr.node (-928469678469678469678469680) (Tr.node (-707928802588996763754045308) (Tr.node
    (-541125541125541125541125541) (Tr.node (-198412698412698412698412698) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5234 .nil))) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (277777777777777777777777777) .nil .nil) (Tr.node (0)
    branch5626 .nil)) (Tr.node (0) (Tr.node (369822485207100591715976331) .nil .nil) (Tr.node (0)
    branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5628 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (448564593301435406698564593) (Tr.node
    (205930807248764415156507413) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318066157760814249363867684) .nil .nil) (Tr.node (0) branch4840 .nil))) (Tr.node (0)
    (Tr.node (496031746031746031746031747) (Tr.node (308641975308641975308641975) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil) (Tr.node (0) branch4438
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5629 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-629578754578754578754578756) (Tr.node (400641025641025641025641026)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4528 .nil))) (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node
    (287356321839080459770114942) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node (0) (Tr.node
    (422297297297297297297297297) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-185185185185185185185185185`. -/
def branch5630 : Tr ℤ :=
  (Tr.node (-185185185185185185185185185) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5631 : Tr ℤ :=
  (Tr.node (0) (Tr.node (639619883040935672514619883) (Tr.node (0) (Tr.node
    (-258799171842650103519668737) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-575153374233128834355828221) (Tr.node (223613595706618962432915921) .nil .nil) (Tr.node (0)
    branch5630 .nil)) (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2866878232198093777998953566`. -/
def branch5632 : Tr ℤ :=
  (Tr.node (-2866878232198093777998953566) (Tr.node (3054508333326982674101261214) (Tr.node
    (1943236009847851953115111012) (Tr.node (1401289682539682539682539683) branch5430 branch5622)
    (Tr.node (0) branch5623 branch5233)) (Tr.node (0) (Tr.node (1504096262160778289810547879)
    branch5040 branch5625) (Tr.node (0) branch5627 branch5628))) (Tr.node (0) (Tr.node
    (2206844098203039912151400557) (Tr.node (1341916185666185666185666189) branch5432 branch5629)
    (Tr.node (0) branch5240 branch5434)) (Tr.node (0) (Tr.node (-1357560568086883876357560568)
    branch5435 branch5437) (Tr.node (0) branch5631 branch5438))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-768442622950819672131147542`. -/
def branch5633 : Tr ℤ :=
  (Tr.node (-768442622950819672131147542) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (299760191846522781774580335) .nil .nil) (Tr.node (0) branch5244 .nil))) (Tr.node (0)
    (Tr.node (-496031746031746031746031746) (Tr.node (-280898876404494382022471910) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4851 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-186846038863976083707025411`. -/
def branch5634 : Tr ℤ :=
  (Tr.node (-186846038863976083707025411) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5635 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-616039426523297491039426524) (Tr.node (-390625000000000000000000000)
    (Tr.node (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-358166189111747851002865329) .nil .nil) (Tr.node (0) branch5048 .nil))) (Tr.node (0)
    (Tr.node (496031746031746031746031746) .nil (Tr.node (0) branch5634 .nil)) (Tr.node (0)
    (Tr.node (420875420875420875420875420) .nil .nil) (Tr.node (0) branch4657 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-182481751824817518248175182`. -/
def branch5636 : Tr ℤ :=
  (Tr.node (-182481751824817518248175182) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-958994708994708994708994710`. -/
def branch5637 : Tr ℤ :=
  (Tr.node (-958994708994708994708994710) (Tr.node (612745098039215686274509805) (Tr.node
    (438596491228070175438596491) (Tr.node (-253549695740365111561866125) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-223214285714285714285714285) .nil .nil) (Tr.node (0) branch5246
    .nil))) (Tr.node (0) (Tr.node (541125541125541125541125541) (Tr.node
    (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5636 .nil)) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1151895943562610229276895945`. -/
def branch5638 : Tr ℤ :=
  (Tr.node (1151895943562610229276895945) (Tr.node (771604938271604938271604938) (Tr.node
    (-409388646288209606986899564) .nil .nil) (Tr.node (0) (Tr.node (291375291375291375291375291)
    .nil .nil) (Tr.node (0) branch5249 .nil))) (Tr.node (0) (Tr.node
    (-568181818181818181818181818) (Tr.node (-234962406015037593984962406) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4662
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5639 : Tr ℤ :=
  (Tr.node (0) (Tr.node (763888888888888888888888890) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) (Tr.node (0) branch4856 .nil))) (Tr.node (0)
    (Tr.node (-548245614035087719298245614) (Tr.node (-224014336917562724014336917) .nil .nil)
    (Tr.node (0) branch4834 .nil)) (Tr.node (0) (Tr.node (-478927203065134099616858237) .nil
    .nil) (Tr.node (0) branch4450 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `170068027210884353741496598`. -/
def branch5640 : Tr ℤ :=
  (Tr.node (170068027210884353741496598) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1258116883116883116883116884`. -/
def branch5641 : Tr ℤ :=
  (Tr.node (1258116883116883116883116884) (Tr.node (-694444444444444444444444445) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-346260387811634349030470914) .nil .nil) (Tr.node (0) branch5252 .nil))) (Tr.node (0)
    (Tr.node (483247422680412371134020618) (Tr.node (-200320512820512820512820512) .nil .nil)
    (Tr.node (0) branch5640 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4664 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `162337662337662337662337662`. -/
def branch5642 : Tr ℤ :=
  (Tr.node (162337662337662337662337662) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-907888407888407888407888410`. -/
def branch5643 : Tr ℤ :=
  (Tr.node (-907888407888407888407888410) (Tr.node (0) (Tr.node (363372093023255813953488372)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) .nil .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5642
    .nil)) (Tr.node (0) (Tr.node (-432525951557093425605536332) .nil .nil) (Tr.node (0)
    branch4668 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5644 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3337813263123761344973502983) (Tr.node (-1210488463777937462147988468)
    (Tr.node (-1600735780423280423280423283) branch5633 branch5635) (Tr.node (0) branch5637
    branch5442)) (Tr.node (0) (Tr.node (-980253212396069538926681786) branch4855 branch5443)
    (Tr.node (0) branch5638 branch5639))) (Tr.node (0) (Tr.node (-1722259577343107642607182097)
    (Tr.node (-1146329365079365079365079367) branch5251 branch5445) (Tr.node (0) branch5641
    branch5446)) (Tr.node (0) (Tr.node (0) branch5255 branch5448) (Tr.node (0) branch5643
    branch5450))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5645 : Tr ℤ :=
  (Tr.node (0) (Tr.node (662878787878787878787878788) (Tr.node (-419463087248322147651006711)
    (Tr.node (-198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (266524520255863539445628997) .nil .nil) (Tr.node (0) branch5025 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-300842358604091456077015643) .nil .nil) (Tr.node (0) branch5223
    .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-134408602150537634408602150`. -/
def branch5646 : Tr ℤ :=
  (Tr.node (-134408602150537634408602150) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5647 : Tr ℤ :=
  (Tr.node (0) (Tr.node (756766381766381766381766382) (Tr.node (-435034802784222737819025522)
    .nil .nil) (Tr.node (0) (Tr.node (350140056022408963585434173) .nil .nil) (Tr.node (0)
    branch4977 .nil))) (Tr.node (0) (Tr.node (538793103448275862068965517) (Tr.node
    (-306748466257668711656441717) .nil .nil) (Tr.node (0) branch5646 .nil)) (Tr.node (0)
    (Tr.node (-277777777777777777777777777) .nil .nil) (Tr.node (0) branch4464 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `153186274509803921568627450`. -/
def branch5648 : Tr ℤ :=
  (Tr.node (153186274509803921568627450) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5649 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-704508856682769726247987117) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (515109890109890109890109890) (Tr.node (221238938053097345132743362) .nil .nil) (Tr.node (0)
    branch5648 .nil)) (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) (Tr.node (0)
    branch4672 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5650 : Tr ℤ :=
  (Tr.node (0) (Tr.node (578703703703703703703703705) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (314070351758793969849246231) .nil .nil) (Tr.node (0) branch5063 .nil))) (Tr.node (0)
    (Tr.node (548245614035087719298245614) (Tr.node (227686703096539162112932604) .nil .nil)
    (Tr.node (0) branch4510 .nil)) (Tr.node (0) (Tr.node (-440917107583774250440917107) .nil
    .nil) (Tr.node (0) branch4675 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063494`. -/
def branch5651 : Tr ℤ :=
  (Tr.node (-992063492063492063492063494) (Tr.node (-678294573643410852713178295) (Tr.node
    (462962962962962962962962962) (Tr.node (-254323499491353001017293997) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4732 .nil))) (Tr.node (0) (Tr.node
    (545851528384279475982532751) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0)
    branch4677 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1002846790890269151138716358`. -/
def branch5652 : Tr ℤ :=
  (Tr.node (1002846790890269151138716358) (Tr.node (578703703703703703703703704) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-336473755047106325706594885) .nil .nil) (Tr.node (0) branch5265
    .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) .nil .nil) (Tr.node (0) (Tr.node
    (-406504065040650406504065040) .nil .nil) (Tr.node (0) branch4874 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `138734739178690344062153163`. -/
def branch5653 : Tr ℤ :=
  (Tr.node (138734739178690344062153163) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-843952604515984797674938522`. -/
def branch5654 : Tr ℤ :=
  (Tr.node (-843952604515984797674938522) (Tr.node (-771604938271604938271604938) (Tr.node
    (385802469135802469135802469) (Tr.node (193798449612403100775193798) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-351617440225035161744022503) .nil .nil) (Tr.node (0) branch5068
    .nil))) (Tr.node (0) (Tr.node (-573394495412844036697247706) (Tr.node
    (-224014336917562724014336917) .nil .nil) (Tr.node (0) branch5653 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5655 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2093304305862875555608336330) (Tr.node (1866405619930056020281584194)
    (Tr.node (-1075129125724363819601914842) branch5452 branch5645) (Tr.node (0) branch5260
    branch5059)) (Tr.node (0) (Tr.node (1550099206349206349206349208) branch5262 branch5647)
    (Tr.node (0) branch5649 branch5455))) (Tr.node (0) (Tr.node (2340188550832347824829027838)
    (Tr.node (1372801372801372801372801376) branch5263 branch5650) (Tr.node (0) branch5651
    branch5065)) (Tr.node (0) (Tr.node (1780030588624338624338624342) branch5652 branch5267)
    (Tr.node (0) branch5654 branch5459))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-762195121951219512195121954`. -/
def branch5656 : Tr ℤ :=
  (Tr.node (-762195121951219512195121954) (Tr.node (540123456790123456790123457) (Tr.node
    (-493096646942800788954635108) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch5269 .nil)))
    (Tr.node (0) (Tr.node (-408496732026143790849673202) (Tr.node (245098039215686274509803921)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-393700787401574803149606299) .nil .nil) (Tr.node (0)
    branch4878 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5657 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (-183823529411764705882352941) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-270562770562770562770562770) .nil .nil) (Tr.node (0) branch4501 .nil))) (Tr.node (0)
    (Tr.node (-595238095238095238095238095) (Tr.node (-302297460701330108827085852) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (328083989501312335958005249) .nil .nil) (Tr.node (0) branch4682
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-182348650619985412107950401`. -/
def branch5658 : Tr ℤ :=
  (Tr.node (-182348650619985412107950401) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5659 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil) (Tr.node (0) branch5271
    .nil))) (Tr.node (0) (Tr.node (506756756756756756756756757) (Tr.node
    (-181159420289855072463768115) .nil .nil) (Tr.node (0) branch5658 .nil)) (Tr.node (0)
    (Tr.node (-414593698175787728026533996) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-184501845018450184501845018`. -/
def branch5660 : Tr ℤ :=
  (Tr.node (-184501845018450184501845018) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1074735449735449735449735450`. -/
def branch5661 : Tr ℤ :=
  (Tr.node (1074735449735449735449735450) (Tr.node (-718390804597701149425287357) (Tr.node
    (452898550724637681159420289) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) .nil .nil) (Tr.node (0) branch5275
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) .nil .nil) (Tr.node
    (0) branch5660 .nil)) (Tr.node (0) (Tr.node (-425894378194207836456558773) .nil .nil)
    (Tr.node (0) branch4686 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5662 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-959429824561403508771929825) (Tr.node (-474683544303797468354430380)
    .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) (Tr.node (0)
    branch4882 .nil))) (Tr.node (0) (Tr.node (496031746031746031746031747) (Tr.node
    (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5464 .nil)) (Tr.node (0)
    (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch4480 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-187828700225394440270473328`. -/
def branch5663 : Tr ℤ :=
  (Tr.node (-187828700225394440270473328) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5664 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-620039682539682539682539683) (Tr.node (411184210526315789473684211)
    (Tr.node (230627306273062730627306273) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5076 .nil))) (Tr.node (0) (Tr.node (609756097560975609756097560) .nil (Tr.node (0)
    branch5663 .nil)) (Tr.node (0) (Tr.node (-444049733570159857904085257) .nil .nil) (Tr.node
    (0) branch4482 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1039873780837636259323006312`. -/
def branch5665 : Tr ℤ :=
  (Tr.node (-1039873780837636259323006312) (Tr.node (738770685579196217494089835) (Tr.node
    (-535331905781584582441113490) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch5278 .nil)))
    (Tr.node (0) (Tr.node (459558823529411764705882353) (Tr.node (283446712018140589569160997)
    .nil .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node
    (-288018433179723502304147465) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5666 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-779478458049886621315192745) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4885 .nil))) (Tr.node (0)
    (Tr.node (461497890295358649789029536) (Tr.node (238095238095238095238095238) .nil .nil)
    (Tr.node (0) branch4955 .nil)) (Tr.node (0) (Tr.node (429553264604810996563573883) .nil .nil)
    (Tr.node (0) branch4485 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-185597624350408314773570898`. -/
def branch5667 : Tr ℤ :=
  (Tr.node (-185597624350408314773570898) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1244488536155202821869488539`. -/
def branch5668 : Tr ℤ :=
  (Tr.node (1244488536155202821869488539) (Tr.node (545634920634920634920634922) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-580495356037151702786377709) .nil (Tr.node (0) branch5667 .nil)) (Tr.node (0) (Tr.node
    (359195402298850574712643678) .nil .nil) (Tr.node (0) branch4691 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5669 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2196502173424422876758217443) (Tr.node (-1337123321772444579462123326)
    (Tr.node (1230089836860670194003527340) branch5656 branch5657) (Tr.node (0) branch5659
    branch5462)) (Tr.node (0) (Tr.node (0) branch5274 branch5463) (Tr.node (0) branch5661
    branch5662))) (Tr.node (0) (Tr.node (0) (Tr.node (1345899470899470899470899473) branch5075
    branch5664) (Tr.node (0) branch5665 branch5666)) (Tr.node (0) (Tr.node
    (-1413503998090464255877789714) branch5468 branch5470) (Tr.node (0) branch5668 branch5472))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-750000000000000000000000001`. -/
def branch5670 : Tr ℤ :=
  (Tr.node (-750000000000000000000000001) (Tr.node (616370808678500986193293885) (Tr.node
    (-365497076023391812865497076) (Tr.node (183553597650513950073421439) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0) branch5474
    .nil))) (Tr.node (0) (Tr.node (-492125984251968503937007874) (Tr.node
    (-279955207166853303471444568) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4891
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5671 : Tr ℤ :=
  (Tr.node (0) (Tr.node (685307017543859649122807018) (Tr.node (420875420875420875420875420)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-356633380884450784593437945) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (515109890109890109890109890) (Tr.node (165343915343915343915343915) .nil .nil) (Tr.node (0)
    branch5344 .nil)) (Tr.node (0) (Tr.node (416666666666666666666666666) .nil .nil) (Tr.node (0)
    branch4694 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `140607424071991001124859392`. -/
def branch5672 : Tr ℤ :=
  (Tr.node (140607424071991001124859392) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5673 : Tr ℤ :=
  (Tr.node (0) (Tr.node (731749311294765840220385675) (Tr.node (-429061784897025171624713959)
    (Tr.node (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4730 .nil))) (Tr.node (0)
    (Tr.node (-446428571428571428571428572) .nil (Tr.node (0) branch5672 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4701 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1213972431077694235588972431`. -/
def branch5674 : Tr ℤ :=
  (Tr.node (1213972431077694235588972431) (Tr.node (639619883040935672514619883) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) (Tr.node (0) branch4686 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) .nil (Tr.node (0) branch5275 .nil)) (Tr.node (0)
    (Tr.node (-325520833333333333333333333) .nil .nil) (Tr.node (0) branch4703 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5675 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-740270727580372250423011844) (Tr.node (-413907284768211920529801324)
    (Tr.node (243664717348927875243664717) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4452 .nil))) (Tr.node (0) (Tr.node (576036866359447004608294930) (Tr.node
    (-298685782556750298685782556) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node (0)
    (Tr.node (408496732026143790849673202) .nil .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2434015813473598288969552976`. -/
def branch5676 : Tr ℤ :=
  (Tr.node (-2434015813473598288969552976) (Tr.node (2918333923510824491930007150) (Tr.node
    (1919123355526864298794123358) (Tr.node (0) branch5670 branch5671) (Tr.node (0) branch5286
    branch5478)) (Tr.node (0) (Tr.node (-1088514109347442680776014114) branch5083 branch5480)
    (Tr.node (0) branch5481 branch5483))) (Tr.node (0) (Tr.node (-1564151810736013177601018172)
    (Tr.node (-1081442797244684037136867329) branch5484 branch5673) (Tr.node (0) branch5674
    branch5088)) (Tr.node (0) (Tr.node (0) branch5293 branch5486) (Tr.node (0) branch5675
    branch5487))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-976562500000000000000000001`. -/
def branch5677 : Tr ℤ :=
  (Tr.node (-976562500000000000000000001) (Tr.node (625000000000000000000000000) (Tr.node
    (370919881305637982195845697) .nil .nil) (Tr.node (0) (Tr.node (308641975308641975308641975)
    .nil .nil) (Tr.node (0) branch5295 .nil))) (Tr.node (0) (Tr.node
    (452898550724637681159420290) .nil .nil) (Tr.node (0) (Tr.node (-394944707740916271721958925)
    .nil .nil) (Tr.node (0) branch4829 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-186985789080029917726252804`. -/
def branch5678 : Tr ℤ :=
  (Tr.node (-186985789080029917726252804) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5679 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-619369369369369369369369371) (Tr.node (405844155844155844155844156)
    (Tr.node (253036437246963562753036437) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) .nil .nil) (Tr.node (0) branch4813 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-303030303030303030303030303) .nil .nil) (Tr.node (0) branch5678
    .nil)) (Tr.node (0) .nil (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-722789115646258503401360546`. -/
def branch5680 : Tr ℤ :=
  (Tr.node (-722789115646258503401360546) (Tr.node (0) (Tr.node (-385802469135802469135802469)
    (Tr.node (-249750249750249750249750249) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4445 .nil))) (Tr.node (0) (Tr.node (-469924812030075187969924812) (Tr.node
    (-286368843069873997709049255) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-405186385737439222042139384) .nil .nil) (Tr.node (0) branch4905 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1270448655652737285390346617`. -/
def branch5681 : Tr ℤ :=
  (Tr.node (1270448655652737285390346617) (Tr.node (656906906906906906906906908) .nil (Tr.node
    (0) (Tr.node (-350631136044880785413744740) .nil .nil) (Tr.node (0) branch5095 .nil)))
    (Tr.node (0) (Tr.node (473484848484848484848484849) (Tr.node (-208333333333333333333333333)
    .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-427350427350427350427350427) .nil .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `156641604010025062656641604`. -/
def branch5682 : Tr ℤ :=
  (Tr.node (156641604010025062656641604) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5683 : Tr ℤ :=
  (Tr.node (0) (Tr.node (714869281045751633986928105) (Tr.node (432525951557093425605536332)
    (Tr.node (-264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-277777777777777777777777777) .nil .nil) (Tr.node (0) branch5098 .nil))) (Tr.node (0)
    (Tr.node (578703703703703703703703704) .nil (Tr.node (0) branch5682 .nil)) (Tr.node (0)
    (Tr.node (-445632798573975044563279857) .nil .nil) (Tr.node (0) branch4505 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-183688464364437913299044819`. -/
def branch5684 : Tr ℤ :=
  (Tr.node (-183688464364437913299044819) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `958994708994708994708994710`. -/
def branch5685 : Tr ℤ :=
  (Tr.node (958994708994708994708994710) (Tr.node (744047619047619047619047619) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5304 .nil))) (Tr.node (0) (Tr.node (555555555555555555555555555) (Tr.node
    (-212585034013605442176870748) .nil .nil) (Tr.node (0) branch5684 .nil)) (Tr.node (0)
    (Tr.node (-421585160202360876897133220) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5686 : Tr ℤ :=
  (Tr.node (0) (Tr.node (912800687285223367697594502) (Tr.node (407608695652173913043478261)
    (Tr.node (205254515599343185550082101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-534188034188034188034188035) (Tr.node (307125307125307125307125307) .nil .nil) (Tr.node (0)
    branch5493 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-127032520325203252032520325`. -/
def branch5687 : Tr ℤ :=
  (Tr.node (-127032520325203252032520325) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1199613617376775271512113617`. -/
def branch5688 : Tr ℤ :=
  (Tr.node (1199613617376775271512113617) (Tr.node (686369509043927648578811370) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) (Tr.node (-354609929078014184397163120)
    .nil .nil) (Tr.node (0) branch4808 .nil))) (Tr.node (0) (Tr.node
    (-584112149532710280373831776) (Tr.node (-300120048019207683073229291) .nil .nil) (Tr.node
    (0) branch5687 .nil)) (Tr.node (0) (Tr.node (324675324675324675324675324) .nil .nil) (Tr.node
    (0) branch4715 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5689 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3660963864817014640496335389) (Tr.node (0) (Tr.node
    (-1005552074631021999443052075) branch5677 branch5679) (Tr.node (0) branch5298 branch5490))
    (Tr.node (0) (Tr.node (-1131194347657762291908633375) branch5680 branch5300) (Tr.node (0)
    branch5681 branch5492))) (Tr.node (0) (Tr.node (-1651760044599353497785536138) (Tr.node
    (-1917989417989417989417989420) branch5303 branch5683) (Tr.node (0) branch5685 branch5686))
    (Tr.node (0) (Tr.node (-1318795726690463532568795730) branch4714 branch5495) (Tr.node (0)
    branch5688 branch5496))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5690 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-418994413407821229050279330) (Tr.node
    (195312500000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (340136054421768707482993197) .nil .nil) (Tr.node (0) branch5106 .nil))) (Tr.node (0)
    (Tr.node (-586854460093896713615023474) .nil .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch4718 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-188323917137476459510357815`. -/
def branch5691 : Tr ℤ :=
  (Tr.node (-188323917137476459510357815) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5692 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-652896486229819563152896486) .nil (Tr.node (0) (Tr.node
    (-363636363636363636363636363) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-617792421746293245469522241) (Tr.node (229779411764705882352941176) .nil .nil) (Tr.node (0)
    branch5691 .nil)) (Tr.node (0) (Tr.node (-446827524575513851653261840) .nil .nil) (Tr.node
    (0) branch4514 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-183891136447223243839646929`. -/
def branch5693 : Tr ℤ :=
  (Tr.node (-183891136447223243839646929) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-910951382649495857043026857`. -/
def branch5694 : Tr ℤ :=
  (Tr.node (-910951382649495857043026857) (Tr.node (-702811244979919678714859438) (Tr.node
    (505050505050505050505050505) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-294985250737463126843657817) .nil .nil) (Tr.node (0) branch5693 .nil))
    (Tr.node (0) (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch4722
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `137061403508771929824561403`. -/
def branch5695 : Tr ℤ :=
  (Tr.node (137061403508771929824561403) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-986394557823129251700680273`. -/
def branch5696 : Tr ℤ :=
  (Tr.node (-986394557823129251700680273) (Tr.node (-620039682539682539682539683) (Tr.node
    (-396825396825396825396825396) .nil .nil) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) (Tr.node (0) branch5316 .nil))) (Tr.node (0)
    (Tr.node (-545851528384279475982532751) (Tr.node (267094017094017094017094017) .nil .nil)
    (Tr.node (0) branch5695 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil
    .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `892857142857142857142857144`. -/
def branch5697 : Tr ℤ :=
  (Tr.node (892857142857142857142857144) (Tr.node (0) (Tr.node (-512820512820512820512820512)
    (Tr.node (218531468531468531468531468) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (252016129032258064516129032) .nil .nil) (Tr.node (0) branch5318 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (-220458553791887125220458553) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1384755291005291005291005293`. -/
def branch5698 : Tr ℤ :=
  (Tr.node (-1384755291005291005291005293) (Tr.node (-730994152046783625730994152) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (292397660818713450292397660) .nil .nil) (Tr.node (0) branch4966
    .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778) .nil (Tr.node (0) branch5095
    .nil)) (Tr.node (0) (Tr.node (-428449014567266495287060839) .nil .nil) (Tr.node (0)
    branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2680436660464030217874771735`. -/
def branch5699 : Tr ℤ :=
  (Tr.node (-2680436660464030217874771735) (Tr.node (-1747089556687079906894148382) (Tr.node (0)
    (Tr.node (1230089836860670194003527338) branch5498 branch5690) (Tr.node (0) branch5310
    branch5500)) (Tr.node (0) (Tr.node (0) branch5313 branch5692) (Tr.node (0) branch5694
    branch5502))) (Tr.node (0) (Tr.node (2178648364914812283233335870) (Tr.node
    (1413690476190476190476190477) branch5315 branch5503) (Tr.node (0) branch5696 branch5505))
    (Tr.node (0) (Tr.node (-1306007635121559172192083586) branch5697 branch5507) (Tr.node (0)
    branch5698 branch5509))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `694444444444444444444444446`. -/
def branch5700 : Tr ℤ :=
  (Tr.node (694444444444444444444444446) (Tr.node (-612745098039215686274509803) (Tr.node
    (-492610837438423645320197044) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    .nil .nil) (Tr.node (0) branch5511 .nil))) (Tr.node (0) (Tr.node
    (469924812030075187969924812) (Tr.node (-217013888888888888888888888) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `170765027322404371584699453`. -/
def branch5701 : Tr ℤ :=
  (Tr.node (170765027322404371584699453) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5702 : Tr ℤ :=
  (Tr.node (0) (Tr.node (675154320987654320987654322) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-357398141529664045746962115) .nil .nil) (Tr.node (0) branch5120 .nil))) (Tr.node (0)
    (Tr.node (546647230320699708454810496) (Tr.node (226449275362318840579710144) .nil .nil)
    (Tr.node (0) branch5701 .nil)) (Tr.node (0) (Tr.node (363901018922852983988355167) .nil .nil)
    (Tr.node (0) branch4730 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `151791135397692774741955069`. -/
def branch5703 : Tr ℤ :=
  (Tr.node (151791135397692774741955069) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1059094809094809094809094811`. -/
def branch5704 : Tr ℤ :=
  (Tr.node (1059094809094809094809094811) (Tr.node (-664388762338648443432042521) (Tr.node
    (-525762355415352260778128286) (Tr.node (231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5322 .nil))) (Tr.node (0) (Tr.node
    (538793103448275862068965517) (Tr.node (254065040650406504065040650) .nil .nil) (Tr.node (0)
    branch5703 .nil)) (Tr.node (0) (Tr.node (390625000000000000000000000) .nil .nil) (Tr.node (0)
    branch4732 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-127551020408163265306122448`. -/
def branch5705 : Tr ℤ :=
  (Tr.node (-127551020408163265306122448) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1178075396825396825396825399`. -/
def branch5706 : Tr ℤ :=
  (Tr.node (1178075396825396825396825399) (Tr.node (765931372549019607843137255) (Tr.node
    (496031746031746031746031746) (Tr.node (137061403508771929824561403) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil .nil) (Tr.node (0) branch5327
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296384113811499703615886188) .nil .nil) (Tr.node
    (0) branch5705 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5707 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-821385902031063321385902032) (Tr.node (-434027777777777777777777777)
    (Tr.node (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-545171339563862928348909658) (Tr.node (240384615384615384615384615) .nil .nil) (Tr.node (0)
    branch5515 .nil)) (Tr.node (0) (Tr.node (-372023809523809523809523809) .nil .nil) (Tr.node
    (0) branch4526 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5708 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) (Tr.node
    (-255232261357835630423685553) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-182748538011695906432748538) .nil .nil) (Tr.node (0)
    branch4878 .nil)) (Tr.node (0) (Tr.node (-419815281276238455079764903) .nil .nil) (Tr.node
    (0) branch4739 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-887713109935332157554379779`. -/
def branch5709 : Tr ℤ :=
  (Tr.node (-887713109935332157554379779) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132 .nil))) (Tr.node (0)
    (Tr.node (578703703703703703703703703) (Tr.node (276854928017718715393133997) .nil .nil)
    (Tr.node (0) branch5116 .nil)) (Tr.node (0) (Tr.node (376506024096385542168674698) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5710 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1186549362386682960845640274) (Tr.node
    (1269841269841269841269841272) branch5700 branch5702) (Tr.node (0) branch5704 branch5324))
    (Tr.node (0) (Tr.node (-946451377485860244480934139) branch5326 branch5513) (Tr.node (0)
    branch5706 branch5707))) (Tr.node (0) (Tr.node (2445191930254577979202633821) (Tr.node
    (1405816956412194507432602673) branch5330 branch5517) (Tr.node (0) branch5708 branch5519))
    (Tr.node (0) (Tr.node (1751476129560011138958507385) branch5520 branch5522) (Tr.node (0)
    branch5709 branch5524))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-146198830409356725146198830`. -/
def branch5711 : Tr ℤ :=
  (Tr.node (-146198830409356725146198830) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5712 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-604661389621811785400175903) (Tr.node (388198757763975155279503106)
    (Tr.node (228102189781021897810218978) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (192901234567901234567901234) .nil .nil) (Tr.node (0) branch5135 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (289351851851851851851851851) .nil .nil) (Tr.node (0) branch5711 .nil))
    (Tr.node (0) (Tr.node (-435919790758500435919790758) .nil .nil) (Tr.node (0) branch4744
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `136462882096069868995633187`. -/
def branch5713 : Tr ℤ :=
  (Tr.node (136462882096069868995633187) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-811688311688311688311688313`. -/
def branch5714 : Tr ℤ :=
  (Tr.node (-811688311688311688311688313) (Tr.node (-694444444444444444444444444) (Tr.node
    (496031746031746031746031746) (Tr.node (189393939393939393939393939) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch4749
    .nil))) (Tr.node (0) (Tr.node (488281250000000000000000000) (Tr.node
    (-220458553791887125220458553) .nil .nil) (Tr.node (0) branch5713 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4746 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1197153540903540903540903543`. -/
def branch5715 : Tr ℤ :=
  (Tr.node (1197153540903540903540903543) (Tr.node (-709651257096512570965125710) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (328947368421052631578947368) .nil .nil) (Tr.node (0) branch5338 .nil))) (Tr.node (0)
    (Tr.node (532670454545454545454545454) .nil (Tr.node (0) branch4951 .nil)) (Tr.node (0)
    (Tr.node (-424088210347752332485156912) .nil .nil) (Tr.node (0) branch4749 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5716 : Tr ℤ :=
  (Tr.node (0) (Tr.node (913742690058479532163742690) (Tr.node (411184210526315789473684211)
    (Tr.node (-274876305662451896646509070) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-262605042016806722689075630) .nil .nil) (Tr.node (0) branch4609 .nil))) (Tr.node (0)
    (Tr.node (578703703703703703703703704) .nil (Tr.node (0) branch5532 .nil)) (Tr.node (0)
    (Tr.node (434027777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-187476565429321334833145856`. -/
def branch5717 : Tr ℤ :=
  (Tr.node (-187476565429321334833145856) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5718 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-263296471827277514481305950) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) branch5142 .nil))) (Tr.node (0)
    (Tr.node (-605815831987075928917609047) .nil (Tr.node (0) branch5717 .nil)) (Tr.node (0)
    (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `177556818181818181818181818`. -/
def branch5719 : Tr ℤ :=
  (Tr.node (177556818181818181818181818) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1116071428571428571428571430`. -/
def branch5720 : Tr ℤ :=
  (Tr.node (1116071428571428571428571430) (Tr.node (-683060109289617486338797814) (Tr.node
    (-532481363152289669861554845) .nil .nil) (Tr.node (0) (Tr.node (258264462809917355371900826)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (372023809523809523809523809) (Tr.node
    (-292911540714704159343878148) .nil .nil) (Tr.node (0) branch5719 .nil)) (Tr.node (0)
    (Tr.node (-418410041841004184100418410) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-121124031007751937984496124`. -/
def branch5721 : Tr ℤ :=
  (Tr.node (-121124031007751937984496124) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-862167408929998858056412015`. -/
def branch5722 : Tr ℤ :=
  (Tr.node (-862167408929998858056412015) (Tr.node (789141414141414141414141414) .nil (Tr.node
    (0) (Tr.node (-352360817477096546863988724) .nil .nil) (Tr.node (0) branch5146 .nil)))
    (Tr.node (0) (Tr.node (-576036866359447004608294931) (Tr.node (280583613916947250280583613)
    .nil .nil) (Tr.node (0) branch5721 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4778783171015167290604832381`. -/
def branch5723 : Tr ℤ :=
  (Tr.node (4778783171015167290604832381) (Tr.node (-1965926957783196128373852363) (Tr.node (0)
    (Tr.node (0) branch5526 branch5712) (Tr.node (0) branch5714 branch5529)) (Tr.node (0)
    (Tr.node (-1076552415838130123844409562) branch5337 branch5530) (Tr.node (0) branch5715
    branch5716))) (Tr.node (0) (Tr.node (2328041061495441172231714902) (Tr.node
    (1410934744268077601410934748) branch5534 branch5718) (Tr.node (0) branch5720 branch5537))
    (Tr.node (0) (Tr.node (-1375661375661375661375661376) branch4943 branch5538) (Tr.node (0)
    branch5722 branch5540))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `921201814058956916099773244`. -/
def branch5724 : Tr ℤ :=
  (Tr.node (921201814058956916099773244) (Tr.node (-584502338009352037408149633) (Tr.node
    (473484848484848484848484848) (Tr.node (227479526842584167424931756) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0) branch5344
    .nil))) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (-281056773468240584598088813) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `140134529147982062780269058`. -/
def branch5725 : Tr ℤ :=
  (Tr.node (140134529147982062780269058) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5726 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-632440476190476190476190477) (Tr.node (353107344632768361581920904)
    (Tr.node (-186011904761904761904761904) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-358422939068100358422939068) .nil .nil) (Tr.node (0) branch5149 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (-302846759539672925499697153) .nil .nil)
    (Tr.node (0) branch5725 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-182548375319459656809054399`. -/
def branch5727 : Tr ℤ :=
  (Tr.node (-182548375319459656809054399) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1178075396825396825396825399`. -/
def branch5728 : Tr ℤ :=
  (Tr.node (-1178075396825396825396825399) (Tr.node (607638888888888888888888889) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-342700479780671692940370116) .nil .nil) (Tr.node (0) branch5346
    .nil))) (Tr.node (0) (Tr.node (-542691751085383502170767004) .nil (Tr.node (0) branch5727
    .nil)) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil .nil) (Tr.node (0)
    branch4757 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-719363574813811780636425189`. -/
def branch5729 : Tr ℤ :=
  (Tr.node (-719363574813811780636425189) (Tr.node (667735042735042735042735043) (Tr.node
    (480769230769230769230769230) .nil .nil) (Tr.node (0) (Tr.node (306372549019607843137254901)
    .nil .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (250000000000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (303398058252427184466019417) .nil .nil) (Tr.node (0) branch4949 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-184706316956039896564462504`. -/
def branch5730 : Tr ℤ :=
  (Tr.node (-184706316956039896564462504) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-985314760824964906597559660`. -/
def branch5731 : Tr ℤ :=
  (Tr.node (-985314760824964906597559660) (Tr.node (-651041666666666666666666667) (Tr.node
    (390625000000000000000000000) (Tr.node (-257864878803506962351727694) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (568181818181818181818181818) (Tr.node (247279920870425321463897131)
    .nil .nil) (Tr.node (0) branch5730 .nil)) (Tr.node (0) (Tr.node
    (-426985482493595217762596071) .nil .nil) (Tr.node (0) branch4759 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5732 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4951 .nil))) (Tr.node (0) (Tr.node
    (-549278091650973006905210296) (Tr.node (-321543408360128617363344051) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch4555
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `174216027874564459930313588`. -/
def branch5733 : Tr ℤ :=
  (Tr.node (174216027874564459930313588) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5734 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-645539906103286384976525823) (Tr.node (-432525951557093425605536332)
    (Tr.node (250000000000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (271739130434782608695652173) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-548245614035087719298245614) (Tr.node (267094017094017094017094017) .nil .nil) (Tr.node (0)
    branch5733 .nil)) (Tr.node (0) (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5735 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (-385802469135802469135802469)
    (Tr.node (253292806484295845997973657) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) (Tr.node (0) branch4955 .nil))) (Tr.node (0)
    (Tr.node (-533211456429006703229737965) .nil (Tr.node (0) branch5546 .nil)) (Tr.node (0)
    (Tr.node (450450450450450450450450450) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-185804533630620587142326272`. -/
def branch5736 : Tr ℤ :=
  (Tr.node (-185804533630620587142326272) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5737 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-592161929371231696813092163) (Tr.node (416666666666666666666666666)
    (Tr.node (216450216450216450216450216) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-279017857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (484496124031007751937984496) (Tr.node (-204248366013071895424836601) .nil .nil) (Tr.node (0)
    branch5736 .nil)) (Tr.node (0) (Tr.node (-432900432900432900432900432) .nil .nil) (Tr.node
    (0) branch4766 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5738 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2640493723724845757213812780) (Tr.node (-1234223531695151922190105888)
    (Tr.node (-996808143547273982056590755) branch5724 branch5726) (Tr.node (0) branch5728
    branch5543)) (Tr.node (0) (Tr.node (-2054742614638447971781305118) branch5729 branch5544)
    (Tr.node (0) branch5731 branch5732))) (Tr.node (0) (Tr.node (2509039259726907451532106152)
    (Tr.node (-1157908449575116241782908453) branch5352 branch5734) (Tr.node (0) branch5355
    branch5735)) (Tr.node (0) (Tr.node (1856235641186299081035923143) branch5356 branch5548)
    (Tr.node (0) branch5737 branch4960))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5739 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-601487314085739282589676292) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5157 .nil))) (Tr.node (0) (Tr.node (551470588235294117647058823) .nil (Tr.node (0)
    branch4878 .nil)) (Tr.node (0) (Tr.node (-435161009573542210617928633) .nil .nil) (Tr.node
    (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `892857142857142857142857144`. -/
def branch5740 : Tr ℤ :=
  (Tr.node (892857142857142857142857144) (Tr.node (569661458333333333333333334) (Tr.node
    (-522466039707419017763845350) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5359
    .nil))) (Tr.node (0) (Tr.node (534188034188034188034188034) (Tr.node
    (-289855072463768115942028985) .nil .nil) (Tr.node (0) branch4724 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `156936597614563716258631512`. -/
def branch5741 : Tr ℤ :=
  (Tr.node (156936597614563716258631512) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5742 : Tr ℤ :=
  (Tr.node (0) (Tr.node (606261022927689594356261024) (Tr.node (-435540069686411149825783972)
    (Tr.node (-265251989389920424403183023) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5162 .nil))) (Tr.node (0) (Tr.node (-558035714285714285714285714) (Tr.node
    (-306936771025168815224063842) .nil .nil) (Tr.node (0) branch5741 .nil)) (Tr.node (0)
    (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4566 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `137969094922737306843267108`. -/
def branch5743 : Tr ℤ :=
  (Tr.node (137969094922737306843267108) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-922555858861591345667778790`. -/
def branch5744 : Tr ℤ :=
  (Tr.node (-922555858861591345667778790) (Tr.node (0) .nil (Tr.node (0) .nil (Tr.node (0)
    branch5362 .nil))) (Tr.node (0) (Tr.node (488281250000000000000000000) (Tr.node
    (245821042281219272369714847) .nil .nil) (Tr.node (0) branch5743 .nil)) (Tr.node (0) (Tr.node
    (317258883248730964467005076) .nil .nil) (Tr.node (0) branch4773 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5745 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-804093567251461988304093568) (Tr.node (0) (Tr.node
    (251004016064257028112449799) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) (Tr.node (0) branch4966 .nil))) (Tr.node (0)
    (Tr.node (506365740740740740740740742) (Tr.node (-208333333333333333333333333) .nil .nil)
    (Tr.node (0) branch5285 .nil)) (Tr.node (0) (Tr.node (394944707740916271721958925) .nil .nil)
    (Tr.node (0) branch4568 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `152346130408287629494210847`. -/
def branch5746 : Tr ℤ :=
  (Tr.node (152346130408287629494210847) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1250413359788359788359788362`. -/
def branch5747 : Tr ℤ :=
  (Tr.node (-1250413359788359788359788362) (Tr.node (-679875679875679875679875680) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch4885 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-204248366013071895424836601) .nil .nil) (Tr.node (0) branch5746
    .nil)) (Tr.node (0) (Tr.node (-417710944026733500417710944) .nil .nil) (Tr.node (0)
    branch4776 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-740418118466898954703832755`. -/
def branch5748 : Tr ℤ :=
  (Tr.node (-740418118466898954703832755) (Tr.node (676406926406926406926406926) (Tr.node
    (427350427350427350427350427) .nil .nil) (Tr.node (0) (Tr.node (-336700336700336700336700336)
    .nil .nil) (Tr.node (0) branch5367 .nil))) (Tr.node (0) (Tr.node
    (-523012552301255230125523013) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch4971 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-849938083980637172126533831`. -/
def branch5749 : Tr ℤ :=
  (Tr.node (-849938083980637172126533831) (Tr.node (672043010752688172043010753) (Tr.node
    (390625000000000000000000000) (Tr.node (215331610680447889750215331) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) (Tr.node (0) branch5164
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node
    (0) branch5288 .nil)) (Tr.node (0) (Tr.node (402576489533011272141706924) .nil .nil) (Tr.node
    (0) branch4779 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5750 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3054663249238426507976093521) (Tr.node (0) (Tr.node
    (1333380574452003023431594862) branch5551 branch5739) (Tr.node (0) branch5740 branch5553))
    (Tr.node (0) (Tr.node (1407598858256752993595098859) branch5161 branch5742) (Tr.node (0)
    branch5744 branch5745))) (Tr.node (0) (Tr.node (-1327599891078480023962008498) (Tr.node
    (1261780753968253968253968256) branch5365 branch5556) (Tr.node (0) branch5747 branch5558))
    (Tr.node (0) (Tr.node (0) branch5748 branch5560) (Tr.node (0) branch5749 branch5561))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `952743902439024390243902440`. -/
def branch5751 : Tr ℤ :=
  (Tr.node (952743902439024390243902440) (Tr.node (-434027777777777777777777779) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-327868852459016393442622950) .nil .nil) (Tr.node (0) branch5370 .nil))) (Tr.node (0)
    (Tr.node (462962962962962962962962963) (Tr.node (210437710437710437710437710) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) (Tr.node (0) branch4584
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `181554103122730573710965867`. -/
def branch5752 : Tr ℤ :=
  (Tr.node (181554103122730573710965867) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5753 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444446) (Tr.node (403225806451612903225806452)
    (Tr.node (239463601532567049808429118) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5167 .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095) (Tr.node
    (251762336354481369587109768) .nil .nil) (Tr.node (0) branch5752 .nil)) (Tr.node (0) (Tr.node
    (-438212094653812445223488168) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-184569952011812476928755998`. -/
def branch5754 : Tr ℤ :=
  (Tr.node (-184569952011812476928755998) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5755 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-720164609053497942386831276) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-349895031490552834149755073) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-567322239031770045385779123) (Tr.node (222419928825622775800711743) .nil .nil) (Tr.node (0)
    branch5754 .nil)) (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) (Tr.node
    (0) branch4536 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5756 : Tr ℤ :=
  (Tr.node (0) (Tr.node (596788194444444444444444446) (Tr.node (0) (Tr.node
    (219876868953386103781882145) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) (Tr.node (0) branch5175 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5195 .nil))
    (Tr.node (0) (Tr.node (410509031198686371100164203) .nil .nil) (Tr.node (0) branch4586
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-183486238532110091743119266`. -/
def branch5757 : Tr ℤ :=
  (Tr.node (-183486238532110091743119266) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1224578373015873015873015875`. -/
def branch5758 : Tr ℤ :=
  (Tr.node (1224578373015873015873015875) (Tr.node (0) (Tr.node (445632798573975044563279857)
    (Tr.node (-202922077922077922077922077) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5378 .nil))) (Tr.node (0) (Tr.node (-496031746031746031746031746) (Tr.node
    (277777777777777777777777777) .nil .nil) (Tr.node (0) branch5757 .nil)) (Tr.node (0) (Tr.node
    (-420521446593776282590412111) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5759 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-465838509316770186335403726) (Tr.node
    (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-379650721336370539104024297) .nil .nil) (Tr.node (0) branch4573 .nil))) (Tr.node (0)
    (Tr.node (-531268973891924711596842745) (Tr.node (-243664717348927875243664717) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) (Tr.node (0) branch4589
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-115740740740740740740740740`. -/
def branch5760 : Tr ℤ :=
  (Tr.node (-115740740740740740740740740) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1125563394081912600431118953`. -/
def branch5761 : Tr ℤ :=
  (Tr.node (1125563394081912600431118953) (Tr.node (-685307017543859649122807018) (Tr.node
    (-416204217536071032186459489) (Tr.node (194704049844236760124610591) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4703 .nil))) (Tr.node (0) (Tr.node
    (-581395348837209302325581395) (Tr.node (289351851851851851851851851) .nil .nil) (Tr.node (0)
    branch5760 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5762 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2288857770633460535907083292) (Tr.node (-2811180314264195843143211570)
    (Tr.node (-979768688102021435354768689) branch5751 branch5753) (Tr.node (0) branch5373
    branch5170)) (Tr.node (0) (Tr.node (0) branch5374 branch5564) (Tr.node (0) branch5755
    branch5566))) (Tr.node (0) (Tr.node (-1529873615225158219265879309) (Tr.node
    (1493930905695611577964519145) branch5376 branch5756) (Tr.node (0) branch5758 branch5759))
    (Tr.node (0) (Tr.node (-1433989563280181129151380870) branch5567 branch5569) (Tr.node (0)
    branch5761 branch5570))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868055555555555555555555558`. -/
def branch5763 : Tr ℤ :=
  (Tr.node (868055555555555555555555558) (Tr.node (-577557755775577557755775578) (Tr.node
    (462962962962962962962962962) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) .nil .nil) (Tr.node (0) branch5572
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (326797385620915032679738562) .nil .nil) (Tr.node (0) branch4987
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `139821029082774049217002237`. -/
def branch5764 : Tr ℤ :=
  (Tr.node (139821029082774049217002237) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5765 : Tr ℤ :=
  (Tr.node (0) (Tr.node (702711640211640211640211641) (Tr.node (-421822272215973003374578178)
    .nil .nil) (Tr.node (0) (Tr.node (-356887937187723054960742326) .nil .nil) (Tr.node (0)
    branch5182 .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778) (Tr.node
    (-301750150875075437537718768) .nil .nil) (Tr.node (0) branch5764 .nil)) (Tr.node (0)
    (Tr.node (-284090909090909090909090909) .nil .nil) (Tr.node (0) branch4789 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5766 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-661375661375661375661375662) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (468750000000000000000000000) (Tr.node (-205592105263157894736842105) .nil .nil) (Tr.node (0)
    branch4796 .nil)) (Tr.node (0) (Tr.node (-413564929693961952026468155) .nil .nil) (Tr.node
    (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5767 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-819830246913580246913580248) (Tr.node (393081761006289308176100629)
    (Tr.node (-179597701149425287356321839) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-383141762452107279693486590) .nil .nil) (Tr.node (0) branch4990 .nil))) (Tr.node (0)
    (Tr.node (511695906432748538011695907) (Tr.node (-320307495195387572069186418) .nil .nil)
    (Tr.node (0) branch5580 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4601 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-128600823045267489711934156`. -/
def branch5768 : Tr ℤ :=
  (Tr.node (-128600823045267489711934156) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1021414482952944491406029869`. -/
def branch5769 : Tr ℤ :=
  (Tr.node (-1021414482952944491406029869) (Tr.node (733568075117370892018779343) (Tr.node
    (-533617929562433297758804695) (Tr.node (191131498470948012232415902) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil .nil) (Tr.node (0) branch4584
    .nil))) (Tr.node (0) (Tr.node (-550660792951541850220264317) (Tr.node
    (256147540983606557377049180) .nil .nil) (Tr.node (0) branch5768 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-185391175380051909529106414`. -/
def branch5770 : Tr ℤ :=
  (Tr.node (-185391175380051909529106414) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1438492063492063492063492066`. -/
def branch5771 : Tr ℤ :=
  (Tr.node (-1438492063492063492063492066) (Tr.node (659282700421940928270042195) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-352858151023288637967537050) .nil .nil) (Tr.node (0) branch5192 .nil))) (Tr.node (0)
    (Tr.node (-577812018489984591679506933) (Tr.node (-186011904761904761904761904) .nil .nil)
    (Tr.node (0) branch5770 .nil)) (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil)
    (Tr.node (0) branch4798 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3233176953453484669925179617`. -/
def branch5772 : Tr ℤ :=
  (Tr.node (-3233176953453484669925179617) (Tr.node (0) (Tr.node (-1144916051425746716605442370)
    (Tr.node (-1119555949101403646858192316) branch5763 branch5765) (Tr.node (0) branch5766
    branch5576)) (Tr.node (0) (Tr.node (1424024470899470899470899474) branch5186 branch5578)
    (Tr.node (0) branch5579 branch5767))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1510830026455026455026455028) branch5582 branch5583) (Tr.node (0) branch5769 branch5584))
    (Tr.node (0) (Tr.node (1764074538197345214889074542) branch5585 branch4607) (Tr.node (0)
    branch5771 branch5587))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `155763239875389408099688473`. -/
def branch5773 : Tr ℤ :=
  (Tr.node (155763239875389408099688473) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5774 : Tr ℤ :=
  (Tr.node (0) (Tr.node (561683006535947712418300655) (Tr.node (425170068027210884353741496)
    (Tr.node (242954324586977648202137998) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (298685782556750298685782556) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-600000000000000000000000000) (Tr.node (-197784810126582278481012658) .nil .nil) (Tr.node
    (0) branch5773 .nil)) (Tr.node (0) (Tr.node (-439753737906772207563764291) .nil .nil)
    (Tr.node (0) branch4801 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `169262017603249830737982396`. -/
def branch5775 : Tr ℤ :=
  (Tr.node (169262017603249830737982396) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-975248856604788808178638689`. -/
def branch5776 : Tr ℤ :=
  (Tr.node (-975248856604788808178638689) (Tr.node (718390804597701149425287357) (Tr.node
    (-529100529100529100529100529) (Tr.node (244140625000000000000000000) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) .nil (Tr.node (0) branch5775 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4803 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `988520408163265306122448982`. -/
def branch5777 : Tr ℤ :=
  (Tr.node (988520408163265306122448982) (Tr.node (-627240143369175627240143369) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (310559006211180124223602484) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (214776632302405498281786941) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-308641975308641975308641975) .nil .nil) (Tr.node (0) branch5000
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5778 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-759548611111111111111111111) (Tr.node (-334821428571428571428571429)
    (Tr.node (198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-363108206245461147421931735) .nil .nil) (Tr.node (0) branch5199 .nil))) (Tr.node (0)
    (Tr.node (-615763546798029556650246306) (Tr.node (254841997961264016309887869) .nil .nil)
    (Tr.node (0) branch5252 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4613 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-183755972069092245497978684`. -/
def branch5779 : Tr ℤ :=
  (Tr.node (-183755972069092245497978684) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1152814520870076425631981189`. -/
def branch5780 : Tr ℤ :=
  (Tr.node (1152814520870076425631981189) (Tr.node (0) (Tr.node (403225806451612903225806451)
    (Tr.node (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) (Tr.node (0) branch5095 .nil))) (Tr.node (0)
    (Tr.node (462962962962962962962962963) .nil (Tr.node (0) branch5779 .nil)) (Tr.node (0)
    (Tr.node (400641025641025641025641025) .nil .nil) (Tr.node (0) branch4808 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1050126122800541405192567985`. -/
def branch5781 : Tr ℤ :=
  (Tr.node (-1050126122800541405192567985) (Tr.node (-595238095238095238095238096) (Tr.node
    (381097560975609756097560975) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4878 .nil))) (Tr.node (0) (Tr.node
    (-504032258064516129032258064) (Tr.node (-300300300300300300300300300) .nil .nil) (Tr.node
    (0) branch5297 .nil)) (Tr.node (0) (Tr.node (360750360750360750360750360) .nil .nil) (Tr.node
    (0) branch4813 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5782 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3867708660519675661942123631) (Tr.node (-1426323358385656989308976422)
    (Tr.node (0) branch5589 branch5774) (Tr.node (0) branch5776 branch5592)) (Tr.node (0)
    (Tr.node (1671523644179894179894179897) branch5777 branch5594) (Tr.node (0) branch5198
    branch5596))) (Tr.node (0) (Tr.node (2591112895470207155492475059) (Tr.node
    (-1181782850597283586974308626) branch5396 branch5778) (Tr.node (0) branch5780 branch5599))
    (Tr.node (0) (Tr.node (1775419846965899597478544851) branch5400 branch5600) (Tr.node (0)
    branch5781 branch5005))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5373254692127451289203510052`. -/
def branch5783 : Tr ℤ :=
  (Tr.node (5373254692127451289203510052) (Tr.node (-5751924323630353192241827950) (Tr.node
    (-4695736008543720463579355117) (Tr.node (5467809796122705416766460649) branch5613
    branch5620) (Tr.node (0) branch5632 branch5644)) (Tr.node (0) (Tr.node
    (-3499776957596368126776533279) branch5655 branch5669) (Tr.node (0) branch5676 branch5689)))
    (Tr.node (0) (Tr.node (-4931027950131576844604556536) (Tr.node
    (-3637678727923619814665598809) branch5699 branch5710) (Tr.node (0) branch5723 branch5738))
    (Tr.node (0) (Tr.node (0) branch5750 branch5762) (Tr.node (0) branch5772 branch5782))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `133120340788072417465388711`. -/
def branch5784 : Tr ℤ :=
  (Tr.node (133120340788072417465388711) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `844594594594594594594594596`. -/
def branch5785 : Tr ℤ :=
  (Tr.node (844594594594594594594594596) (Tr.node (-542534722222222222222222222) (Tr.node
    (462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) (Tr.node (0) branch4474 .nil))) (Tr.node (0) (Tr.node
    (405844155844155844155844156) (Tr.node (-279017857142857142857142857) .nil .nil) (Tr.node (0)
    branch5784 .nil)) (Tr.node (0) (Tr.node (292740046838407494145199063) .nil .nil) (Tr.node (0)
    branch4817 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-181686046511627906976744186`. -/
def branch5786 : Tr ℤ :=
  (Tr.node (-181686046511627906976744186) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-790550595238095238095238098`. -/
def branch5787 : Tr ℤ :=
  (Tr.node (-790550595238095238095238098) (Tr.node (694444444444444444444444444) (Tr.node
    (490196078431372549019607843) (Tr.node (-252016129032258064516129032) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4413 .nil))) (Tr.node (0) (Tr.node
    (-459558823529411764705882352) (Tr.node (240847784200385356454720616) .nil .nil) (Tr.node (0)
    branch5786 .nil)) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node
    (0) branch4623 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1041666666666666666666666668`. -/
def branch5788 : Tr ℤ :=
  (Tr.node (1041666666666666666666666668) (Tr.node (528381642512077294685990339) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil) (Tr.node (0) branch5209
    .nil))) (Tr.node (0) (Tr.node (-509510869565217391304347826) .nil (Tr.node (0) branch5640
    .nil)) (Tr.node (0) (Tr.node (333333333333333333333333333) .nil .nil) (Tr.node (0) branch4642
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1036155202821869488536155204`. -/
def branch5789 : Tr ℤ :=
  (Tr.node (1036155202821869488536155204) (Tr.node (749400479616306954436450840) (Tr.node
    (-289351851851851851851851852) (Tr.node (192012288786482334869431643) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch5212
    .nil))) (Tr.node (0) (Tr.node (520833333333333333333333333) (Tr.node
    (-294811320754716981132075471) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4626
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5790 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (239463601532567049808429118) .nil .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) (Tr.node
    (366568914956011730205278592) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-536151960784313725490196079) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0)
    branch4703 .nil)) (Tr.node (0) (Tr.node (-473484848484848484848484848) .nil .nil) (Tr.node
    (0) branch4411 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-781250000000000000000000001`. -/
def branch5791 : Tr ℤ :=
  (Tr.node (-781250000000000000000000001) (Tr.node (-588037634408602150537634409) (Tr.node
    (-372023809523809523809523809) (Tr.node (231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (246548323471400394477317554) .nil .nil) (Tr.node (0) branch5214
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (272331154684095860566448801) .nil .nil) (Tr.node
    (0) branch5244 .nil)) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5792 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-753837719298245614035087720) (Tr.node (400641025641025641025641026)
    (Tr.node (251509054325955734406438631) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch5018 .nil))) (Tr.node (0) (Tr.node (557040998217468805704099822) (Tr.node
    (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0)
    (Tr.node (-466417910447761194029850746) .nil .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1085364701436130007558578988`. -/
def branch5793 : Tr ℤ :=
  (Tr.node (1085364701436130007558578988) (Tr.node (530478395061728395061728397) (Tr.node
    (-411184210526315789473684211) .nil .nil) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) .nil .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (-520833333333333333333333333) (Tr.node (-297619047619047619047619047) .nil .nil)
    (Tr.node (0) branch5611 .nil)) (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5794 : Tr ℤ :=
  (Tr.node (0) (Tr.node (972985347985347985347985349) (Tr.node (-478316326530612244897959183)
    (Tr.node (-172176308539944903581267217) .nil .nil) (Tr.node (0) branch5157 .nil)) (Tr.node
    (0) (Tr.node (-385802469135802469135802469) .nil .nil) (Tr.node (0) branch4823 .nil)))
    (Tr.node (0) (Tr.node (589622641509433962264150943) (Tr.node (308641975308641975308641975)
    .nil .nil) (Tr.node (0) branch5411 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4417 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2193194609194774917951555616`. -/
def branch5795 : Tr ℤ :=
  (Tr.node (-2193194609194774917951555616) (Tr.node (0) (Tr.node (-1182451274967722336143388777)
    (Tr.node (-1551477072310405643738977074) branch5785 branch5603) (Tr.node (0) branch5787
    branch5208)) (Tr.node (0) (Tr.node (-1020481977513227513227513231) branch5788 branch5604)
    (Tr.node (0) branch5789 branch5790))) (Tr.node (0) (Tr.node (2194923335274212467194923340)
    (Tr.node (-1023508361678004535147392292) branch5791 branch5608) (Tr.node (0) branch5609
    branch5792)) (Tr.node (0) (Tr.node (1678700029394473838918283367) branch5610 branch5410)
    (Tr.node (0) branch5793 branch5794))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `148279952550415183867141162`. -/
def branch5796 : Tr ℤ :=
  (Tr.node (148279952550415183867141162) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5797 : Tr ℤ :=
  (Tr.node (0) (Tr.node (540123456790123456790123457) (Tr.node (368731563421828908554572271)
    (Tr.node (-245098039215686274509803921) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-198412698412698412698412698) .nil .nil) (Tr.node (0) branch5796 .nil)) (Tr.node (0)
    (Tr.node (-393081761006289308176100628) .nil .nil) (Tr.node (0) branch4826 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-938146997929606625258799175`. -/
def branch5798 : Tr ℤ :=
  (Tr.node (-938146997929606625258799175) (Tr.node (708616780045351473922902495) (Tr.node
    (478927203065134099616858237) .nil .nil) (Tr.node (0) (Tr.node (-341530054644808743169398907)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (274725274725274725274725274) .nil .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node
    (217013888888888888888888888) .nil .nil) (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-144009216589861751152073732`. -/
def branch5799 : Tr ℤ :=
  (Tr.node (-144009216589861751152073732) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-702711640211640211640211642`. -/
def branch5800 : Tr ℤ :=
  (Tr.node (-702711640211640211640211642) (Tr.node (578703703703703703703703704) (Tr.node
    (443262411347517730496453900) (Tr.node (-187687687687687687687687687) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (250501002004008016032064128) .nil .nil) (Tr.node (0) branch4448
    .nil))) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (274122807017543859649122807) .nil .nil) (Tr.node (0) branch5799 .nil)) (Tr.node (0) (Tr.node
    (386996904024767801857585139) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `134264232008592910848549946`. -/
def branch5801 : Tr ℤ :=
  (Tr.node (134264232008592910848549946) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-808189655172413793103448276`. -/
def branch5802 : Tr ℤ :=
  (Tr.node (-808189655172413793103448276) (Tr.node (0) (Tr.node (-500000000000000000000000000)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch5223 .nil))) (Tr.node (0)
    (Tr.node (-504032258064516129032258064) (Tr.node (-204248366013071895424836601) .nil .nil)
    (Tr.node (0) branch5801 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1016378773731714908185496424`. -/
def branch5803 : Tr ℤ :=
  (Tr.node (1016378773731714908185496424) (Tr.node (0) (Tr.node (-400641025641025641025641026)
    (Tr.node (-255102040816326530612244897) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) .nil .nil) (Tr.node (0) branch5226 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-293427230046948356807511737) .nil .nil) (Tr.node (0) branch5221
    .nil)) (Tr.node (0) (Tr.node (-419463087248322147651006711) .nil .nil) (Tr.node (0)
    branch4640 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5804 : Tr ℤ :=
  (Tr.node (0) (Tr.node (894360269360269360269360270) (Tr.node (-347222222222222222222222222)
    .nil .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) (Tr.node (0)
    branch4829 .nil))) (Tr.node (0) (Tr.node (-528381642512077294685990339) (Tr.node
    (301932367149758454106280193) .nil .nil) (Tr.node (0) branch5422 .nil)) (Tr.node (0) (Tr.node
    (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-181159420289855072463768115`. -/
def branch5805 : Tr ℤ :=
  (Tr.node (-181159420289855072463768115) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1060267857142857142857142859`. -/
def branch5806 : Tr ℤ :=
  (Tr.node (-1060267857142857142857142859) (Tr.node (-639619883040935672514619883) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (308641975308641975308641975) .nil .nil) (Tr.node (0) branch5228 .nil))) (Tr.node (0)
    (Tr.node (-526685393258426966292134832) (Tr.node (-198412698412698412698412698) .nil .nil)
    (Tr.node (0) branch5805 .nil)) (Tr.node (0) (Tr.node (-408496732026143790849673202) .nil
    .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-996075513538748832866479928`. -/
def branch5807 : Tr ℤ :=
  (Tr.node (-996075513538748832866479928) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (-161498708010335917312661498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (333333333333333333333333333) .nil .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-411184210526315789473684211) (Tr.node (-299043062200956937799043062) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) (Tr.node (0) branch4644
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-177053824362606232294617563`. -/
def branch5808 : Tr ℤ :=
  (Tr.node (-177053824362606232294617563) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5809 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795717592592592592592592595) (Tr.node (-434027777777777777777777777)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5808 .nil)) (Tr.node (0)
    .nil (Tr.node (0) branch4834 .nil))) (Tr.node (0) (Tr.node (-560897435897435897435897436)
    .nil (Tr.node (0) branch4878 .nil)) (Tr.node (0) (Tr.node (-484496124031007751937984496) .nil
    .nil) (Tr.node (0) branch4429 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5810 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2012755735090713755354484311) (Tr.node (1942296555783397888661046557)
    (Tr.node (-955274470899470899470899473) branch5797 branch5614) (Tr.node (0) branch5798
    branch5416)) (Tr.node (0) (Tr.node (0) branch5800 branch5418) (Tr.node (0) branch5616
    branch5421))) (Tr.node (0) (Tr.node (-1415133094083271352820938363) (Tr.node (0) branch5802
    branch5617) (Tr.node (0) branch5803 branch5804)) (Tr.node (0) (Tr.node
    (1868821358952937900306321360) branch5806 branch5426) (Tr.node (0) branch5807 branch5809))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-177809388335704125177809388`. -/
def branch5811 : Tr ℤ :=
  (Tr.node (-177809388335704125177809388) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-744047619047619047619047620`. -/
def branch5812 : Tr ℤ :=
  (Tr.node (-744047619047619047619047620) (Tr.node (-520833333333333333333333333) (Tr.node
    (-490196078431372549019607843) (Tr.node (237191650853889943074003795) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (244618395303326810176125244) .nil .nil) (Tr.node (0) branch5278
    .nil))) (Tr.node (0) (Tr.node (490196078431372549019607843) .nil (Tr.node (0) branch5811
    .nil)) (Tr.node (0) (Tr.node (-391849529780564263322884012) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-126262626262626262626262626`. -/
def branch5813 : Tr ℤ :=
  (Tr.node (-126262626262626262626262626) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-852272727272727272727272728`. -/
def branch5814 : Tr ℤ :=
  (Tr.node (-852272727272727272727272728) (Tr.node (655136268343815513626834381) .nil (Tr.node
    (0) (Tr.node (-333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-390625000000000000000000000) (Tr.node (-284738041002277904328018223) .nil .nil) (Tr.node
    (0) branch5813 .nil)) (Tr.node (0) (Tr.node (301204819277108433734939759) .nil .nil) (Tr.node
    (0) branch4837 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-928469678469678469678469680`. -/
def branch5815 : Tr ℤ :=
  (Tr.node (-928469678469678469678469680) (Tr.node (-707928802588996763754045308) (Tr.node
    (-405844155844155844155844156) (Tr.node (-198412698412698412698412698) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5234 .nil))) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) (Tr.node (277777777777777777777777777) .nil .nil) (Tr.node (0)
    branch5626 .nil)) (Tr.node (0) (Tr.node (369822485207100591715976331) .nil .nil) (Tr.node (0)
    branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-178826895565092989985693848`. -/
def branch5816 : Tr ℤ :=
  (Tr.node (-178826895565092989985693848) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `988924050632911392405063292`. -/
def branch5817 : Tr ℤ :=
  (Tr.node (988924050632911392405063292) (Tr.node (-592818428184281842818428185) (Tr.node (0)
    (Tr.node (205254515599343185550082101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (288018433179723502304147465) .nil .nil) (Tr.node (0) branch5236 .nil))) (Tr.node (0)
    (Tr.node (-372023809523809523809523810) (Tr.node (211505922165820642978003384) .nil .nil)
    (Tr.node (0) branch5816 .nil)) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil)
    (Tr.node (0) branch4842 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5818 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-398936170212765957446808510) (Tr.node
    (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-344352617079889807162534435) .nil .nil) (Tr.node (0) branch5239 .nil))) (Tr.node (0)
    (Tr.node (-548245614035087719298245614) (Tr.node (243664717348927875243664717) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (313283208020050125313283208) .nil .nil) (Tr.node (0) branch4654
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5819 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-763888888888888888888888890) (Tr.node (461254612546125461254612546)
    (Tr.node (-272331154684095860566448801) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-377643504531722054380664652) .nil .nil) (Tr.node (0) branch4844 .nil))) (Tr.node (0)
    (Tr.node (476579520697167755991285404) .nil (Tr.node (0) branch5285 .nil)) (Tr.node (0)
    (Tr.node (-336021505376344086021505376) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-180897250361794500723589001`. -/
def branch5820 : Tr ℤ :=
  (Tr.node (-180897250361794500723589001) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `848475355054302422723475355`. -/
def branch5821 : Tr ℤ :=
  (Tr.node (848475355054302422723475355) (Tr.node (-634057971014492753623188407) (Tr.node
    (490196078431372549019607843) (Tr.node (231910946196660482374768089) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5820 .nil)) (Tr.node (0) (Tr.node
    (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `99206349206349206349206349`. -/
def branch5822 : Tr ℤ :=
  (Tr.node (99206349206349206349206349) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5823 : Tr ℤ :=
  (Tr.node (0) (Tr.node (964506172839506172839506173) (Tr.node (-480769230769230769230769231)
    (Tr.node (-277161862527716186252771618) .nil .nil) (Tr.node (0) branch5822 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4848 .nil))) (Tr.node (0) (Tr.node (595238095238095238095238095)
    (Tr.node (268817204301075268817204301) .nil .nil) (Tr.node (0) branch5212 .nil)) (Tr.node (0)
    (Tr.node (454545454545454545454545454) .nil .nil) (Tr.node (0) branch4445 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2843511447467672683941495872`. -/
def branch5824 : Tr ℤ :=
  (Tr.node (-2843511447467672683941495872) (Tr.node (2784795747437926196809489806) (Tr.node
    (1798560083921926027189185087) (Tr.node (1252480158730158730158730160) branch5812 branch5622)
    (Tr.node (0) branch5623 branch5233)) (Tr.node (0) (Tr.node (1378088197644649257552483363)
    branch5814 branch5625) (Tr.node (0) branch5815 branch5628))) (Tr.node (0) (Tr.node
    (2306050447409389118500606906) (Tr.node (1341916185666185666185666189) branch5817 branch5629)
    (Tr.node (0) branch5818 branch5819)) (Tr.node (0) (Tr.node (-1184430374181066701842325111)
    branch5821 branch5437) (Tr.node (0) branch5631 branch5823))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-958994708994708994708994710`. -/
def branch5825 : Tr ℤ :=
  (Tr.node (-958994708994708994708994710) (Tr.node (612745098039215686274509805) (Tr.node
    (328947368421052631578947369) (Tr.node (-253549695740365111561866125) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-223214285714285714285714285) .nil .nil) (Tr.node (0) branch5246
    .nil))) (Tr.node (0) (Tr.node (541125541125541125541125541) (Tr.node
    (281531531531531531531531531) .nil .nil) (Tr.node (0) branch5636 .nil)) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5826 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-578703703703703703703703704) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (316455696202531645569620253) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-517955801104972375690607735) (Tr.node (-178062678062678062678062678) .nil .nil) (Tr.node
    (0) branch4813 .nil)) (Tr.node (0) (Tr.node (353107344632768361581920903) .nil .nil) (Tr.node
    (0) branch4854 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1013007054673721340388007057`. -/
def branch5827 : Tr ℤ :=
  (Tr.node (1013007054673721340388007057) (Tr.node (655864197530864197530864198) (Tr.node
    (-409388646288209606986899564) .nil .nil) (Tr.node (0) (Tr.node (291375291375291375291375291)
    .nil .nil) (Tr.node (0) branch5249 .nil))) (Tr.node (0) (Tr.node
    (-568181818181818181818181818) (Tr.node (-234962406015037593984962406) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4662
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5828 : Tr ℤ :=
  (Tr.node (0) (Tr.node (763888888888888888888888890) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) .nil .nil) (Tr.node (0) branch5037 .nil)) (Tr.node (0)
    (Tr.node (365497076023391812865497076) .nil .nil) (Tr.node (0) branch4856 .nil))) (Tr.node
    (0) (Tr.node (-548245614035087719298245614) (Tr.node (-224014336917562724014336917) .nil
    .nil) (Tr.node (0) branch4834 .nil)) (Tr.node (0) (Tr.node (-478927203065134099616858237)
    .nil .nil) (Tr.node (0) branch4450 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1131854256854256854256854258`. -/
def branch5829 : Tr ℤ :=
  (Tr.node (1131854256854256854256854258) (Tr.node (-694444444444444444444444445) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-346260387811634349030470914) .nil .nil) (Tr.node (0) branch5252 .nil))) (Tr.node (0)
    (Tr.node (483247422680412371134020618) (Tr.node (-200320512820512820512820512) .nil .nil)
    (Tr.node (0) branch5640 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4664 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `702711640211640211640211642`. -/
def branch5830 : Tr ℤ :=
  (Tr.node (702711640211640211640211642) (Tr.node (-591856060606060606060606060) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) (Tr.node (0) branch5254 .nil))) (Tr.node (0) (Tr.node
    (440140845070422535211267606) (Tr.node (-288683602771362586605080831) .nil .nil) (Tr.node (0)
    branch5436 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4666 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1026259620009620009620009622`. -/
def branch5831 : Tr ℤ :=
  (Tr.node (-1026259620009620009620009622) (Tr.node (0) (Tr.node (363372093023255813953488372)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) .nil .nil) (Tr.node (0) branch5055 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5642
    .nil)) (Tr.node (0) (Tr.node (-432525951557093425605536332) .nil .nil) (Tr.node (0)
    branch4668 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-177304964539007092198581560`. -/
def branch5832 : Tr ℤ :=
  (Tr.node (-177304964539007092198581560) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5833 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1017720306513409961685823755) (Tr.node (-485751295336787564766839378)
    .nil (Tr.node (0) branch5832 .nil)) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil
    .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0) (Tr.node (-565245478036175710594315246)
    (Tr.node (-324675324675324675324675324) .nil .nil) (Tr.node (0) branch5449 .nil)) (Tr.node
    (0) (Tr.node (-301932367149758454106280193) .nil .nil) (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5834 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3437019612330110551322709332) (Tr.node (-1344035472324946009156535476)
    (Tr.node (-1600735780423280423280423283) branch5633 branch5635) (Tr.node (0) branch5825
    branch5442)) (Tr.node (0) (Tr.node (-1104261148904006046863189722) branch5826 branch5443)
    (Tr.node (0) branch5827 branch5828))) (Tr.node (0) (Tr.node (-1548648466231996531496070986)
    (Tr.node (-1146329365079365079365079367) branch5251 branch5445) (Tr.node (0) branch5829
    branch5446)) (Tr.node (0) (Tr.node (0) branch5830 branch5448) (Tr.node (0) branch5831
    branch5833))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5835 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-571895424836601307189542484) (Tr.node (0) (Tr.node
    (-244379276637341153470185728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-325945241199478487614080834) .nil .nil) (Tr.node (0) branch5252 .nil))) (Tr.node (0)
    (Tr.node (-489556135770234986945169713) (Tr.node (209380234505862646566164154) .nil .nil)
    (Tr.node (0) branch4623 .nil)) (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil
    .nil) (Tr.node (0) branch4865 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-908521303258145363408521305`. -/
def branch5836 : Tr ℤ :=
  (Tr.node (-908521303258145363408521305) (Tr.node (0) (Tr.node (434027777777777777777777777)
    (Tr.node (189107413010590015128593040) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-340136054421768707482993197) .nil .nil) (Tr.node (0) branch5259 .nil))) (Tr.node (0)
    (Tr.node (504032258064516129032258064) (Tr.node (-231481481481481481481481481) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-179726815240833932422717469`. -/
def branch5837 : Tr ℤ :=
  (Tr.node (-179726815240833932422717469) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-844594594594594594594594596`. -/
def branch5838 : Tr ℤ :=
  (Tr.node (-844594594594594594594594596) (Tr.node (651041666666666666666666667) (Tr.node
    (-505050505050505050505050505) (Tr.node (-248262164846077457795431976) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (186011904761904761904761904) .nil .nil) (Tr.node (0) branch5261
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-219298245614035087719298245) .nil .nil) (Tr.node
    (0) branch5837 .nil)) (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil) (Tr.node
    (0) branch4867 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-114889705882352941176470588`. -/
def branch5839 : Tr ℤ :=
  (Tr.node (-114889705882352941176470588) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5840 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-801282051282051282051282052) (Tr.node (-347222222222222222222222222)
    (Tr.node (-274423710208562019758507135) .nil .nil) (Tr.node (0) branch5839 .nil)) (Tr.node
    (0) .nil (Tr.node (0) branch4501 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (306372549019607843137254901) .nil .nil) (Tr.node (0) branch5454 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4467 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-111408199643493761140819964`. -/
def branch5841 : Tr ℤ :=
  (Tr.node (-111408199643493761140819964) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5842 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-542534722222222222222222222) (Tr.node (-497017892644135188866799204)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) (Tr.node (0)
    branch4528 .nil))) (Tr.node (0) (Tr.node (-500000000000000000000000000) (Tr.node
    (-281848928974069898534385569) .nil .nil) (Tr.node (0) branch5841 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4870 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063494`. -/
def branch5843 : Tr ℤ :=
  (Tr.node (-992063492063492063492063494) (Tr.node (-678294573643410852713178295) (Tr.node
    (347222222222222222222222222) (Tr.node (-254323499491353001017293997) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4732 .nil))) (Tr.node (0) (Tr.node
    (545851528384279475982532751) (Tr.node (270562770562770562770562770) .nil .nil) (Tr.node (0)
    branch5095 .nil)) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0)
    branch4677 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-180766449746926970354302241`. -/
def branch5844 : Tr ℤ :=
  (Tr.node (-180766449746926970354302241) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1002846790890269151138716358`. -/
def branch5845 : Tr ℤ :=
  (Tr.node (1002846790890269151138716358) (Tr.node (578703703703703703703703704) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-336473755047106325706594885) .nil .nil) (Tr.node (0) branch5265
    .nil))) (Tr.node (0) (Tr.node (-372023809523809523809523810) .nil (Tr.node (0) branch5844
    .nil)) (Tr.node (0) (Tr.node (-406504065040650406504065040) .nil .nil) (Tr.node (0)
    branch4874 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-843952604515984797674938522`. -/
def branch5846 : Tr ℤ :=
  (Tr.node (-843952604515984797674938522) (Tr.node (-675154320987654320987654321) (Tr.node
    (385802469135802469135802469) (Tr.node (193798449612403100775193798) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-351617440225035161744022503) .nil .nil) (Tr.node (0) branch5068
    .nil))) (Tr.node (0) (Tr.node (-573394495412844036697247706) (Tr.node
    (-224014336917562724014336917) .nil .nil) (Tr.node (0) branch5653 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-176678445229681978798586572`. -/
def branch5847 : Tr ℤ :=
  (Tr.node (-176678445229681978798586572) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5848 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) (Tr.node
    (263713080168776371308016877) .nil .nil) (Tr.node (0) branch5847 .nil)) (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-554499366286438529784537389) (Tr.node (241779497098646034816247582) .nil .nil) (Tr.node (0)
    branch5458 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4474 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5849 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2232193194751764444497225218) (Tr.node (1866405619930056020281584194)
    (Tr.node (-1075129125724363819601914842) branch5835 branch5645) (Tr.node (0) branch5836
    branch5059)) (Tr.node (0) (Tr.node (1550099206349206349206349208) branch5838 branch5647)
    (Tr.node (0) branch5649 branch5840))) (Tr.node (0) (Tr.node (2196179334242486073676954106)
    (Tr.node (1372801372801372801372801376) branch5842 branch5650) (Tr.node (0) branch5843
    branch5065)) (Tr.node (0) (Tr.node (1780030588624338624338624342) branch5845 branch5267)
    (Tr.node (0) branch5846 branch5848))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-762195121951219512195121954`. -/
def branch5850 : Tr ℤ :=
  (Tr.node (-762195121951219512195121954) (Tr.node (540123456790123456790123457) (Tr.node
    (-493096646942800788954635108) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch5269 .nil)))
    (Tr.node (0) (Tr.node (-408496732026143790849673202) (Tr.node (245098039215686274509803921)
    .nil .nil) (Tr.node (0) branch5392 .nil)) (Tr.node (0) (Tr.node
    (-393700787401574803149606299) .nil .nil) (Tr.node (0) branch4878 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5851 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-739247311827956989247311829) (Tr.node (434027777777777777777777778)
    (Tr.node (-270855904658721560130010834) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-244140625000000000000000000) .nil .nil) (Tr.node (0) branch4528 .nil))) (Tr.node (0)
    (Tr.node (-496031746031746031746031746) .nil (Tr.node (0) branch5461 .nil)) (Tr.node (0)
    (Tr.node (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `864055299539170506912442398`. -/
def branch5852 : Tr ℤ :=
  (Tr.node (864055299539170506912442398) (Tr.node (663481953290870488322717622) (Tr.node
    (469924812030075187969924812) (Tr.node (-162760416666666666666666666) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (320512820512820512820512820) .nil .nil) (Tr.node (0) branch4867
    .nil))) (Tr.node (0) (Tr.node (-516528925619834710743801653) (Tr.node
    (-285714285714285714285714285) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4880
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `925925925925925925925925927`. -/
def branch5853 : Tr ℤ :=
  (Tr.node (925925925925925925925925927) (Tr.node (-564449917898193760262725781) (Tr.node
    (339673913043478260869565217) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) .nil .nil) (Tr.node (0) branch5275
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296559905100830367734282325) .nil .nil) (Tr.node
    (0) branch5660 .nil)) (Tr.node (0) (Tr.node (-425894378194207836456558773) .nil .nil)
    (Tr.node (0) branch4686 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5854 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-600137174211248285322359398) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-331125827814569536423841059) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-505390835579514824797843666) (Tr.node (-192901234567901234567901234) .nil .nil) (Tr.node
    (0) branch5682 .nil)) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) (Tr.node
    (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-872537770128131573914706446`. -/
def branch5855 : Tr ℤ :=
  (Tr.node (-872537770128131573914706446) (Tr.node (738770685579196217494089835) (Tr.node
    (-401498929336188436830835118) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch5278 .nil)))
    (Tr.node (0) (Tr.node (459558823529411764705882353) (Tr.node (283446712018140589569160997)
    .nil .nil) (Tr.node (0) branch5265 .nil)) (Tr.node (0) (Tr.node
    (-288018433179723502304147465) .nil .nil) (Tr.node (0) branch4435 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `150966183574879227053140096`. -/
def branch5856 : Tr ℤ :=
  (Tr.node (150966183574879227053140096) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `979662698412698412698412700`. -/
def branch5857 : Tr ℤ :=
  (Tr.node (979662698412698412698412700) (Tr.node (-642437591776798825256975037) (Tr.node
    (-517598343685300207039337474) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) .nil .nil) (Tr.node (0) branch5280
    .nil))) (Tr.node (0) (Tr.node (-473484848484848484848484848) (Tr.node
    (-288350634371395617070357554) .nil .nil) (Tr.node (0) branch5856 .nil)) (Tr.node (0)
    (Tr.node (357142857142857142857142857) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5858 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2024325864884477973176950226) (Tr.node (-1165655557712087926512877785)
    (Tr.node (1230089836860670194003527340) branch5850 branch5657) (Tr.node (0) branch5659
    branch5851)) (Tr.node (0) (Tr.node (0) branch5852 branch5463) (Tr.node (0) branch5853
    branch5662))) (Tr.node (0) (Tr.node (0) (Tr.node (1345899470899470899470899473) branch5854
    branch5664) (Tr.node (0) branch5855 branch5666)) (Tr.node (0) (Tr.node
    (-1243435970879579902136293116) branch5857 branch5470) (Tr.node (0) branch5668 branch5472))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `133404482390608324439701173`. -/
def branch5859 : Tr ℤ :=
  (Tr.node (133404482390608324439701173) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-750000000000000000000000001`. -/
def branch5860 : Tr ℤ :=
  (Tr.node (-750000000000000000000000001) (Tr.node (616370808678500986193293885) (Tr.node
    (-365497076023391812865497076) (Tr.node (183553597650513950073421439) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) (Tr.node (0) branch5474
    .nil))) (Tr.node (0) (Tr.node (-492125984251968503937007874) (Tr.node
    (-279955207166853303471444568) .nil .nil) (Tr.node (0) branch5859 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4891 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1088514109347442680776014110`. -/
def branch5861 : Tr ℤ :=
  (Tr.node (1088514109347442680776014110) (Tr.node (-659879336349924585218702866) (Tr.node
    (-524109014675052410901467505) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) .nil .nil) (Tr.node (0) branch5285
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (265392781316348195329087048) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) (Tr.node (0) branch4696
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5862 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737847222222222222222222222) (Tr.node (418526785714285714285714286)
    .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch5081 .nil))) (Tr.node (0) (Tr.node
    (476579520697167755991285404) (Tr.node (-313676286072772898368883312) .nil .nil) (Tr.node (0)
    branch5477 .nil)) (Tr.node (0) (Tr.node (-300480769230769230769230769) .nil .nil) (Tr.node
    (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1000330687830687830687830688`. -/
def branch5863 : Tr ℤ :=
  (Tr.node (-1000330687830687830687830688) (Tr.node (-615330520393811533052039382) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (277777777777777777777777777) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-513698630136986301369863013) (Tr.node (-186011904761904761904761904) .nil .nil) (Tr.node
    (0) branch5411 .nil)) (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) (Tr.node
    (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-940527726242011956297670585`. -/
def branch5864 : Tr ℤ :=
  (Tr.node (-940527726242011956297670585) (Tr.node (0) (Tr.node (382653061224489795918367347)
    (Tr.node (192604006163328197226502311) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (336021505376344086021505376) .nil .nil) (Tr.node (0) branch5288 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-263713080168776371308016877) .nil .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-175932441942294159042927515`. -/
def branch5865 : Tr ℤ :=
  (Tr.node (-175932441942294159042927515) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5866 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-812647754137115839243498819) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) (Tr.node (0) branch5865 .nil)) (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) (Tr.node (0) branch4895 .nil))) (Tr.node (0)
    (Tr.node (0) .nil (Tr.node (0) branch5482 .nil)) (Tr.node (0) (Tr.node
    (-476190476190476190476190476) .nil .nil) (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `173130193905817174515235457`. -/
def branch5867 : Tr ℤ :=
  (Tr.node (173130193905817174515235457) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-801282051282051282051282051`. -/
def branch5868 : Tr ℤ :=
  (Tr.node (-801282051282051282051282051) (Tr.node (540123456790123456790123457) (Tr.node
    (-499001996007984031936127744) (Tr.node (-246791707798617966436327739) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (247524752475247524752475247) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-434027777777777777777777777) (Tr.node (-282485875706214689265536723) .nil .nil) (Tr.node
    (0) branch5867 .nil)) (Tr.node (0) (Tr.node (330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-118371212121212121212121212`. -/
def branch5869 : Tr ℤ :=
  (Tr.node (-118371212121212121212121212) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `837053571428571428571428573`. -/
def branch5870 : Tr ℤ :=
  (Tr.node (837053571428571428571428573) (Tr.node (-672043010752688172043010752) (Tr.node
    (449640287769784172661870503) .nil .nil) (Tr.node (0) (Tr.node (-337381916329284750337381916)
    .nil .nil) (Tr.node (0) branch5292 .nil))) (Tr.node (0) (Tr.node
    (-525210084033613445378151261) .nil (Tr.node (0) branch5869 .nil)) (Tr.node (0) (Tr.node
    (-284090909090909090909090909) .nil .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5871 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-581641285956006768189509306) (Tr.node (-413907284768211920529801324)
    (Tr.node (243664717348927875243664717) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4452 .nil))) (Tr.node (0) (Tr.node (576036866359447004608294930) (Tr.node
    (-298685782556750298685782556) .nil .nil) (Tr.node (0) branch4686 .nil)) (Tr.node (0)
    (Tr.node (408496732026143790849673202) .nil .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-176928520877565463552724699`. -/
def branch5872 : Tr ℤ :=
  (Tr.node (-176928520877565463552724699) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5873 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (400641025641025641025641026) (Tr.node
    (207986688851913477537437603) .nil .nil) (Tr.node (0) branch5872 .nil)) (Tr.node (0) (Tr.node
    (-387596899224806201550387596) .nil .nil) (Tr.node (0) branch4900 .nil))) (Tr.node (0)
    (Tr.node (486111111111111111111111112) (Tr.node (295508274231678486997635933) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch4497
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2679197219369289898946877237`. -/
def branch5874 : Tr ℤ :=
  (Tr.node (-2679197219369289898946877237) (Tr.node (2792071297248198229303744524) (Tr.node
    (1919123355526864298794123358) (Tr.node (0) branch5860 branch5671) (Tr.node (0) branch5861
    branch5862)) (Tr.node (0) (Tr.node (-914902998236331569664903003) branch5863 branch5480)
    (Tr.node (0) branch5864 branch5866))) (Tr.node (0) (Tr.node (-1389081782724808695808301086)
    (Tr.node (-1081442797244684037136867329) branch5868 branch5673) (Tr.node (0) branch5674
    branch5088)) (Tr.node (0) (Tr.node (0) branch5870 branch5486) (Tr.node (0) branch5871
    branch5873))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-976562500000000000000000001`. -/
def branch5875 : Tr ℤ :=
  (Tr.node (-976562500000000000000000001) (Tr.node (625000000000000000000000000) (Tr.node
    (370919881305637982195845697) .nil .nil) (Tr.node (0) (Tr.node (308641975308641975308641975)
    .nil .nil) (Tr.node (0) branch5295 .nil))) (Tr.node (0) (Tr.node
    (452898550724637681159420290) .nil (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node
    (-394944707740916271721958925) .nil .nil) (Tr.node (0) branch4829 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1088514109347442680776014111`. -/
def branch5876 : Tr ℤ :=
  (Tr.node (1088514109347442680776014111) (Tr.node (0) (Tr.node (378024193548387096774193548)
    (Tr.node (-175070028011204481792717086) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) (Tr.node (0) branch5297 .nil))) (Tr.node (0)
    (Tr.node (473484848484848484848484849) (Tr.node (277777777777777777777777777) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4710 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5877 : Tr ℤ :=
  (Tr.node (0) (Tr.node (682043650793650793650793652) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-375939849624060150375939849) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-518979833926453143534994070) (Tr.node (-205592105263157894736842105) .nil .nil) (Tr.node
    (0) branch5223 .nil)) (Tr.node (0) (Tr.node (438596491228070175438596491) .nil .nil) (Tr.node
    (0) branch4501 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-722789115646258503401360546`. -/
def branch5878 : Tr ℤ :=
  (Tr.node (-722789115646258503401360546) (Tr.node (0) (Tr.node (-385802469135802469135802469)
    (Tr.node (-249750249750249750249750249) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4445 .nil))) (Tr.node (0) (Tr.node (-469924812030075187969924812) (Tr.node
    (-286368843069873997709049255) .nil .nil) (Tr.node (0) branch4724 .nil)) (Tr.node (0)
    (Tr.node (-405186385737439222042139384) .nil .nil) (Tr.node (0) branch4905 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1142897635244574020084224169`. -/
def branch5879 : Tr ℤ :=
  (Tr.node (1142897635244574020084224169) (Tr.node (516141141141141141141141143) .nil (Tr.node
    (0) (Tr.node (-350631136044880785413744740) .nil .nil) (Tr.node (0) branch5095 .nil)))
    (Tr.node (0) (Tr.node (473484848484848484848484849) (Tr.node (-208333333333333333333333333)
    .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-427350427350427350427350427) .nil .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `132275132275132275132275132`. -/
def branch5880 : Tr ℤ :=
  (Tr.node (132275132275132275132275132) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5881 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-836374695863746958637469586) (Tr.node (-477099236641221374045801526)
    (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0) branch5880 .nil)) (Tr.node
    (0) (Tr.node (-239463601532567049808429118) .nil .nil) (Tr.node (0) branch4907 .nil)))
    (Tr.node (0) (Tr.node (588512241054613935969868173) (Tr.node (297619047619047619047619047)
    .nil .nil) (Tr.node (0) branch5491 .nil)) (Tr.node (0) (Tr.node
    (-479846449136276391554702495) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5882 : Tr ℤ :=
  (Tr.node (0) (Tr.node (912800687285223367697594502) (Tr.node (407608695652173913043478261)
    (Tr.node (205254515599343185550082101) .nil .nil) (Tr.node (0) branch5640 .nil)) (Tr.node (0)
    (Tr.node (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-534188034188034188034188035) (Tr.node (307125307125307125307125307) .nil .nil) (Tr.node (0)
    branch5493 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-181554103122730573710965867`. -/
def branch5883 : Tr ℤ :=
  (Tr.node (-181554103122730573710965867) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5884 : Tr ℤ :=
  (Tr.node (0) (Tr.node (607638888888888888888888889) (Tr.node (389408099688473520249221183) .nil
    .nil) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (496031746031746031746031746) (Tr.node (216637781629116117850953206) .nil .nil)
    (Tr.node (0) branch5883 .nil)) (Tr.node (0) (Tr.node (341530054644808743169398907) .nil .nil)
    (Tr.node (0) branch4713 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5885 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555557) (Tr.node (0) (Tr.node
    (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (356125356125356125356125356) .nil .nil) (Tr.node (0) branch4867 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333334) .nil (Tr.node (0) branch4959 .nil)) (Tr.node (0)
    (Tr.node (425170068027210884353741496) .nil .nil) (Tr.node (0) branch4335 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5886 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3757414482100965257780286006) (Tr.node (0) (Tr.node
    (-1005552074631021999443052075) branch5875 branch5679) (Tr.node (0) branch5876 branch5877))
    (Tr.node (0) (Tr.node (-1131194347657762291908633375) branch5878 branch5300) (Tr.node (0)
    branch5879 branch5881))) (Tr.node (0) (Tr.node (-1612855593930196946276043452) (Tr.node
    (-1818783068783068783068783071) branch5303 branch5683) (Tr.node (0) branch5685 branch5882))
    (Tr.node (0) (Tr.node (-1146619418150518628987528513) branch5884 branch5495) (Tr.node (0)
    branch5688 branch5885))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `164581961816984858459512837`. -/
def branch5887 : Tr ℤ :=
  (Tr.node (164581961816984858459512837) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-735294117647058823529411765`. -/
def branch5888 : Tr ℤ :=
  (Tr.node (-735294117647058823529411765) (Tr.node (-570776255707762557077625571) (Tr.node
    (406504065040650406504065040) (Tr.node (-244259892525647288715192965) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4584 .nil))) (Tr.node (0) (Tr.node
    (-422297297297297297297297297) (Tr.node (-279173646007816862088218872) .nil .nil) (Tr.node
    (0) branch5887 .nil)) (Tr.node (0) (Tr.node (-390930414386239249413604378) .nil .nil)
    (Tr.node (0) branch4914 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-181752090149036713922210105`. -/
def branch5889 : Tr ℤ :=
  (Tr.node (-181752090149036713922210105) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1081194196428571428571428573`. -/
def branch5890 : Tr ℤ :=
  (Tr.node (1081194196428571428571428573) (Tr.node (607638888888888888888888889) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (319284802043422733077905491) .nil .nil) (Tr.node (0) branch5309 .nil))) (Tr.node (0)
    (Tr.node (443262411347517730496453901) (Tr.node (217013888888888888888888888) .nil .nil)
    (Tr.node (0) branch5889 .nil)) (Tr.node (0) (Tr.node (359195402298850574712643678) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `96450617283950617283950617`. -/
def branch5891 : Tr ℤ :=
  (Tr.node (96450617283950617283950617) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1003086419753086419753086421`. -/
def branch5892 : Tr ℤ :=
  (Tr.node (1003086419753086419753086421) (Tr.node (-578703703703703703703703704) (Tr.node
    (440140845070422535211267605) (Tr.node (-173611111111111111111111111) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (276854928017718715393133997) .nil .nil) (Tr.node (0) branch5312
    .nil))) (Tr.node (0) (Tr.node (469924812030075187969924812) (Tr.node
    (-284252416145537237066515065) .nil .nil) (Tr.node (0) branch5891 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4609 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-910951382649495857043026857`. -/
def branch5893 : Tr ℤ :=
  (Tr.node (-910951382649495857043026857) (Tr.node (-702811244979919678714859438) (Tr.node
    (378787878787878787878787879) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-294985250737463126843657817) .nil .nil) (Tr.node (0) branch5693 .nil))
    (Tr.node (0) (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch4722
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-175623463294696171408500175`. -/
def branch5894 : Tr ℤ :=
  (Tr.node (-175623463294696171408500175) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5895 : Tr ℤ :=
  (Tr.node (0) (Tr.node (922309027777777777777777779) (Tr.node (-469336670838548185231539424)
    .nil (Tr.node (0) branch5894 .nil)) (Tr.node (0) (Tr.node (-381388253241800152555301296) .nil
    .nil) (Tr.node (0) branch4642 .nil))) (Tr.node (0) (Tr.node (-488281250000000000000000000)
    (Tr.node (295159386068476977567886658) .nil .nil) (Tr.node (0) branch5501 .nil)) (Tr.node (0)
    (Tr.node (-328947368421052631578947368) .nil .nil) (Tr.node (0) branch4517 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `171821305841924398625429553`. -/
def branch5896 : Tr ℤ :=
  (Tr.node (171821305841924398625429553) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5897 : Tr ℤ :=
  (Tr.node (0) (Tr.node (552398989898989898989898990) (Tr.node (-336021505376344086021505376)
    (Tr.node (236742424242424242424242424) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-329163923633969716919025674) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (468750000000000000000000000) .nil (Tr.node (0) branch5896 .nil)) (Tr.node (0) .nil (Tr.node
    (0) branch4918 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-986394557823129251700680273`. -/
def branch5898 : Tr ℤ :=
  (Tr.node (-986394557823129251700680273) (Tr.node (-620039682539682539682539683) (Tr.node
    (-297619047619047619047619047) .nil .nil) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) (Tr.node (0) branch5316 .nil))) (Tr.node (0)
    (Tr.node (-545851528384279475982532751) (Tr.node (267094017094017094017094017) .nil .nil)
    (Tr.node (0) branch5695 .nil)) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil
    .nil) (Tr.node (0) branch4413 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5899 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil) (Tr.node (0) branch5114
    .nil))) (Tr.node (0) (Tr.node (-521765056648777579010137150) (Tr.node
    (-196540880503144654088050314) .nil .nil) (Tr.node (0) branch4929 .nil)) (Tr.node (0)
    (Tr.node (-466853408029878618113912231) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `892857142857142857142857144`. -/
def branch5900 : Tr ℤ :=
  (Tr.node (892857142857142857142857144) (Tr.node (0) (Tr.node (-512820512820512820512820512)
    (Tr.node (218531468531468531468531468) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (252016129032258064516129032) .nil .nil) (Tr.node (0) branch5318 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (-220458553791887125220458553) .nil .nil)
    (Tr.node (0) branch4938 .nil)) (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1384755291005291005291005293`. -/
def branch5901 : Tr ℤ :=
  (Tr.node (-1384755291005291005291005293) (Tr.node (-574352548036758563074352548) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (292397660818713450292397660) .nil .nil) (Tr.node (0) branch4966
    .nil))) (Tr.node (0) (Tr.node (-434027777777777777777777778) .nil (Tr.node (0) branch5095
    .nil)) (Tr.node (0) (Tr.node (-428449014567266495287060839) .nil .nil) (Tr.node (0)
    branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2235797894304645501789024722`. -/
def branch5902 : Tr ℤ :=
  (Tr.node (-2235797894304645501789024722) (Tr.node (-2017106837793070690304286630) (Tr.node (0)
    (Tr.node (1230089836860670194003527338) branch5888 branch5690) (Tr.node (0) branch5890
    branch5500)) (Tr.node (0) (Tr.node (0) branch5892 branch5692) (Tr.node (0) branch5893
    branch5895))) (Tr.node (0) (Tr.node (2052640300398683250975271354) (Tr.node
    (1413690476190476190476190477) branch5897 branch5503) (Tr.node (0) branch5898 branch5899))
    (Tr.node (0) (Tr.node (-1306007635121559172192083586) branch5900 branch5507) (Tr.node (0)
    branch5901 branch5509))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `133547008547008547008547008`. -/
def branch5903 : Tr ℤ :=
  (Tr.node (133547008547008547008547008) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `694444444444444444444444446`. -/
def branch5904 : Tr ℤ :=
  (Tr.node (694444444444444444444444446) (Tr.node (-612745098039215686274509803) (Tr.node
    (-492610837438423645320197044) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    .nil .nil) (Tr.node (0) branch5511 .nil))) (Tr.node (0) (Tr.node
    (469924812030075187969924812) (Tr.node (-217013888888888888888888888) .nil .nil) (Tr.node (0)
    branch5903 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4926 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5905 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-325520833333333333333333333) (Tr.node
    (202922077922077922077922077) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (351617440225035161744022503) .nil .nil) (Tr.node (0) branch4918 .nil))) (Tr.node (0)
    (Tr.node (467414529914529914529914531) (Tr.node (-314267756128221244500314267) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1054067460317460317460317461`. -/
def branch5906 : Tr ℤ :=
  (Tr.node (-1054067460317460317460317461) (Tr.node (-619249823071479122434536448) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5325 .nil))) (Tr.node (0) (Tr.node
    (-515818431911966987620357634) .nil (Tr.node (0) branch4724 .nil)) (Tr.node (0) (Tr.node
    (-403551251008878127522195318) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1178075396825396825396825399`. -/
def branch5907 : Tr ℤ :=
  (Tr.node (1178075396825396825396825399) (Tr.node (651041666666666666666666667) (Tr.node
    (372023809523809523809523810) (Tr.node (137061403508771929824561403) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil .nil) (Tr.node (0) branch5327
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-296384113811499703615886188) .nil .nil) (Tr.node
    (0) branch5705 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `153940886699507389162561576`. -/
def branch5908 : Tr ℤ :=
  (Tr.node (153940886699507389162561576) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5909 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-821385902031063321385902032) (Tr.node (-434027777777777777777777777)
    (Tr.node (260416666666666666666666666) .nil .nil) (Tr.node (0) branch5908 .nil)) (Tr.node (0)
    (Tr.node (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-545171339563862928348909658) (Tr.node (240384615384615384615384615) .nil .nil) (Tr.node (0)
    branch5515 .nil)) (Tr.node (0) (Tr.node (-372023809523809523809523809) .nil .nil) (Tr.node
    (0) branch4526 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-179147259046936581870297384`. -/
def branch5910 : Tr ℤ :=
  (Tr.node (-179147259046936581870297384) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-811688311688311688311688313`. -/
def branch5911 : Tr ℤ :=
  (Tr.node (-811688311688311688311688313) (Tr.node (520833333333333333333333334) (Tr.node
    (-500500500500500500500500500) (Tr.node (205761316872427983539094650) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) (Tr.node (0) branch5329
    .nil))) (Tr.node (0) (Tr.node (0) (Tr.node (-282965478211658177702320316) .nil .nil) (Tr.node
    (0) branch5910 .nil)) (Tr.node (0) (Tr.node (368188512518409425625920471) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5912 : Tr ℤ :=
  (Tr.node (0) (Tr.node (716145833333333333333333334) (Tr.node (-464684014869888475836431227)
    (Tr.node (238549618320610687022900763) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4929 .nil))) (Tr.node (0) (Tr.node (566123188405797101449275362) (Tr.node
    (306372549019607843137254901) .nil .nil) (Tr.node (0) branch5518 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1003453850676072898295120519`. -/
def branch5913 : Tr ℤ :=
  (Tr.node (-1003453850676072898295120519) (Tr.node (530478395061728395061728397) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) (Tr.node (0) branch5132 .nil))) (Tr.node (0)
    (Tr.node (578703703703703703703703703) (Tr.node (276854928017718715393133997) .nil .nil)
    (Tr.node (0) branch5116 .nil)) (Tr.node (0) (Tr.node (376506024096385542168674698) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `147492625368731563421828908`. -/
def branch5914 : Tr ℤ :=
  (Tr.node (147492625368731563421828908) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5915 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-483870967741935483870967742) (Tr.node
    (-189393939393939393939393939) .nil .nil) (Tr.node (0) branch5914 .nil)) (Tr.node (0)
    (Tr.node (372023809523809523809523809) .nil .nil) (Tr.node (0) branch4933 .nil))) (Tr.node
    (0) (Tr.node (522700119474313022700119475) (Tr.node (269687162891046386192017259) .nil .nil)
    (Tr.node (0) branch5338 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5916 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1312811988649309223471902900) (Tr.node
    (1269841269841269841269841272) branch5904 branch5702) (Tr.node (0) branch5704 branch5905))
    (Tr.node (0) (Tr.node (-946451377485860244480934139) branch5906 branch5513) (Tr.node (0)
    branch5907 branch5909))) (Tr.node (0) (Tr.node (2304426164488812213436868056) (Tr.node
    (1405816956412194507432602673) branch5911 branch5517) (Tr.node (0) branch5708 branch5912))
    (Tr.node (0) (Tr.node (1751476129560011138958507385) branch5520 branch5522) (Tr.node (0)
    branch5913 branch5915))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `930059523809523809523809525`. -/
def branch5917 : Tr ℤ :=
  (Tr.node (930059523809523809523809525) (Tr.node (-575279421433267587113740960) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-326583932070542129327237099) .nil .nil) (Tr.node (0) branch4914
    .nil))) (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) branch5325 .nil)) (Tr.node (0) (Tr.node
    (-392156862745098039215686274) .nil .nil) (Tr.node (0) branch4936 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-923096511331805449452508277`. -/
def branch5918 : Tr ℤ :=
  (Tr.node (-923096511331805449452508277) (Tr.node (-694444444444444444444444444) (Tr.node
    (496031746031746031746031746) (Tr.node (189393939393939393939393939) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) (Tr.node (0) branch4749
    .nil))) (Tr.node (0) (Tr.node (488281250000000000000000000) (Tr.node
    (-220458553791887125220458553) .nil .nil) (Tr.node (0) branch5713 .nil)) (Tr.node (0) .nil
    (Tr.node (0) branch4746 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-179920834832673623605613530`. -/
def branch5919 : Tr ℤ :=
  (Tr.node (-179920834832673623605613530) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `632440476190476190476190478`. -/
def branch5920 : Tr ℤ :=
  (Tr.node (632440476190476190476190478) (Tr.node (563063063063063063063063064) (Tr.node
    (-506585612968591691995947315) (Tr.node (-248632521133764296369965191) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch5336 .nil))) (Tr.node (0) (Tr.node
    (512295081967213114754098360) .nil (Tr.node (0) branch5919 .nil)) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4938 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-109649122807017543859649122`. -/
def branch5921 : Tr ℤ :=
  (Tr.node (-109649122807017543859649122) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5922 : Tr ℤ :=
  (Tr.node (0) (Tr.node (913742690058479532163742690) (Tr.node (411184210526315789473684211)
    (Tr.node (-274876305662451896646509070) .nil .nil) (Tr.node (0) branch5921 .nil)) (Tr.node
    (0) (Tr.node (-262605042016806722689075630) .nil .nil) (Tr.node (0) branch4609 .nil)))
    (Tr.node (0) (Tr.node (578703703703703703703703704) .nil (Tr.node (0) branch5532 .nil))
    (Tr.node (0) (Tr.node (434027777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1116071428571428571428571430`. -/
def branch5923 : Tr ℤ :=
  (Tr.node (1116071428571428571428571430) (Tr.node (-683060109289617486338797814) (Tr.node
    (-399361022364217252396166134) .nil .nil) (Tr.node (0) (Tr.node (258264462809917355371900826)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (372023809523809523809523809) (Tr.node
    (-292911540714704159343878148) .nil .nil) (Tr.node (0) branch5719 .nil)) (Tr.node (0)
    (Tr.node (-418410041841004184100418410) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5924 : Tr ℤ :=
  (Tr.node (0) (Tr.node (885416666666666666666666667) (Tr.node (-462392108508014796547472256)
    (Tr.node (204248366013071895424836601) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-525525525525525525525525525) (Tr.node (-248015873015873015873015873) .nil .nil) (Tr.node
    (0) branch5536 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4542 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-862167408929998858056412015`. -/
def branch5925 : Tr ℤ :=
  (Tr.node (-862167408929998858056412015) (Tr.node (670770202020202020202020202) .nil (Tr.node
    (0) (Tr.node (-352360817477096546863988724) .nil .nil) (Tr.node (0) branch5146 .nil)))
    (Tr.node (0) (Tr.node (-576036866359447004608294931) (Tr.node (280583613916947250280583613)
    .nil .nil) (Tr.node (0) branch5721 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-176865935620799434029006013`. -/
def branch5926 : Tr ℤ :=
  (Tr.node (-176865935620799434029006013) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5927 : Tr ℤ :=
  (Tr.node (0) (Tr.node (779478458049886621315192745) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) .nil .nil) (Tr.node (0) branch5926 .nil)) (Tr.node (0)
    (Tr.node (370370370370370370370370370) .nil .nil) (Tr.node (0) branch4945 .nil))) (Tr.node
    (0) (Tr.node (-520833333333333333333333333) (Tr.node (242248062015503875968992248) .nil .nil)
    (Tr.node (0) branch4749 .nil)) (Tr.node (0) (Tr.node (-483091787439613526570048309) .nil
    .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4526232129554812104759450458`. -/
def branch5928 : Tr ℤ :=
  (Tr.node (4526232129554812104759450458) (Tr.node (-1698008576438888858140656205) (Tr.node (0)
    (Tr.node (0) branch5917 branch5712) (Tr.node (0) branch5918 branch5529)) (Tr.node (0)
    (Tr.node (-904849119134833420547706266) branch5920 branch5530) (Tr.node (0) branch5715
    branch5922))) (Tr.node (0) (Tr.node (2191875484153393241948490502) (Tr.node
    (1410934744268077601410934748) branch5534 branch5718) (Tr.node (0) branch5923 branch5924))
    (Tr.node (0) (Tr.node (-1200222779170147591200222780) branch4943 branch5538) (Tr.node (0)
    branch5925 branch5927))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `921201814058956916099773244`. -/
def branch5929 : Tr ℤ :=
  (Tr.node (921201814058956916099773244) (Tr.node (-584502338009352037408149633) (Tr.node
    (473484848484848484848484848) (Tr.node (227479526842584167424931756) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (173611111111111111111111111) .nil .nil) (Tr.node (0) branch5344
    .nil))) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (-281056773468240584598088813) .nil .nil) (Tr.node (0) branch5338 .nil)) (Tr.node (0)
    (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `135281385281385281385281385`. -/
def branch5930 : Tr ℤ :=
  (Tr.node (135281385281385281385281385) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-719363574813811780636425189`. -/
def branch5931 : Tr ℤ :=
  (Tr.node (-719363574813811780636425189) (Tr.node (667735042735042735042735043) (Tr.node
    (480769230769230769230769230) .nil .nil) (Tr.node (0) (Tr.node (306372549019607843137254901)
    .nil .nil) (Tr.node (0) branch4675 .nil))) (Tr.node (0) (Tr.node (0) (Tr.node
    (250000000000000000000000000) .nil .nil) (Tr.node (0) branch5930 .nil)) (Tr.node (0) (Tr.node
    (303398058252427184466019417) .nil .nil) (Tr.node (0) branch4949 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-815246733614080552856063062`. -/
def branch5932 : Tr ℤ :=
  (Tr.node (-815246733614080552856063062) (Tr.node (-651041666666666666666666667) (Tr.node
    (390625000000000000000000000) (Tr.node (-257864878803506962351727694) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (568181818181818181818181818) (Tr.node (247279920870425321463897131)
    .nil .nil) (Tr.node (0) branch5730 .nil)) (Tr.node (0) (Tr.node
    (-426985482493595217762596071) .nil .nil) (Tr.node (0) branch4759 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-176366843033509700176366843`. -/
def branch5933 : Tr ℤ :=
  (Tr.node (-176366843033509700176366843) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5934 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) .nil .nil)
    (Tr.node (0) branch5933 .nil)) (Tr.node (0) .nil (Tr.node (0) branch4951 .nil))) (Tr.node (0)
    (Tr.node (-549278091650973006905210296) (Tr.node (-321543408360128617363344051) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch4555
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-179404377466810190168640114`. -/
def branch5935 : Tr ℤ :=
  (Tr.node (-179404377466810190168640114) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1027960526315789473684210527`. -/
def branch5936 : Tr ℤ :=
  (Tr.node (1027960526315789473684210527) (Tr.node (644329896907216494845360825) (Tr.node (0)
    (Tr.node (226449275362318840579710144) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) .nil .nil) (Tr.node (0) branch5351 .nil))) (Tr.node (0)
    (Tr.node (442216981132075471698113208) .nil (Tr.node (0) branch5935 .nil)) (Tr.node (0)
    (Tr.node (384024577572964669738863287) .nil .nil) (Tr.node (0) branch4953 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch5937 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-402792696025778732545649839) (Tr.node
    (191717791411042944785276073) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (288350634371395617070357554) .nil .nil) (Tr.node (0) branch5354 .nil))) (Tr.node (0)
    (Tr.node (520833333333333333333333333) (Tr.node (284090909090909090909090909) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) (Tr.node (0) branch4762
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `158629441624365482233502538`. -/
def branch5938 : Tr ℤ :=
  (Tr.node (158629441624365482233502538) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-778388278388278388278388280`. -/
def branch5939 : Tr ℤ :=
  (Tr.node (-778388278388278388278388280) (Tr.node (600137174211248285322359398) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) (Tr.node (0) branch4959 .nil))) (Tr.node (0)
    (Tr.node (0) (Tr.node (-288850375505488157134604274) .nil .nil) (Tr.node (0) branch5938
    .nil)) (Tr.node (0) (Tr.node (-410172272354388843314191960) .nil .nil) (Tr.node (0)
    branch4764 .nil))))

end TernaryGoldbach.MinorArcs.SmallG2
