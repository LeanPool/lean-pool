/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup004
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup005
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1736111111111111111111111112`. -/
def branch3240 : Tr ℤ :=
  (Tr.node (1736111111111111111111111112) (Tr.node (762195121951219512195121951) (Tr.node
    (407166123778501628664495114) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-753012048192771084337349397) .nil .nil) (Tr.node (0) (Tr.node
    (-425170068027210884353741496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1257183908045977011494252873`. -/
def branch3241 : Tr ℤ :=
  (Tr.node (-1257183908045977011494252873) (Tr.node (0) (Tr.node (-500000000000000000000000000)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-672043010752688172043010752) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1531862745098039215686274511`. -/
def branch3242 : Tr ℤ :=
  (Tr.node (1531862745098039215686274511) (Tr.node (0) (Tr.node (-534188034188034188034188034)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-419463087248322147651006711) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch3243 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-1096491228070175438596491228) .nil .nil)
    (Tr.node (0) (Tr.node (-702247191011235955056179775) .nil .nil) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1685049019607843137254901963`. -/
def branch3244 : Tr ℤ :=
  (Tr.node (-1685049019607843137254901963) (Tr.node (0) (Tr.node (510204081632653061224489795)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-548245614035087719298245614) .nil .nil) (Tr.node (0)
    (Tr.node (322997416020671834625322997) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3245 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3056752782629975612431752783) (Tr.node (2947472848788638262322472849)
    (Tr.node (-1909722222222222222222222223) branch2981 branch3114) (Tr.node (0) branch3238
    branch3115)) (Tr.node (0) (Tr.node (0) branch3239 branch2863) (Tr.node (0) branch3240
    branch2984))) (Tr.node (0) (Tr.node (-2058531746031746031746031749) (Tr.node (0) branch3241
    branch3118) (Tr.node (0) branch3242 branch3119)) (Tr.node (0) (Tr.node
    (2645502645502645502645502646) branch3243 branch3120) (Tr.node (0) branch3244 branch2988))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3246 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1126126126126126126126126126) .nil .nil) (Tr.node (0) (Tr.node
    (-714285714285714285714285714) .nil .nil) (Tr.node (0) (Tr.node
    (-412541254125412541254125412) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1325757575757575757575757576`. -/
def branch3247 : Tr ℤ :=
  (Tr.node (-1325757575757575757575757576) (Tr.node (786163522012578616352201257) .nil .nil)
    (Tr.node (0) (Tr.node (-520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node
    (301204819277108433734939759) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1469017094017094017094017095`. -/
def branch3248 : Tr ℤ :=
  (Tr.node (-1469017094017094017094017095) (Tr.node (-910194174757281553398058252) (Tr.node
    (-541125541125541125541125541) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (369822485207100591715976331)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1318565400843881856540084388`. -/
def branch3249 : Tr ℤ :=
  (Tr.node (1318565400843881856540084388) (Tr.node (-1016260162601626016260162601) .nil .nil)
    (Tr.node (0) (Tr.node (-496031746031746031746031746) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3250 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-531914893617021276595744680) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-730994152046783625730994152) .nil .nil) (Tr.node (0) (Tr.node
    (313283208020050125313283208) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1279239766081871345029239766`. -/
def branch3251 : Tr ℤ :=
  (Tr.node (1279239766081871345029239766) (Tr.node (-1086956521739130434782608695) (Tr.node
    (490196078431372549019607843) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (338753387533875338753387533) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3252 : Tr ℤ :=
  (Tr.node (0) (Tr.node (822368421052631578947368421) .nil .nil) (Tr.node (0) (Tr.node
    (-766871165644171779141104294) .nil .nil) (Tr.node (0) (Tr.node (396825396825396825396825396)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4350997692049228325878204852`. -/
def branch3253 : Tr ℤ :=
  (Tr.node (-4350997692049228325878204852) (Tr.node (4416950414757432301291950418) (Tr.node
    (2918320105820105820105820106) (Tr.node (1636904761904761904761904763) branch2990 branch2869)
    (Tr.node (0) branch3246 branch3122)) (Tr.node (0) (Tr.node (2232142857142857142857142859)
    branch3247 branch3124) (Tr.node (0) branch3248 branch3126))) (Tr.node (0) (Tr.node
    (3386243386243386243386243390) (Tr.node (2051767676767676767676767678) branch3249 branch3127)
    (Tr.node (0) branch3250 branch3128)) (Tr.node (0) (Tr.node (-2271303258145363408521303258)
    branch3251 branch3129) (Tr.node (0) branch3252 branch2993))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1195355191256830601092896175`. -/
def branch3254 : Tr ℤ :=
  (Tr.node (-1195355191256830601092896175) .nil (Tr.node (0) (Tr.node
    (-661375661375661375661375661) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1620370370370370370370370371`. -/
def branch3255 : Tr ℤ :=
  (Tr.node (-1620370370370370370370370371) (Tr.node (1050420168067226890756302521) (Tr.node
    (438596491228070175438596491) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (541125541125541125541125541) .nil .nil) (Tr.node (0) (Tr.node (396825396825396825396825396)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3256 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604938) (Tr.node (382262996941896024464831804)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-690607734806629834254143646) .nil .nil) (Tr.node (0)
    (Tr.node (353107344632768361581920903) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1736111111111111111111111111`. -/
def branch3257 : Tr ℤ :=
  (Tr.node (1736111111111111111111111111) (Tr.node (925925925925925925925925925) (Tr.node
    (-545851528384279475982532751) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-757575757575757575757575757) .nil .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1736111111111111111111111112`. -/
def branch3258 : Tr ℤ :=
  (Tr.node (-1736111111111111111111111112) (Tr.node (0) (Tr.node (484496124031007751937984496)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-432525951557093425605536332) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3259 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5409223747850051512433273292) (Tr.node (-2204479548229548229548229552)
    (Tr.node (-2170138888888888888888888889) branch3254 branch3131) (Tr.node (0) branch3255
    branch2761)) (Tr.node (0) (Tr.node (-1806972789115646258503401361) branch3256 branch3132)
    (Tr.node (0) branch3257 branch2998))) (Tr.node (0) (Tr.node (-2865961199294532627865961200)
    (Tr.node (-1875000000000000000000000001) branch2999 branch3133) (Tr.node (0) branch3134
    branch3135)) (Tr.node (0) (Tr.node (0) branch3000 branch3136) (Tr.node (0) branch3258
    branch3002))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1535087719298245614035087720`. -/
def branch3260 : Tr ℤ :=
  (Tr.node (-1535087719298245614035087720) (Tr.node (0) (Tr.node (434027777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (672043010752688172043010752) .nil .nil) (Tr.node (0)
    (Tr.node (308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1313813813813813813813813814`. -/
def branch3261 : Tr ℤ :=
  (Tr.node (-1313813813813813813813813814) (Tr.node (868055555555555555555555555) (Tr.node
    (-505050505050505050505050505) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3262 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-905797101449275362318840579) (Tr.node (404530744336569579288025889)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (686813186813186813186813186) .nil .nil) (Tr.node (0)
    (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1317049808429118773946360154`. -/
def branch3263 : Tr ℤ :=
  (Tr.node (-1317049808429118773946360154) (Tr.node (-1162790697674418604651162790) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (545851528384279475982532751) .nil .nil) (Tr.node (0) (Tr.node (347222222222222222222222222)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1509661835748792270531400966`. -/
def branch3264 : Tr ℤ :=
  (Tr.node (1509661835748792270531400966) (Tr.node (992063492063492063492063492) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node
    (-406504065040650406504065040) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3265 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2901350598719019771651350603) (Tr.node (2666761148904006046863189722)
    (Tr.node (-1818783068783068783068783069) branch2768 branch3138) (Tr.node (0) branch3260
    branch3139)) (Tr.node (0) (Tr.node (1791225749559082892416225751) branch3261 branch3141)
    (Tr.node (0) branch3262 branch2888))) (Tr.node (0) (Tr.node (3521825396825396825396825397)
    (Tr.node (2111486486486486486486486487) branch3007 branch3142) (Tr.node (0) branch3263
    branch3143)) (Tr.node (0) (Tr.node (2449156746031746031746031748) branch3264 branch3144)
    (Tr.node (0) branch3010 branch2773))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1185636856368563685636856370`. -/
def branch3266 : Tr ℤ :=
  (Tr.node (-1185636856368563685636856370) (Tr.node (925925925925925925925925925) (Tr.node
    (-493096646942800788954635108) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3267 : Tr ℤ :=
  (Tr.node (0) .nil (Tr.node (0) (Tr.node (675675675675675675675675675) .nil .nil) (Tr.node (0)
    (Tr.node (-414593698175787728026533996) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1364087301587301587301587302`. -/
def branch3268 : Tr ℤ :=
  (Tr.node (1364087301587301587301587302) (Tr.node (-923645320197044334975369458) (Tr.node
    (452898550724637681159420289) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (-425894378194207836456558773) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1380522088353413654618473897`. -/
def branch3269 : Tr ℤ :=
  (Tr.node (-1380522088353413654618473897) (Tr.node (886524822695035460992907801) (Tr.node
    (-535331905781584582441113490) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (612745098039215686274509803) .nil .nil) (Tr.node (0) (Tr.node (-288018433179723502304147465)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1562500000000000000000000000`. -/
def branch3270 : Tr ℤ :=
  (Tr.node (1562500000000000000000000000) (Tr.node (-1101321585903083700440528634) (Tr.node
    (-517598343685300207039337474) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) .nil .nil) (Tr.node (0) (Tr.node (357142857142857142857142857)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1967592592592592592592592593`. -/
def branch3271 : Tr ℤ :=
  (Tr.node (1967592592592592592592592593) (Tr.node (892857142857142857142857143) (Tr.node
    (415282392026578073089700996) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-773993808049535603715170278) .nil .nil) (Tr.node (0) (Tr.node (359195402298850574712643678)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3272 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3977430951115161641477430955) (Tr.node (-2122832157554379776601998827)
    (Tr.node (2170138888888888888888888890) branch3266 branch3146) (Tr.node (0) branch3267
    branch3147)) (Tr.node (0) (Tr.node (0) branch3148 branch3149) (Tr.node (0) branch3268
    branch3016))) (Tr.node (0) (Tr.node (0) (Tr.node (2083333333333333333333333334) branch3017
    branch3150) (Tr.node (0) branch3269 branch3151)) (Tr.node (0) (Tr.node
    (-2069160997732426303854875286) branch3270 branch2543) (Tr.node (0) branch3271 branch3019))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1166666666666666666666666667`. -/
def branch3273 : Tr ℤ :=
  (Tr.node (-1166666666666666666666666667) (Tr.node (739644970414201183431952662) (Tr.node
    (-365497076023391812865497076) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-656167979002624671916010498) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1350308641975308641975308642`. -/
def branch3274 : Tr ℤ :=
  (Tr.node (1350308641975308641975308642) (Tr.node (-1131221719457013574660633484) (Tr.node
    (-524109014675052410901467505) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1388888888888888888888888888`. -/
def branch3275 : Tr ℤ :=
  (Tr.node (-1388888888888888888888888888) (Tr.node (-1054852320675105485232067510) .nil .nil)
    (Tr.node (0) (Tr.node (-684931506849315068493150684) .nil .nil) (Tr.node (0) (Tr.node
    (372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1488095238095238095238095239`. -/
def branch3276 : Tr ℤ :=
  (Tr.node (-1488095238095238095238095239) (Tr.node (0) (Tr.node (510204081632653061224489795)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-263713080168776371308016877) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1246438746438746438746438746`. -/
def branch3277 : Tr ℤ :=
  (Tr.node (-1246438746438746438746438746) (Tr.node (925925925925925925925925925) (Tr.node
    (-499001996007984031936127744) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-434027777777777777777777777) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1553362573099415204678362573`. -/
def branch3278 : Tr ℤ :=
  (Tr.node (1553362573099415204678362573) (Tr.node (1096491228070175438596491228) .nil .nil)
    (Tr.node (0) (Tr.node (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (-325520833333333333333333333) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1302083333333333333333333334`. -/
def branch3279 : Tr ℤ :=
  (Tr.node (1302083333333333333333333334) (Tr.node (-672043010752688172043010752) (Tr.node
    (449640287769784172661870503) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-700280112044817927170868347) .nil .nil) (Tr.node (0) (Tr.node
    (-284090909090909090909090909) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3280 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-951776649746192893401015228) (Tr.node (-551876379690949227373068432)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (576036866359447004608294930) .nil .nil) (Tr.node (0)
    (Tr.node (408496732026143790849673202) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-5059577508806457601595351099`. -/
def branch3281 : Tr ℤ :=
  (Tr.node (-5059577508806457601595351099) (Tr.node (4506511702235386445912761707) (Tr.node
    (2749531525573192239858906526) (Tr.node (0) branch3273 branch3153) (Tr.node (0) branch3274
    branch3154)) (Tr.node (0) (Tr.node (-1686507936507936507936507940) branch3275 branch3155)
    (Tr.node (0) branch3276 branch3024))) (Tr.node (0) (Tr.node (-2332530234315948601662887378)
    (Tr.node (-1768867924528301886792452833) branch3277 branch2904) (Tr.node (0) branch3278
    branch3157)) (Tr.node (0) (Tr.node (0) branch3279 branch3158) (Tr.node (0) branch3280
    branch3028))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1085069444444444444444444445`. -/
def branch3282 : Tr ℤ :=
  (Tr.node (-1085069444444444444444444445) (Tr.node (833333333333333333333333333) (Tr.node
    (370919881305637982195845697) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (603864734299516908212560386) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1446759259259259259259259260`. -/
def branch3283 : Tr ℤ :=
  (Tr.node (1446759259259259259259259260) (Tr.node (0) (Tr.node (504032258064516129032258064)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (631313131313131313131313131) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1388888888888888888888888889`. -/
def branch3284 : Tr ℤ :=
  (Tr.node (-1388888888888888888888888889) (Tr.node (0) (Tr.node (-385802469135802469135802469)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-469924812030075187969924812) .nil .nil) (Tr.node (0)
    (Tr.node (-405186385737439222042139384) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1806972789115646258503401361`. -/
def branch3285 : Tr ℤ :=
  (Tr.node (1806972789115646258503401361) (Tr.node (844594594594594594594594595) .nil .nil)
    (Tr.node (0) (Tr.node (631313131313131313131313131) .nil .nil) (Tr.node (0) (Tr.node
    (-427350427350427350427350427) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1273148148148148148148148149`. -/
def branch3286 : Tr ℤ :=
  (Tr.node (1273148148148148148148148149) (Tr.node (992063492063492063492063492) .nil .nil)
    (Tr.node (0) (Tr.node (555555555555555555555555555) .nil .nil) (Tr.node (0) (Tr.node
    (-421585160202360876897133220) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3287 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) (Tr.node (389408099688473520249221183)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (661375661375661375661375661) .nil .nil) (Tr.node (0)
    (Tr.node (341530054644808743169398907) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1918859649122807017543859649`. -/
def branch3288 : Tr ℤ :=
  (Tr.node (1918859649122807017543859649) (Tr.node (968992248062015503875968992) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-778816199376947040498442367) .nil .nil) (Tr.node (0) (Tr.node (324675324675324675324675324)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3289 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5944451320826616275865585100) (Tr.node (0) (Tr.node
    (-1644736842105263157894736842) branch3282 branch3160) (Tr.node (0) branch3283 branch3161))
    (Tr.node (0) (Tr.node (-2105110336817653890824622533) branch3284 branch3162) (Tr.node (0)
    branch3285 branch3033))) (Tr.node (0) (Tr.node (-2647550248169443215882844368) (Tr.node
    (-2356150793650793650793650794) branch3163 branch3164) (Tr.node (0) branch3286 branch2793))
    (Tr.node (0) (Tr.node (-1815776815776815776815776819) branch3287 branch3166) (Tr.node (0)
    branch3288 branch3037))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3290 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-558659217877094972067039106) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-782472613458528951486697965) .nil .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1627604166666666666666666667`. -/
def branch3291 : Tr ℤ :=
  (Tr.node (1627604166666666666666666667) (Tr.node (1041666666666666666666666666) .nil .nil)
    (Tr.node (0) (Tr.node (591016548463356973995271867) .nil .nil) (Tr.node (0) (Tr.node
    (359195402298850574712643678) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1441299790356394129979035641`. -/
def branch3292 : Tr ℤ :=
  (Tr.node (-1441299790356394129979035641) (Tr.node (-903614457831325301204819277) (Tr.node
    (505050505050505050505050505) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (-315656565656565656565656565) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1309523809523809523809523810`. -/
def branch3293 : Tr ℤ :=
  (Tr.node (-1309523809523809523809523810) (Tr.node (-744047619047619047619047619) (Tr.node
    (-396825396825396825396825396) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-727802037845705967976710334) .nil .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1215277777777777777777777778`. -/
def branch3294 : Tr ℤ :=
  (Tr.node (1215277777777777777777777778) (Tr.node (0) (Tr.node (-512820512820512820512820512)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (520833333333333333333333333) .nil .nil) (Tr.node (0)
    (Tr.node (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1822916666666666666666666667`. -/
def branch3295 : Tr ℤ :=
  (Tr.node (-1822916666666666666666666667) (Tr.node (-939849624060150375939849624) (Tr.node
    (411184210526315789473684210) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) .nil .nil) (Tr.node (0) (Tr.node
    (-428449014567266495287060839) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4276721045588184973650535093`. -/
def branch3296 : Tr ℤ :=
  (Tr.node (-4276721045588184973650535093) (Tr.node (-3191783221494596706820815481) (Tr.node (0)
    (Tr.node (1591435185185185185185185187) branch3039 branch3290) (Tr.node (0) branch3291
    branch3168)) (Tr.node (0) (Tr.node (0) branch3041 branch3169) (Tr.node (0) branch3292
    branch3171))) (Tr.node (0) (Tr.node (3174603174603174603174603177) (Tr.node
    (1488095238095238095238095239) branch3042 branch3172) (Tr.node (0) branch3293 branch3173))
    (Tr.node (0) (Tr.node (-2185051235684147076552139845) branch3294 branch2802) (Tr.node (0)
    branch3295 branch3045))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1080246913580246913580246914`. -/
def branch3297 : Tr ℤ :=
  (Tr.node (1080246913580246913580246914) (Tr.node (-612745098039215686274509803) (Tr.node
    (-492610837438423645320197044) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (626566416040100250626566416) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1689189189189189189189189189`. -/
def branch3298 : Tr ℤ :=
  (Tr.node (1689189189189189189189189189) (Tr.node (-1138952164009111617312072892) (Tr.node
    (-525762355415352260778128286) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (538793103448275862068965517) .nil .nil) (Tr.node (0) (Tr.node (390625000000000000000000000)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1240079365079365079365079365`. -/
def branch3299 : Tr ℤ :=
  (Tr.node (-1240079365079365079365079365) (Tr.node (-1061571125265392781316348195) (Tr.node
    (-315656565656565656565656565) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-687757909215955983493810178) .nil .nil) (Tr.node (0) (Tr.node
    (-403551251008878127522195318) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1262626262626262626262626263`. -/
def branch3300 : Tr ℤ :=
  (Tr.node (-1262626262626262626262626263) (Tr.node (892857142857142857142857142) (Tr.node
    (-500500500500500500500500500) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3301 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (-419815281276238455079764903) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1465661641541038525963149079`. -/
def branch3302 : Tr ℤ :=
  (Tr.node (-1465661641541038525963149079) (Tr.node (0) (Tr.node (-517063081695966907962771458)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-254065040650406504065040650) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1697530864197530864197530866`. -/
def branch3303 : Tr ℤ :=
  (Tr.node (-1697530864197530864197530866) (Tr.node (868055555555555555555555556) .nil .nil)
    (Tr.node (0) (Tr.node (578703703703703703703703703) .nil .nil) (Tr.node (0) (Tr.node
    (376506024096385542168674698) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3304 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-2463023088023088023088023089) (Tr.node
    (2213541666666666666666666667) branch3297 branch3175) (Tr.node (0) branch3298 branch3176))
    (Tr.node (0) (Tr.node (-1744663382594417077175697867) branch3299 branch3178) (Tr.node (0)
    branch2921 branch3051))) (Tr.node (0) (Tr.node (3560061177248677248677248679) (Tr.node
    (2149470899470899470899470900) branch3300 branch3179) (Tr.node (0) branch3301 branch2924))
    (Tr.node (0) (Tr.node (2593832671957671957671957675) branch3302 branch3180) (Tr.node (0)
    branch3303 branch2811))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1215277777777777777777777778`. -/
def branch3305 : Tr ℤ :=
  (Tr.node (1215277777777777777777777778) (Tr.node (965250965250965250965250965) (Tr.node
    (-506585612968591691995947315) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (512295081967213114754098360) .nil .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1702724358974358974358974359`. -/
def branch3306 : Tr ℤ :=
  (Tr.node (1702724358974358974358974359) (Tr.node (-912408759124087591240875912) .nil .nil)
    (Tr.node (0) (Tr.node (710227272727272727272727272) .nil .nil) (Tr.node (0) (Tr.node
    (-424088210347752332485156912) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1072303921568627450980392158`. -/
def branch3307 : Tr ℤ :=
  (Tr.node (1072303921568627450980392158) (Tr.node (0) (Tr.node (414593698175787728026533996)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-669344042838018741633199464) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1193576388888888888888888890`. -/
def branch3308 : Tr ℤ :=
  (Tr.node (1193576388888888888888888890) (Tr.node (-1170960187353629976580796252) (Tr.node
    (-532481363152289669861554845) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (372023809523809523809523809) .nil .nil) (Tr.node (0) (Tr.node (-418410041841004184100418410)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3309 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969696) (Tr.node (385802469135802469135802469) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-699300699300699300699300699) .nil .nil) (Tr.node (0)
    (Tr.node (372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `7428961884277674643056789131`. -/
def branch3310 : Tr ℤ :=
  (Tr.node (7428961884277674643056789131) (Tr.node (-2417044997454354179500378336) (Tr.node (0)
    (Tr.node (0) branch3056 branch3182) (Tr.node (0) branch3057 branch3183)) (Tr.node (0)
    (Tr.node (-1667974882260596546310832028) branch3305 branch3185) (Tr.node (0) branch3306
    branch3187))) (Tr.node (0) (Tr.node (3486000881834215167548500884) (Tr.node
    (2170138888888888888888888891) branch3307 branch3188) (Tr.node (0) branch3308 branch2816))
    (Tr.node (0) (Tr.node (-2301587301587301587301587302) branch3309 branch3061) (Tr.node (0)
    branch3062 branch3063))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1446759259259259259259259260`. -/
def branch3311 : Tr ℤ :=
  (Tr.node (-1446759259259259259259259260) (Tr.node (1041666666666666666666666666) (Tr.node
    (395569620253164556962025316) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-723589001447178002894356005) .nil .nil) (Tr.node (0) (Tr.node
    (-313283208020050125313283208) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1382306477093206951026856241`. -/
def branch3312 : Tr ℤ :=
  (Tr.node (-1382306477093206951026856241) (Tr.node (801282051282051282051282051) (Tr.node
    (480769230769230769230769230) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (303398058252427184466019417) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1558956916099773242630385488`. -/
def branch3313 : Tr ℤ :=
  (Tr.node (-1558956916099773242630385488) (Tr.node (-651041666666666666666666667) (Tr.node
    (520833333333333333333333333) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (568181818181818181818181818) .nil .nil) (Tr.node (0) (Tr.node (-426985482493595217762596071)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3314 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-537056928034371643394199785) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (-274122807017543859649122807) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1495726495726495726495726496`. -/
def branch3315 : Tr ℤ :=
  (Tr.node (-1495726495726495726495726496) (Tr.node (1028806584362139917695473251) .nil .nil)
    (Tr.node (0) .nil (Tr.node (0) (Tr.node (-410172272354388843314191960) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3316 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-968992248062015503875968992) (Tr.node (416666666666666666666666666)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (645994832041343669250645994) .nil .nil) (Tr.node (0)
    (Tr.node (-432900432900432900432900432) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3317 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3763122611120214236163502121) (Tr.node (-2247704637410519763460939933)
    (Tr.node (-1992753623188405797101449277) branch3065 branch2934) (Tr.node (0) branch3311
    branch3190)) (Tr.node (0) (Tr.node (-2790178571428571428571428572) branch3312 branch3192)
    (Tr.node (0) branch3313 branch3069))) (Tr.node (0) (Tr.node (4211102843915343915343915345)
    (Tr.node (-1893939393939393939393939396) branch3193 branch3194) (Tr.node (0) branch3314
    branch3195)) (Tr.node (0) (Tr.node (2591765873015873015873015874) branch3315 branch3196)
    (Tr.node (0) branch3316 branch3071))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3318 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1048218029350104821802935010) (Tr.node (378787878787878787878787878)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (566893424036281179138321995) .nil .nil) (Tr.node (0)
    (Tr.node (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1459660297239915074309978769`. -/
def branch3319 : Tr ℤ :=
  (Tr.node (-1459660297239915074309978769) .nil (Tr.node (0) (Tr.node
    (651041666666666666666666666) .nil .nil) (Tr.node (0) (Tr.node (317258883248730964467005076)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1104797979797979797979797980`. -/
def branch3320 : Tr ℤ :=
  (Tr.node (1104797979797979797979797980) (Tr.node (841750841750841750841750841) .nil .nil)
    (Tr.node (0) (Tr.node (500000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1519097222222222222222222223`. -/
def branch3321 : Tr ℤ :=
  (Tr.node (-1519097222222222222222222223) (Tr.node (-1165501165501165501165501165) .nil .nil)
    (Tr.node (0) .nil (Tr.node (0) (Tr.node (-417710944026733500417710944) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1625295508274231678486997637`. -/
def branch3322 : Tr ℤ :=
  (Tr.node (-1625295508274231678486997637) (Tr.node (864055299539170506912442396) (Tr.node
    (520833333333333333333333333) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (402576489533011272141706924) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3323 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4246832754234070023543707758) (Tr.node (0) (Tr.node
    (2108134920634920634920634921) branch3073 branch3198) (Tr.node (0) branch3074 branch2827))
    (Tr.node (0) (Tr.node (2062447786131996658312447786) branch3318 branch3199) (Tr.node (0)
    branch3319 branch3201))) (Tr.node (0) (Tr.node (-2547398589065255731922398594) (Tr.node
    (1953125000000000000000000001) branch3320 branch3202) (Tr.node (0) branch3321 branch3203))
    (Tr.node (0) (Tr.node (0) branch3077 branch3204) (Tr.node (0) branch3322 branch3080))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1270325203252032520325203252`. -/
def branch3324 : Tr ℤ :=
  (Tr.node (1270325203252032520325203252) (Tr.node (-744047619047619047619047619) .nil .nil)
    (Tr.node (0) (Tr.node (617283950617283950617283950) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3325 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (459558823529411764705882352) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (599520383693045563549160671) .nil .nil) (Tr.node (0) (Tr.node
    (-281531531531531531531531531) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3326 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1066098081023454157782515991) (Tr.node (487329434697855750487329434)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-404203718674211802748585286) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3327 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-925925925925925925925925926) (Tr.node (-372023809523809523809523809)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-756429652042360060514372163) .nil .nil) (Tr.node (0)
    (Tr.node (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1519097222222222222222222223`. -/
def branch3328 : Tr ℤ :=
  (Tr.node (1519097222222222222222222223) (Tr.node (0) (Tr.node (445632798573975044563279857)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-496031746031746031746031746) .nil .nil) (Tr.node (0)
    (Tr.node (-420521446593776282590412111) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1578282828282828282828282828`. -/
def branch3329 : Tr ℤ :=
  (Tr.node (1578282828282828282828282828) (Tr.node (915750915750915750915750915) (Tr.node
    (388198757763975155279503105) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (649350649350649350649350649) .nil .nil) (Tr.node (0) (Tr.node (-409500409500409500409500409)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3330 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3795774911063131614510060627) (Tr.node (-3635499338624338624338624342)
    (Tr.node (-1958689458689458689458689459) branch3324 branch3206) (Tr.node (0) branch3325
    branch3207)) (Tr.node (0) (Tr.node (0) branch3326 branch3208) (Tr.node (0) branch3327
    branch3083))) (Tr.node (0) (Tr.node (-2506971256971256971256971259) (Tr.node
    (2297794117647058823529411767) branch3209 branch3210) (Tr.node (0) branch3328 branch3211))
    (Tr.node (0) (Tr.node (-2099148838279273061881757536) branch3329 branch3212) (Tr.node (0)
    branch2957 branch2838))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1012731481481481481481481483`. -/
def branch3331 : Tr ℤ :=
  (Tr.node (1012731481481481481481481483) (Tr.node (-990099009900990099009900990) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3332 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1133786848072562358276643990) (Tr.node (-325520833333333333333333333)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (625000000000000000000000000) .nil .nil) (Tr.node (0)
    (Tr.node (-413564929693961952026468155) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1344086021505376344086021506`. -/
def branch3333 : Tr ℤ :=
  (Tr.node (-1344086021505376344086021506) (Tr.node (0) (Tr.node (462962962962962962962962962)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (651041666666666666666666666) .nil .nil) (Tr.node (0)
    (Tr.node (301932367149758454106280193) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1680107526881720430107526882`. -/
def branch3334 : Tr ℤ :=
  (Tr.node (1680107526881720430107526882) (Tr.node (852272727272727272727272727) (Tr.node
    (473484848484848484848484848) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (563063063063063063063063063) .nil .nil) (Tr.node (0) (Tr.node (392464678178963893249607535)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1356015779092702169625246549`. -/
def branch3335 : Tr ℤ :=
  (Tr.node (-1356015779092702169625246549) (Tr.node (880281690140845070422535211) (Tr.node
    (-533617929562433297758804695) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-734214390602055800293685756) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1451077943615257048092868989`. -/
def branch3336 : Tr ℤ :=
  (Tr.node (-1451077943615257048092868989) (Tr.node (992063492063492063492063492) (Tr.node
    (476190476190476190476190476) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (390625000000000000000000000) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1860119047619047619047619048`. -/
def branch3337 : Tr ℤ :=
  (Tr.node (-1860119047619047619047619048) (Tr.node (791139240506329113924050633) .nil .nil)
    (Tr.node (0) (Tr.node (-770416024653312788906009244) .nil .nil) (Tr.node (0) (Tr.node
    (393081761006289308176100628) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-5892493464402441324575055906`. -/
def branch3338 : Tr ℤ :=
  (Tr.node (-5892493464402441324575055906) (Tr.node (0) (Tr.node (-2376601225285435811751601226)
    (Tr.node (-1893939393939393939393939396) branch3331 branch3214) (Tr.node (0) branch3332
    branch3215)) (Tr.node (0) (Tr.node (2306547619047619047619047620) branch3333 branch3091)
    (Tr.node (0) branch3334 branch2841))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1909722222222222222222222223) branch3092 branch3218) (Tr.node (0) branch3335 branch3219))
    (Tr.node (0) (Tr.node (2303791887125220458553791890) branch3336 branch3220) (Tr.node (0)
    branch3337 branch3094))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1096491228070175438596491228`. -/
def branch3339 : Tr ℤ :=
  (Tr.node (1096491228070175438596491228) (Tr.node (753012048192771084337349397) (Tr.node
    (-495540138751238850346878097) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1294726930320150659133709983`. -/
def branch3340 : Tr ℤ :=
  (Tr.node (-1294726930320150659133709983) (Tr.node (957854406130268199233716475) (Tr.node
    (-529100529100529100529100529) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1488095238095238095238095238`. -/
def branch3341 : Tr ℤ :=
  (Tr.node (1488095238095238095238095238) (Tr.node (-1075268817204301075268817204) .nil .nil)
    (Tr.node (0) (Tr.node (631313131313131313131313131) .nil .nil) (Tr.node (0) (Tr.node
    (-308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3342 : Tr ℤ :=
  (Tr.node (0) .nil (Tr.node (0) (Tr.node (700280112044817927170868347) .nil .nil) (Tr.node (0)
    (Tr.node (-297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1296296296296296296296296297`. -/
def branch3343 : Tr ℤ :=
  (Tr.node (-1296296296296296296296296297) (Tr.node (0) (Tr.node (418760469011725293132328308)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (508130081300813008130081300) .nil .nil) (Tr.node (0)
    (Tr.node (365497076023391812865497076) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1639660493827160493827160494`. -/
def branch3344 : Tr ℤ :=
  (Tr.node (1639660493827160493827160494) (Tr.node (0) (Tr.node (403225806451612903225806451)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (617283950617283950617283950) .nil .nil) (Tr.node (0)
    (Tr.node (400641025641025641025641025) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch3345 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-744047619047619047619047619) (Tr.node
    (487329434697855750487329434) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-709219858156028368794326241) .nil .nil) (Tr.node (0) (Tr.node (307881773399014778325123152)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1776485788113695090439276486`. -/
def branch3346 : Tr ℤ :=
  (Tr.node (-1776485788113695090439276486) (Tr.node (-974025974025974025974025974) (Tr.node
    (508130081300813008130081300) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-504032258064516129032258064) .nil .nil) (Tr.node (0) (Tr.node (360750360750360750360750360)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3347 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5640185000935296384545693784) (Tr.node (-2339447683835438937479753809)
    (Tr.node (0) branch3339 branch3222) (Tr.node (0) branch3340 branch3223)) (Tr.node (0)
    (Tr.node (2449156746031746031746031747) branch3341 branch3098) (Tr.node (0) branch3342
    branch3099))) (Tr.node (0) (Tr.node (4233674463937621832358674465) (Tr.node
    (-1932989690721649484536082475) branch3343 branch2968) (Tr.node (0) branch3344 branch3226))
    (Tr.node (0) (Tr.node (2545544733044733044733044736) branch3345 branch3227) (Tr.node (0)
    branch3346 branch3103))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `8172380389379465617668303180`. -/
def branch3348 : Tr ℤ :=
  (Tr.node (8172380389379465617668303180) (Tr.node (-10459396903447428899838330162) (Tr.node
    (-8175280009654296458690240251) (Tr.node (9054723978887675838875428910) branch3237
    branch3245) (Tr.node (0) branch3253 branch3259)) (Tr.node (0) (Tr.node
    (-7118398853341112732807141903) branch3265 branch3272) (Tr.node (0) branch3281 branch3289)))
    (Tr.node (0) (Tr.node (-8691620167089269300463638548) (Tr.node
    (-5896145451561243890910792037) branch3296 branch3304) (Tr.node (0) branch3310 branch3317))
    (Tr.node (0) (Tr.node (0) branch3323 branch3330) (Tr.node (0) branch3338 branch3347))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `985360360360360360360360361`. -/
def branch3349 : Tr ℤ :=
  (Tr.node (985360360360360360360360361) (Tr.node (-651041666666666666666666666) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (541125541125541125541125541) .nil .nil) (Tr.node (0) (Tr.node (292740046838407494145199063)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1193576388888888888888888890`. -/
def branch3350 : Tr ℤ :=
  (Tr.node (-1193576388888888888888888890) (Tr.node (694444444444444444444444444) (Tr.node
    (490196078431372549019607843) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-459558823529411764705882352) .nil .nil) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3351 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-600961538461538461538461538) .nil .nil) (Tr.node (0)
    (Tr.node (-372023809523809523809523809) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-868055555555555555555555555) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3352 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) .nil .nil) (Tr.node (0)
    (Tr.node (366568914956011730205278592) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-919117647058823529411764705) .nil .nil) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3353 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-365497076023391812865497076)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-416666666666666666666666666) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3354 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1373626373626373626373626373) (Tr.node (-637755102040816326530612244)
    .nil .nil) (Tr.node (0) (Tr.node (-385802469135802469135802469) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (786163522012578616352201257) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4204738480238923412797376646`. -/
def branch3355 : Tr ℤ :=
  (Tr.node (-4204738480238923412797376646) (Tr.node (0) (Tr.node (-2116660466269841269841269843)
    (Tr.node (-2025462962962962962962962963) branch3349 branch3230) (Tr.node (0) branch3350
    branch3351)) (Tr.node (0) (Tr.node (-1581101190476190476190476193) branch3232 branch3107)
    (Tr.node (0) branch3108 branch3352))) (Tr.node (0) (Tr.node (3368882275132275132275132277)
    (Tr.node (-1674107142857142857142857144) branch3233 branch3110) (Tr.node (0) branch3353
    branch3111)) (Tr.node (0) (Tr.node (2562830687830687830687830689) branch3235 branch3112)
    (Tr.node (0) branch3236 branch3354))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3356 : Tr ℤ :=
  (Tr.node (0) (Tr.node (925925925925925925925925925) (Tr.node (368731563421828908554572271) .nil
    .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-393081761006289308176100628) .nil .nil)
    .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1245471014492753623188405799`. -/
def branch3357 : Tr ℤ :=
  (Tr.node (-1245471014492753623188405799) (Tr.node (850340136054421768707482993) (Tr.node
    (478927203065134099616858237) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (661375661375661375661375661) .nil .nil) (Tr.node (0) (Tr.node (217013888888888888888888888)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3358 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) .nil (Tr.node (0) (Tr.node
    (-374251497005988023952095808) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (730994152046783625730994152) .nil .nil) (Tr.node (0) (Tr.node (434027777777777777777777777)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3359 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1217532467532467532467532468) (Tr.node (-631313131313131313131313131)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) .nil (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3360 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1262626262626262626262626262) (Tr.node (-462962962962962962962962962)
    .nil .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-905797101449275362318840579) .nil .nil) (Tr.node (0) (Tr.node
    (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3361 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1012731481481481481481481483) (Tr.node (-434027777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-961538461538461538461538461) .nil .nil) (Tr.node (0)
    (Tr.node (-484496124031007751937984496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3362 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3606521301148494130950271300) (Tr.node (2673350041771094402673350042)
    (Tr.node (-1562500000000000000000000001) branch3356 branch3114) (Tr.node (0) branch3357
    branch3358)) (Tr.node (0) (Tr.node (0) branch3239 branch2863) (Tr.node (0) branch3240
    branch3359))) (Tr.node (0) (Tr.node (-2318948412698412698412698415) (Tr.node (0) branch3241
    branch3118) (Tr.node (0) branch3242 branch3360)) (Tr.node (0) (Tr.node
    (2645502645502645502645502646) branch3243 branch3120) (Tr.node (0) branch3244 branch3361))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1157407407407407407407407408`. -/
def branch3363 : Tr ℤ :=
  (Tr.node (-1157407407407407407407407408) (Tr.node (-694444444444444444444444444) (Tr.node
    (-490196078431372549019607843) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (490196078431372549019607843) .nil .nil) (Tr.node (0) (Tr.node (-391849529780564263322884012)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3364 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-844594594594594594594594595) .nil .nil) (Tr.node (0) (Tr.node
    (-714285714285714285714285714) .nil .nil) (Tr.node (0) (Tr.node
    (-412541254125412541254125412) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3365 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1186708860759493670886075949) (Tr.node (502008032128514056224899598)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) .nil (Tr.node (0) (Tr.node (420875420875420875420875420) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3366 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (598086124401913875598086124) .nil .nil) (Tr.node (0)
    (Tr.node (318066157760814249363867684) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (850340136054421768707482993) .nil .nil) (Tr.node (0) (Tr.node (356125356125356125356125356)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1318565400843881856540084388`. -/
def branch3367 : Tr ℤ :=
  (Tr.node (1318565400843881856540084388) (Tr.node (-1016260162601626016260162601) .nil .nil)
    (Tr.node (0) (Tr.node (-496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node
    (362318840579710144927536231) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3368 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1250000000000000000000000000) (Tr.node (461254612546125461254612546)
    .nil .nil) (Tr.node (0) (Tr.node (-377643504531722054380664652) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (816993464052287581699346405) .nil .nil) (Tr.node (0) (Tr.node
    (-336021505376344086021505376) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3880835544255501584783042705`. -/
def branch3369 : Tr ℤ :=
  (Tr.node (-3880835544255501584783042705) (Tr.node (4127598562905580449440098567) (Tr.node
    (2918320105820105820105820106) (Tr.node (1636904761904761904761904763) branch3363 branch2869)
    (Tr.node (0) branch3364 branch3365)) (Tr.node (0) (Tr.node (2232142857142857142857142859)
    branch3247 branch3124) (Tr.node (0) branch3248 branch3366))) (Tr.node (0) (Tr.node
    (3125826719576719576719576724) (Tr.node (2051767676767676767676767678) branch3367 branch3127)
    (Tr.node (0) branch3250 branch3368)) (Tr.node (0) (Tr.node (-1905806182121971595655806182)
    branch3251 branch3129) (Tr.node (0) branch3252 branch2993))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1273148148148148148148148149`. -/
def branch3370 : Tr ℤ :=
  (Tr.node (-1273148148148148148148148149) (Tr.node (787815126050420168067226891) (Tr.node
    (438596491228070175438596491) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (541125541125541125541125541) .nil .nil) (Tr.node (0) (Tr.node (396825396825396825396825396)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3371 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-992063492063492063492063492) (Tr.node (555555555555555555555555555)
    .nil .nil) (Tr.node (0) (Tr.node (-375375375375375375375375375) .nil .nil) .nil)) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3372 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1250000000000000000000000000) .nil (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-939849624060150375939849624) .nil .nil) (Tr.node (0) (Tr.node
    (-478927203065134099616858237) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1116071428571428571428571429`. -/
def branch3373 : Tr ℤ :=
  (Tr.node (-1116071428571428571428571429) (Tr.node (-1033057851239669421487603305) (Tr.node
    (457875457875457875457875457) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node
    (-399361022364217252396166134) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1609848484848484848484848485`. -/
def branch3374 : Tr ℤ :=
  (Tr.node (1609848484848484848484848485) (Tr.node (-892857142857142857142857143) .nil .nil)
    (Tr.node (0) (Tr.node (644329896907216494845360824) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3375 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1157407407407407407407407407) (Tr.node (-621890547263681592039800995)
    .nil .nil) (Tr.node (0) (Tr.node (284738041002277904328018223) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-563063063063063063063063063) .nil .nil) (Tr.node (0) (Tr.node
    (435540069686411149825783972) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3376 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1197318007662835249042145594) (Tr.node (-647668393782383419689119170)
    .nil .nil) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-968992248062015503875968992) .nil .nil) (Tr.node (0) (Tr.node
    (-301932367149758454106280193) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3377 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5146618705833244789744197662) (Tr.node (-2204479548229548229548229552)
    (Tr.node (-2170138888888888888888888889) branch3254 branch3131) (Tr.node (0) branch3370
    branch3371)) (Tr.node (0) (Tr.node (-2054988662131519274376417234) branch3256 branch3132)
    (Tr.node (0) branch3257 branch3372))) (Tr.node (0) (Tr.node (-2500464123271140815000464124)
    (Tr.node (-1517857142857142857142857144) branch3373 branch3133) (Tr.node (0) branch3374
    branch3375)) (Tr.node (0) (Tr.node (0) branch3000 branch3136) (Tr.node (0) branch3258
    branch3376))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3378 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-980392156862745098039215686) .nil .nil) (Tr.node (0) (Tr.node
    (-652741514360313315926892950) .nil .nil) (Tr.node (0) (Tr.node
    (-281531531531531531531531531) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1206140350877192982456140352`. -/
def branch3379 : Tr ℤ :=
  (Tr.node (-1206140350877192982456140352) (Tr.node (0) (Tr.node (434027777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (672043010752688172043010752) .nil .nil) (Tr.node (0)
    (Tr.node (308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3380 : Tr ℤ :=
  (Tr.node (0) (Tr.node (976562500000000000000000000) (Tr.node (-390625000000000000000000000)
    .nil .nil) (Tr.node (0) (Tr.node (-372578241430700447093889716) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (822368421052631578947368421) .nil .nil) (Tr.node (0) (Tr.node
    (425170068027210884353741496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1317049808429118773946360154`. -/
def branch3381 : Tr ℤ :=
  (Tr.node (-1317049808429118773946360154) (Tr.node (-872093023255813953488372093) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (545851528384279475982532751) .nil .nil) (Tr.node (0) (Tr.node (347222222222222222222222222)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3382 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-614250614250614250614250614) .nil .nil) (Tr.node (0)
    (Tr.node (344352617079889807162534435) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (744047619047619047619047619) .nil .nil) (Tr.node (0) (Tr.node (-325520833333333333333333333)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3383 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) .nil .nil) (Tr.node (0)
    (Tr.node (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-950570342205323193916349809) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3384 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2522562719931140983772562725) (Tr.node (2666761148904006046863189722)
    (Tr.node (-1818783068783068783068783069) branch3378 branch3138) (Tr.node (0) branch3379
    branch3380)) (Tr.node (0) (Tr.node (1791225749559082892416225751) branch3261 branch3141)
    (Tr.node (0) branch3262 branch2888))) (Tr.node (0) (Tr.node (3224206349206349206349206350)
    (Tr.node (2111486486486486486486486487) branch3007 branch3142) (Tr.node (0) branch3381
    branch3382)) (Tr.node (0) (Tr.node (2159804894179894179894179897) branch3264 branch3144)
    (Tr.node (0) branch3010 branch3383))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1185636856368563685636856370`. -/
def branch3385 : Tr ℤ :=
  (Tr.node (-1185636856368563685636856370) (Tr.node (925925925925925925925925925) (Tr.node
    (-493096646942800788954635108) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) .nil .nil) (Tr.node (0) (Tr.node
    (-393700787401574803149606299) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3386 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1209677419354838709677419355) (Tr.node (578703703703703703703703703)
    .nil .nil) (Tr.node (0) (Tr.node (-244140625000000000000000000) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-595238095238095238095238095) .nil .nil) (Tr.node (0) (Tr.node
    (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3387 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1096491228070175438596491228) (Tr.node (-632911392405063291139240506)
    .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (850340136054421768707482993) .nil .nil) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3388 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1028806584362139917695473251) (Tr.node (260416666666666666666666666)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-673854447439353099730458221) .nil .nil) (Tr.node (0)
    (Tr.node (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3389 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1275510204081632653061224490) .nil (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (791139240506329113924050632) .nil .nil) (Tr.node (0) (Tr.node (429553264604810996563573883)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3390 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-976562500000000000000000000) .nil (Tr.node (0) (Tr.node
    (-370370370370370370370370370) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-859106529209621993127147766) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3391 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1113231552162849872773536896) (Tr.node (-496031746031746031746031746)
    .nil .nil) (Tr.node (0) (Tr.node (291375291375291375291375291) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (462962962962962962962962962) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3392 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3232074157371271123393364485) (Tr.node (-2122832157554379776601998827)
    (Tr.node (1880787037037037037037037039) branch3385 branch3146) (Tr.node (0) branch3267
    branch3386)) (Tr.node (0) (Tr.node (0) branch3148 branch3149) (Tr.node (0) branch3268
    branch3387))) (Tr.node (0) (Tr.node (0) (Tr.node (1785714285714285714285714287) branch3388
    branch3150) (Tr.node (0) branch3269 branch3389)) (Tr.node (0) (Tr.node
    (-1712018140589569160997732429) branch3270 branch3390) (Tr.node (0) branch3271 branch3391))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1350308641975308641975308642`. -/
def branch3393 : Tr ℤ :=
  (Tr.node (1350308641975308641975308642) (Tr.node (-848416289592760180995475113) (Tr.node
    (-524109014675052410901467505) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3394 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1329787234042553191489361702) .nil (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (-476190476190476190476190476) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1246438746438746438746438746`. -/
def branch3395 : Tr ℤ :=
  (Tr.node (-1246438746438746438746438746) (Tr.node (925925925925925925925925925) (Tr.node
    (-499001996007984031936127744) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-434027777777777777777777777) .nil .nil) (Tr.node (0) (Tr.node (330687830687830687830687830)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1553362573099415204678362573`. -/
def branch3396 : Tr ℤ :=
  (Tr.node (1553362573099415204678362573) (Tr.node (822368421052631578947368421) .nil .nil)
    (Tr.node (0) (Tr.node (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (-325520833333333333333333333) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3397 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-617283950617283950617283950)
    .nil .nil) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (-469043151969981238273921200) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3398 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (534188034188034188034188034) .nil .nil) (Tr.node (0)
    (Tr.node (-387596899224806201550387596) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (833333333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4600532477750556980477338677`. -/
def branch3399 : Tr ℤ :=
  (Tr.node (-4600532477750556980477338677) (Tr.node (4506511702235386445912761707) (Tr.node
    (2749531525573192239858906526) (Tr.node (0) branch3273 branch3153) (Tr.node (0) branch3393
    branch3154)) (Tr.node (0) (Tr.node (-1917989417989417989417989421) branch3275 branch3155)
    (Tr.node (0) branch3276 branch3394))) (Tr.node (0) (Tr.node (-1960506424792139077853363569)
    (Tr.node (-1768867924528301886792452833) branch3395 branch2904) (Tr.node (0) branch3396
    branch3397)) (Tr.node (0) (Tr.node (0) branch3279 branch3158) (Tr.node (0) branch3280
    branch3398))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1085069444444444444444444445`. -/
def branch3400 : Tr ℤ :=
  (Tr.node (-1085069444444444444444444445) (Tr.node (833333333333333333333333333) (Tr.node
    (370919881305637982195845697) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (603864734299516908212560386) .nil .nil) (Tr.node (0) (Tr.node (-394944707740916271721958925)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3401 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1116071428571428571428571429) (Tr.node (-378787878787878787878787878)
    .nil .nil) (Tr.node (0) (Tr.node (-375939849624060150375939849) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-889679715302491103202846975) .nil .nil) (Tr.node (0) (Tr.node
    (438596491228070175438596491) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3402 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1368613138686131386861313868) (Tr.node (-636132315521628498727735368)
    .nil .nil) (Tr.node (0) (Tr.node (-239463601532567049808429118) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (706214689265536723163841807) .nil .nil) (Tr.node (0) (Tr.node
    (-479846449136276391554702495) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1273148148148148148148148149`. -/
def branch3403 : Tr ℤ :=
  (Tr.node (1273148148148148148148148149) (Tr.node (744047619047619047619047619) .nil .nil)
    (Tr.node (0) (Tr.node (555555555555555555555555555) .nil .nil) (Tr.node (0) (Tr.node
    (-421585160202360876897133220) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3404 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1288659793814432989690721649) (Tr.node (543478260869565217391304347)
    .nil .nil) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-915750915750915750915750915) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3405 : Tr ℤ :=
  (Tr.node (0) (Tr.node (781250000000000000000000000) (Tr.node (389408099688473520249221183) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (661375661375661375661375661) .nil .nil) (Tr.node (0)
    (Tr.node (341530054644808743169398907) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3406 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1201923076923076923076923077) .nil (Tr.node (0) (Tr.node
    (356125356125356125356125356) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (892857142857142857142857142) .nil .nil) (Tr.node (0) (Tr.node (425170068027210884353741496)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3407 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5662919789295084744334053569) (Tr.node (0) (Tr.node
    (-1644736842105263157894736842) branch3400 branch3160) (Tr.node (0) branch3283 branch3401))
    (Tr.node (0) (Tr.node (-2105110336817653890824622533) branch3284 branch3162) (Tr.node (0)
    branch3285 branch3402))) (Tr.node (0) (Tr.node (-2910155290186249938571919998) (Tr.node
    (-2356150793650793650793650794) branch3163 branch3164) (Tr.node (0) branch3403 branch3404))
    (Tr.node (0) (Tr.node (-1815776815776815776815776819) branch3405 branch3166) (Tr.node (0)
    branch3288 branch3406))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1143790849673202614379084967`. -/
def branch3408 : Tr ℤ :=
  (Tr.node (-1143790849673202614379084967) (Tr.node (-978473581213307240704500978) (Tr.node
    (406504065040650406504065040) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-422297297297297297297297297) .nil .nil) (Tr.node (0) (Tr.node
    (-390930414386239249413604378) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1383463541666666666666666667`. -/
def branch3409 : Tr ℤ :=
  (Tr.node (1383463541666666666666666667) (Tr.node (781250000000000000000000000) .nil .nil)
    (Tr.node (0) (Tr.node (591016548463356973995271867) .nil .nil) (Tr.node (0) (Tr.node
    (359195402298850574712643678) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3410 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (548245614035087719298245614) .nil .nil) (Tr.node (0)
    (Tr.node (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (651041666666666666666666666) .nil .nil) (Tr.node (0) (Tr.node (440917107583774250440917107)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3411 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1302083333333333333333333333) (Tr.node (-625782227784730913642052565)
    .nil .nil) (Tr.node (0) (Tr.node (-381388253241800152555301296) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-651041666666666666666666666) .nil .nil) (Tr.node (0) (Tr.node
    (-328947368421052631578947368) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3412 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (-894454382826475849731663685) .nil .nil) (Tr.node (0) (Tr.node
    (-466853408029878618113912231) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3413 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1383763837638376383763837638) (Tr.node (530785562632696390658174097)
    .nil .nil) (Tr.node (0) (Tr.node (289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (459558823529411764705882352) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4464386389503528888994450436`. -/
def branch3414 : Tr ℤ :=
  (Tr.node (-4464386389503528888994450436) (Tr.node (-2441189728965620306876673602) (Tr.node (0)
    (Tr.node (1591435185185185185185185187) branch3408 branch3290) (Tr.node (0) branch3409
    branch3410)) (Tr.node (0) (Tr.node (0) branch3041 branch3169) (Tr.node (0) branch3292
    branch3411))) (Tr.node (0) (Tr.node (2914186507936507936507936511) (Tr.node
    (1488095238095238095238095239) branch3042 branch3172) (Tr.node (0) branch3293 branch3412))
    (Tr.node (0) (Tr.node (-1833433795459111914808117342) branch3294 branch2802) (Tr.node (0)
    branch3295 branch3413))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1407657657657657657657657658`. -/
def branch3415 : Tr ℤ :=
  (Tr.node (1407657657657657657657657658) (Tr.node (-854214123006833712984054669) (Tr.node
    (-525762355415352260778128286) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (538793103448275862068965517) .nil .nil) (Tr.node (0) (Tr.node (390625000000000000000000000)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3416 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) .nil .nil) (Tr.node (0)
    (Tr.node (351617440225035161744022503) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (801282051282051282051282051) .nil .nil) (Tr.node (0) (Tr.node (347222222222222222222222222)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3417 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1344086021505376344086021505) (Tr.node (-434027777777777777777777777)
    .nil .nil) (Tr.node (0) (Tr.node (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-934579439252336448598130841) .nil .nil) (Tr.node (0) (Tr.node
    (-372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1262626262626262626262626263`. -/
def branch3418 : Tr ℤ :=
  (Tr.node (-1262626262626262626262626263) (Tr.node (892857142857142857142857142) (Tr.node
    (-500500500500500500500500500) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (368188512518409425625920471) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3419 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-645161290322580645161290322) .nil .nil) (Tr.node (0)
    (Tr.node (372023809523809523809523809) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (896057347670250896057347670) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3420 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-2084235209235209235209235211) (Tr.node
    (1953125000000000000000000001) branch3297 branch3175) (Tr.node (0) branch3415 branch3416))
    (Tr.node (0) (Tr.node (-1984126984126984126984126985) branch3299 branch3178) (Tr.node (0)
    branch2921 branch3417))) (Tr.node (0) (Tr.node (3560061177248677248677248679) (Tr.node
    (1866024187452758881330309903) branch3418 branch3179) (Tr.node (0) branch3301 branch2924))
    (Tr.node (0) (Tr.node (2333416005291005291005291009) branch3302 branch3180) (Tr.node (0)
    branch3303 branch3419))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1240079365079365079365079365`. -/
def branch3421 : Tr ℤ :=
  (Tr.node (1240079365079365079365079365) (Tr.node (-986193293885601577909270216) (Tr.node
    (-318877551020408163265306122) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (-392156862745098039215686274) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1225490196078431372549019608`. -/
def branch3422 : Tr ℤ :=
  (Tr.node (-1225490196078431372549019608) (Tr.node (-694444444444444444444444444) (Tr.node
    (496031746031746031746031746) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (651041666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3423 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1096491228070175438596491228) (Tr.node (-416666666666666666666666666)
    .nil .nil) (Tr.node (0) (Tr.node (-373412994772218073188946975) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (762195121951219512195121951) .nil .nil) (Tr.node (0) (Tr.node
    (384024577572964669738863287) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3424 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1096491228070175438596491228) (Tr.node (548245614035087719298245614)
    .nil .nil) (Tr.node (0) (Tr.node (-262605042016806722689075630) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (434027777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1072303921568627450980392158`. -/
def branch3425 : Tr ℤ :=
  (Tr.node (1072303921568627450980392158) (Tr.node (0) (Tr.node (414593698175787728026533996)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-669344042838018741633199464) .nil .nil) (Tr.node (0)
    (Tr.node (297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1193576388888888888888888890`. -/
def branch3426 : Tr ℤ :=
  (Tr.node (1193576388888888888888888890) (Tr.node (-878220140515222482435597189) (Tr.node
    (-532481363152289669861554845) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (372023809523809523809523809) .nil .nil) (Tr.node (0) (Tr.node (-418410041841004184100418410)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3427 : Tr ℤ :=
  (Tr.node (0) (Tr.node (992063492063492063492063493) .nil (Tr.node (0) (Tr.node
    (370370370370370370370370370) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (-483091787439613526570048309) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `7184821259277674643056789131`. -/
def branch3428 : Tr ℤ :=
  (Tr.node (7184821259277674643056789131) (Tr.node (-2417044997454354179500378336) (Tr.node (0)
    (Tr.node (0) branch3421 branch3182) (Tr.node (0) branch3422 branch3423)) (Tr.node (0)
    (Tr.node (-1667974882260596546310832028) branch3305 branch3185) (Tr.node (0) branch3306
    branch3424))) (Tr.node (0) (Tr.node (3196649029982363315696649033) (Tr.node
    (2170138888888888888888888891) branch3425 branch3188) (Tr.node (0) branch3426 branch2816))
    (Tr.node (0) (Tr.node (-1931216931216931216931216932) branch3309 branch3061) (Tr.node (0)
    branch3062 branch3427))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1275510204081632653061224490`. -/
def branch3429 : Tr ℤ :=
  (Tr.node (1275510204081632653061224490) (Tr.node (-1002004008016032064128256513) (Tr.node
    (473484848484848484848484848) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (370370370370370370370370370)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1446759259259259259259259260`. -/
def branch3430 : Tr ℤ :=
  (Tr.node (-1446759259259259259259259260) (Tr.node (781250000000000000000000000) (Tr.node
    (395569620253164556962025316) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-723589001447178002894356005) .nil .nil) (Tr.node (0) (Tr.node
    (-313283208020050125313283208) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3431 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1221498371335504885993485342) (Tr.node (-610500610500610500610500610)
    .nil .nil) (Tr.node (0) (Tr.node (281531531531531531531531531) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (405844155844155844155844155) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1370614035087719298245614035`. -/
def branch3432 : Tr ℤ :=
  (Tr.node (1370614035087719298245614035) (Tr.node (859106529209621993127147766) .nil .nil)
    (Tr.node (0) (Tr.node (589622641509433962264150943) .nil .nil) (Tr.node (0) (Tr.node
    (384024577572964669738863287) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3433 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1116071428571428571428571429) (Tr.node (-385802469135802469135802469)
    .nil .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-914076782449725776965265082) .nil .nil) (Tr.node (0) (Tr.node
    (450450450450450450450450450) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3434 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-946969696969696969696969696) (Tr.node (-598802395209580838323353293)
    .nil .nil) (Tr.node (0) (Tr.node (-371195248700816629547141796) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (793650793650793650793650793) .nil .nil) (Tr.node (0) (Tr.node
    (343406593406593406593406593) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3435 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1012731481481481481481481483) (Tr.node (612745098039215686274509803)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-486854917234664070107108081) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3436 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3671748342114366282947127852) (Tr.node (-2247704637410519763460939933)
    (Tr.node (-1630434782608695652173913046) branch3429 branch2934) (Tr.node (0) branch3430
    branch3431)) (Tr.node (0) (Tr.node (-2790178571428571428571428572) branch3312 branch3192)
    (Tr.node (0) branch3313 branch3069))) (Tr.node (0) (Tr.node (3936980036897800055694792538)
    (Tr.node (-1533189033189033189033189036) branch3432 branch3194) (Tr.node (0) branch3314
    branch3433)) (Tr.node (0) (Tr.node (2591765873015873015873015874) branch3315 branch3434)
    (Tr.node (0) branch3316 branch3435))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1225490196078431372549019608`. -/
def branch3437 : Tr ℤ :=
  (Tr.node (1225490196078431372549019608) (Tr.node (0) (Tr.node (452079566003616636528028933)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (595238095238095238095238095) .nil .nil) (Tr.node (0)
    (Tr.node (-274122807017543859649122807) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1091269841269841269841269842`. -/
def branch3438 : Tr ℤ :=
  (Tr.node (1091269841269841269841269842) (Tr.node (732421875000000000000000000) (Tr.node
    (-522466039707419017763845350) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (534188034188034188034188034) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3439 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1179245283018867924528301886) (Tr.node (-603136308805790108564535585)
    .nil .nil) (Tr.node (0) (Tr.node (325520833333333333333333333) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (724637681159420289855072463) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3440 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1315789473684210526315789473) .nil (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (868055555555555555555555555) .nil .nil) (Tr.node (0) (Tr.node (394944707740916271721958925)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1104797979797979797979797980`. -/
def branch3441 : Tr ℤ :=
  (Tr.node (1104797979797979797979797980) (Tr.node (841750841750841750841750841) .nil .nil)
    (Tr.node (0) (Tr.node (500000000000000000000000000) .nil .nil) (Tr.node (0) (Tr.node
    (-396510705789056304520222045) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1519097222222222222222222223`. -/
def branch3442 : Tr ℤ :=
  (Tr.node (-1519097222222222222222222223) (Tr.node (-874125874125874125874125874) .nil .nil)
    (Tr.node (0) .nil (Tr.node (0) (Tr.node (-417710944026733500417710944) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3443 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1245847176079734219269102990) .nil (Tr.node (0) (Tr.node
    (282805429864253393665158371) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) .nil .nil) (Tr.node (0) (Tr.node
    (-467726847521047708138447146) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3444 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1157407407407407407407407407) (Tr.node (558035714285714285714285714)
    .nil .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-952380952380952380952380952) .nil .nil) (Tr.node (0) (Tr.node
    (361271676300578034682080924) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3445 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3986416087567403356877041092) (Tr.node (0) (Tr.node
    (2108134920634920634920634921) branch3437 branch3198) (Tr.node (0) branch3438 branch3439))
    (Tr.node (0) (Tr.node (2062447786131996658312447786) branch3318 branch3199) (Tr.node (0)
    branch3319 branch3440))) (Tr.node (0) (Tr.node (-2177028218694885361552028224) (Tr.node
    (1953125000000000000000000001) branch3441 branch3202) (Tr.node (0) branch3442 branch3443))
    (Tr.node (0) (Tr.node (0) branch3077 branch3204) (Tr.node (0) branch3322 branch3444))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1270325203252032520325203252`. -/
def branch3446 : Tr ℤ :=
  (Tr.node (1270325203252032520325203252) (Tr.node (-744047619047619047619047619) .nil .nil)
    (Tr.node (0) (Tr.node (617283950617283950617283950) .nil .nil) (Tr.node (0) (Tr.node
    (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3447 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1213592233009708737864077670) (Tr.node (456204379562043795620437956)
    .nil .nil) (Tr.node (0) (Tr.node (-283446712018140589569160997) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-884955752212389380530973451) .nil .nil) (Tr.node (0) (Tr.node
    (-464252553389043639740018570) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1273653566229985443959243086`. -/
def branch3448 : Tr ℤ :=
  (Tr.node (-1273653566229985443959243086) (Tr.node (-694444444444444444444444444) (Tr.node
    (-501504513540621865596790371) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-674763832658569500674763832) .nil .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3449 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-621118012422360248447204968) .nil .nil) (Tr.node (0)
    (Tr.node (-379650721336370539104024297) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-910746812386156648451730418) .nil .nil) (Tr.node (0) (Tr.node
    (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3450 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) (Tr.node (520833333333333333333333333)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) .nil (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3451 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1117496807151979565772669222) (Tr.node (-400641025641025641025641025)
    .nil .nil) (Tr.node (0) (Tr.node (339673913043478260869565217) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-967117988394584139264990328) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3452 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3695197045508307534340358337) (Tr.node (-3635499338624338624338624342)
    (Tr.node (-1602564102564102564102564103) branch3446 branch3206) (Tr.node (0) branch3325
    branch3447)) (Tr.node (0) (Tr.node (0) branch3326 branch3208) (Tr.node (0) branch3327
    branch3083))) (Tr.node (0) (Tr.node (-2788502788502788502788502790) (Tr.node
    (2035189075630252100840336137) branch3448 branch3210) (Tr.node (0) branch3328 branch3449))
    (Tr.node (0) (Tr.node (-1736829997699562916954221305) branch3329 branch3450) (Tr.node (0)
    branch2957 branch3451))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1012731481481481481481481483`. -/
def branch3453 : Tr ℤ :=
  (Tr.node (1012731481481481481481481483) (Tr.node (-990099009900990099009900990) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (326797385620915032679738562) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3454 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-850340136054421768707482993) (Tr.node (-325520833333333333333333333)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (625000000000000000000000000) .nil .nil) (Tr.node (0)
    (Tr.node (-413564929693961952026468155) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3455 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1157407407407407407407407407) (Tr.node (524109014675052410901467505)
    .nil .nil) (Tr.node (0) (Tr.node (-383141762452107279693486590) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (877192982456140350877192982) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333333`. -/
def branch3456 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333333) (Tr.node (-1022494887525562372188139059) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-671140939597315436241610738) .nil .nil) (Tr.node (0) (Tr.node (347222222222222222222222222)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3457 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1262626262626262626262626263) .nil (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-661375661375661375661375661) .nil .nil) (Tr.node (0) (Tr.node
    (-469483568075117370892018779) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3458 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-643500643500643500643500643) .nil .nil) (Tr.node (0)
    (Tr.node (290697674418604651162790697) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (718390804597701149425287356) .nil .nil) (Tr.node (0) (Tr.node (-347222222222222222222222222)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-5094360429635495831447017808`. -/
def branch3459 : Tr ℤ :=
  (Tr.node (-5094360429635495831447017808) (Tr.node (0) (Tr.node (-2011104149262043998886104150)
    (Tr.node (-1549586776859504132231404961) branch3453 branch3214) (Tr.node (0) branch3454
    branch3215)) (Tr.node (0) (Tr.node (2306547619047619047619047620) branch3333 branch3091)
    (Tr.node (0) branch3334 branch3455))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1909722222222222222222222223) branch3456 branch3218) (Tr.node (0) branch3335 branch3457))
    (Tr.node (0) (Tr.node (2303791887125220458553791890) branch3336 branch3220) (Tr.node (0)
    branch3337 branch3458))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1294726930320150659133709983`. -/
def branch3460 : Tr ℤ :=
  (Tr.node (-1294726930320150659133709983) (Tr.node (718390804597701149425287357) (Tr.node
    (-529100529100529100529100529) .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3461 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1041666666666666666666666666) (Tr.node (578703703703703703703703703)
    .nil .nil) (Tr.node (0) (Tr.node (-376222723852520692249811888) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (833333333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node
    (248015873015873015873015873) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3462 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1136363636363636363636363637) (Tr.node (477099236641221374045801526)
    .nil .nil) (Tr.node (0) (Tr.node (-385505011565150346954510408) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (822368421052631578947368421) .nil .nil) (Tr.node (0) (Tr.node
    (-480307396733909702209414024) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3463 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1168224299065420560747663552) .nil (Tr.node (0) (Tr.node
    (-371747211895910780669144981) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-866551126516464471403812824) .nil .nil) (Tr.node (0) (Tr.node (400641025641025641025641025)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3464 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (617283950617283950617283950) .nil .nil) (Tr.node (0)
    (Tr.node (360750360750360750360750360) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0)
    (Tr.node (365497076023391812865497076) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3465 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5379768334268629717879027118) (Tr.node (-2339447683835438937479753809)
    (Tr.node (0) branch3339 branch3222) (Tr.node (0) branch3460 branch3461)) (Tr.node (0)
    (Tr.node (2449156746031746031746031747) branch3341 branch3098) (Tr.node (0) branch3342
    branch3462))) (Tr.node (0) (Tr.node (3950227751919481242789513468) (Tr.node
    (-1564801178203240058910162004) branch3343 branch2968) (Tr.node (0) branch3344 branch3226))
    (Tr.node (0) (Tr.node (2545544733044733044733044736) branch3345 branch3463) (Tr.node (0)
    branch3346 branch3464))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `7350982930371845710341973298`. -/
def branch3466 : Tr ℤ :=
  (Tr.node (7350982930371845710341973298) (Tr.node (-10146170706992294618746749998) (Tr.node
    (-7322982277854307877842862796) (Tr.node (8335763022857754291712502438) branch3355
    branch3362) (Tr.node (0) branch3369 branch3377)) (Tr.node (0) (Tr.node
    (-6258148335852452951657242176) branch3384 branch3392) (Tr.node (0) branch3399 branch3407)))
    (Tr.node (0) (Tr.node (-9259426894259583969478761683) (Tr.node
    (-5653734522803611503372834023) branch3414 branch3420) (Tr.node (0) branch3428 branch3436))
    (Tr.node (0) (Tr.node (0) branch3445 branch3452) (Tr.node (0) branch3459 branch3465))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3467 : Tr ℤ :=
  (Tr.node (0) (Tr.node (892857142857142857142857143) .nil (Tr.node (0) (Tr.node
    (295508274231678486997635933) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-781250000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1388888888888888888888888889`. -/
def branch3468 : Tr ℤ :=
  (Tr.node (1388888888888888888888888889) (Tr.node (679347826086956521739130435) (Tr.node
    (377643504531722054380664652) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-679347826086956521739130434) .nil .nil) (Tr.node (0) (Tr.node (333333333333333333333333333)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3469 : Tr ℤ :=
  (Tr.node (0) (Tr.node (986842105263157894736842105) (Tr.node (527426160337552742616033755) .nil
    .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (-446428571428571428571428571) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1273148148148148148148148149`. -/
def branch3470 : Tr ℤ :=
  (Tr.node (1273148148148148148148148149) (Tr.node (899280575539568345323741007) (Tr.node
    (-385802469135802469135802469) .nil .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3471 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1008064516129032258064516129) (Tr.node (-365497076023391812865497076)
    .nil .nil) (Tr.node (0) (Tr.node (-367647058823529411764705882) .nil .nil) .nil)) (Tr.node
    (0) .nil (Tr.node (0) (Tr.node (-452898550724637681159420289) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1736111111111111111111111111`. -/
def branch3472 : Tr ℤ :=
  (Tr.node (1736111111111111111111111111) (Tr.node (868055555555555555555555556) (Tr.node
    (-548245614035087719298245614) .nil .nil) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node (356125356125356125356125356)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3473 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1144688644688644688644688645) (Tr.node (-637755102040816326530612244)
    .nil .nil) (Tr.node (0) (Tr.node (-385802469135802469135802469) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (786163522012578616352201257) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4136534115159558333432297281`. -/
def branch3474 : Tr ℤ :=
  (Tr.node (-4136534115159558333432297281) (Tr.node (0) (Tr.node (-2116660466269841269841269843)
    (Tr.node (-1832561728395061728395061729) branch3349 branch3467) (Tr.node (0) branch3350
    branch3351)) (Tr.node (0) (Tr.node (-1798115079365079365079365081) branch3468 branch3469)
    (Tr.node (0) branch3470 branch3352))) (Tr.node (0) (Tr.node (3091104497354497354497354500)
    (Tr.node (-1355229591836734693877551022) branch3233 branch3110) (Tr.node (0) branch3353
    branch3111)) (Tr.node (0) (Tr.node (2305629041740152851263962377) branch3235 branch3471)
    (Tr.node (0) branch3472 branch3473))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1350308641975308641975308642`. -/
def branch3475 : Tr ℤ :=
  (Tr.node (-1350308641975308641975308642) (Tr.node (744047619047619047619047619) (Tr.node
    (443262411347517730496453900) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-425170068027210884353741496) .nil .nil) (Tr.node (0) (Tr.node (386996904024767801857585139)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3476 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1086956521739130434782608695) (Tr.node (555555555555555555555555555)
    .nil .nil) (Tr.node (0) (Tr.node (304136253041362530413625304) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (757575757575757575757575757) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1736111111111111111111111112`. -/
def branch3477 : Tr ℤ :=
  (Tr.node (1736111111111111111111111112) (Tr.node (762195121951219512195121951) (Tr.node
    (407166123778501628664495114) .nil .nil) (Tr.node (0) (Tr.node (304878048780487804878048780)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-753012048192771084337349397) .nil .nil) (Tr.node
    (0) (Tr.node (-425170068027210884353741496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3478 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969698) (Tr.node (-631313131313131313131313131)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) .nil (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3479 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1041666666666666666666666666) (Tr.node (-372023809523809523809523809)
    .nil .nil) (Tr.node (0) (Tr.node (-361271676300578034682080924) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-811688311688311688311688311) .nil .nil) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1531862745098039215686274511`. -/
def branch3480 : Tr ℤ :=
  (Tr.node (1531862745098039215686274511) (Tr.node (0) (Tr.node (-534188034188034188034188034)
    .nil .nil) (Tr.node (0) (Tr.node (-214776632302405498281786941) .nil .nil) .nil)) (Tr.node
    (0) .nil (Tr.node (0) (Tr.node (-419463087248322147651006711) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch3481 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-822368421052631578947368421) .nil .nil)
    (Tr.node (0) (Tr.node (-702247191011235955056179775) .nil .nil) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3482 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969697) (Tr.node (563063063063063063063063063) .nil
    .nil) (Tr.node (0) (Tr.node (-257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (641025641025641025641025641) .nil .nil) (Tr.node (0) (Tr.node
    (398089171974522292993630573) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1685049019607843137254901963`. -/
def branch3483 : Tr ℤ :=
  (Tr.node (-1685049019607843137254901963) (Tr.node (0) (Tr.node (510204081632653061224489795)
    .nil .nil) (Tr.node (0) (Tr.node (333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-548245614035087719298245614) .nil .nil) (Tr.node (0) (Tr.node
    (322997416020671834625322997) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3484 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2923277573549927822706543702) (Tr.node (2673350041771094402673350042)
    (Tr.node (-1562500000000000000000000001) branch3356 branch3114) (Tr.node (0) branch3357
    branch3358)) (Tr.node (0) (Tr.node (0) branch3475 branch3476) (Tr.node (0) branch3477
    branch3478))) (Tr.node (0) (Tr.node (-2579365079365079365079365081) (Tr.node (0) branch3241
    branch3479) (Tr.node (0) branch3480 branch3360)) (Tr.node (0) (Tr.node
    (2347883597883597883597883599) branch3481 branch3482) (Tr.node (0) branch3483 branch3361))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3485 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (-560538116591928251121076233)
    .nil .nil) (Tr.node (0) (Tr.node (310945273631840796019900497) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (744047619047619047619047619) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3486 : Tr ℤ :=
  (Tr.node (0) (Tr.node (892857142857142857142857143) .nil (Tr.node (0) (Tr.node
    (336927223719676549865229110) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (771604938271604938271604938) .nil .nil) (Tr.node (0) (Tr.node (425170068027210884353741496)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1005116959064327485380116959`. -/
def branch3487 : Tr ℤ :=
  (Tr.node (1005116959064327485380116959) (Tr.node (-815217391304347826086956522) (Tr.node
    (490196078431372549019607843) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (338753387533875338753387533) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3488 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-992063492063492063492063492) (Tr.node (516528925619834710743801652)
    .nil .nil) (Tr.node (0) (Tr.node (-368731563421828908554572271) .nil .nil) .nil)) (Tr.node
    (0) .nil (Tr.node (0) (Tr.node (340599455040871934604904632) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3489 : Tr ℤ :=
  (Tr.node (0) (Tr.node (822368421052631578947368421) .nil (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-766871165644171779141104294) .nil .nil) (Tr.node (0) (Tr.node (396825396825396825396825396)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4418203269123226452507910429`. -/
def branch3490 : Tr ℤ :=
  (Tr.node (-4418203269123226452507910429) (Tr.node (4320499797473481684007999801) (Tr.node
    (2628968253968253968253968255) (Tr.node (1339285714285714285714285716) branch3363 branch3485)
    (Tr.node (0) branch3364 branch3365)) (Tr.node (0) (Tr.node (2232142857142857142857142859)
    branch3247 branch3486) (Tr.node (0) branch3248 branch3366))) (Tr.node (0) (Tr.node
    (3125826719576719576719576724) (Tr.node (1781204906204906204906204908) branch3367 branch3127)
    (Tr.node (0) branch3250 branch3368)) (Tr.node (0) (Tr.node (-1576858813700918964076858814)
    branch3487 branch3488) (Tr.node (0) branch3489 branch2993))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3491 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1008064516129032258064516129) (Tr.node (-390625000000000000000000000)
    .nil .nil) (Tr.node (0) (Tr.node (-358166189111747851002865329) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (661375661375661375661375661) .nil .nil) (Tr.node (0) (Tr.node
    (420875420875420875420875420) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3492 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-578703703703703703703703704) (Tr.node (382262996941896024464831804)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-690607734806629834254143646) .nil .nil) (Tr.node (0)
    (Tr.node (353107344632768361581920903) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1736111111111111111111111111`. -/
def branch3493 : Tr ℤ :=
  (Tr.node (1736111111111111111111111111) (Tr.node (925925925925925925925925925) (Tr.node
    (-545851528384279475982532751) .nil .nil) (Tr.node (0) (Tr.node (291375291375291375291375291)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-757575757575757575757575757) .nil .nil) (Tr.node
    (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3494 : Tr ℤ :=
  (Tr.node (0) (Tr.node (972222222222222222222222223) .nil (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-939849624060150375939849624) .nil .nil) (Tr.node (0) (Tr.node
    (-478927203065134099616858237) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3495 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) .nil .nil) (Tr.node (0)
    (Tr.node (347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-816993464052287581699346405) .nil .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1609848484848484848484848485`. -/
def branch3496 : Tr ℤ :=
  (Tr.node (1609848484848484848484848485) (Tr.node (-892857142857142857142857143) .nil (Tr.node
    (0) (Tr.node (-346260387811634349030470914) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (644329896907216494845360824) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1060956790123456790123456791`. -/
def branch3497 : Tr ℤ :=
  (Tr.node (1060956790123456790123456791) (Tr.node (-710227272727272727272727272) (Tr.node
    (496031746031746031746031746) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (586854460093896713615023474) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1420454545454545454545454547`. -/
def branch3498 : Tr ℤ :=
  (Tr.node (-1420454545454545454545454547) (Tr.node (0) (Tr.node (484496124031007751937984496)
    .nil .nil) (Tr.node (0) (Tr.node (265392781316348195329087048) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (-432525951557093425605536332) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3499 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4657290091504630461129869048) (Tr.node (-2204479548229548229548229552)
    (Tr.node (-2170138888888888888888888889) branch3254 branch3491) (Tr.node (0) branch3370
    branch3371)) (Tr.node (0) (Tr.node (-1724300831443688586545729404) branch3492 branch3132)
    (Tr.node (0) branch3493 branch3494))) (Tr.node (0) (Tr.node (-2748479996287013830873479997)
    (Tr.node (-1517857142857142857142857144) branch3373 branch3495) (Tr.node (0) branch3496
    branch3375)) (Tr.node (0) (Tr.node (0) branch3497 branch3136) (Tr.node (0) branch3498
    branch3376))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3500 : Tr ℤ :=
  (Tr.node (0) (Tr.node (852272727272727272727272727) (Tr.node (-559284116331096196868008948)
    .nil .nil) (Tr.node (0) (Tr.node (266524520255863539445628997) .nil .nil) .nil)) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1313813813813813813813813814`. -/
def branch3501 : Tr ℤ :=
  (Tr.node (-1313813813813813813813813814) (Tr.node (651041666666666666666666667) (Tr.node
    (-505050505050505050505050505) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3502 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1068376068376068376068376068) (Tr.node (-580046403712296983758700696)
    .nil .nil) (Tr.node (0) (Tr.node (350140056022408963585434173) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (718390804597701149425287356) .nil .nil) (Tr.node (0) (Tr.node
    (-277777777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3503 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1019813519813519813519813520) (Tr.node (-462962962962962962962962962)
    .nil .nil) .nil) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3504 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969697) .nil (Tr.node (0) (Tr.node
    (314070351758793969849246231) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (730994152046783625730994152) .nil .nil) (Tr.node (0) (Tr.node (-440917107583774250440917107)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1283212560386473429951690822`. -/
def branch3505 : Tr ℤ :=
  (Tr.node (1283212560386473429951690822) (Tr.node (744047619047619047619047619) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node
    (-406504065040650406504065040) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3506 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) (Tr.node (555555555555555555555555555)
    .nil .nil) (Tr.node (0) (Tr.node (-228937728937728937728937728) .nil .nil) .nil)) (Tr.node
    (0) .nil (Tr.node (0) (Tr.node (-453720508166969147005444646) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1613849765258215962441314555`. -/
def branch3507 : Tr ℤ :=
  (Tr.node (-1613849765258215962441314555) (Tr.node (-771604938271604938271604938) (Tr.node
    (514403292181069958847736625) .nil .nil) (Tr.node (0) (Tr.node (-351617440225035161744022503)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-764525993883792048929663608) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3508 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2175340497708918761550340503) (Tr.node (2418745275888133030990173849)
    (Tr.node (-1488095238095238095238095239) branch3378 branch3500) (Tr.node (0) branch3379
    branch3380)) (Tr.node (0) (Tr.node (1984126984126984126984126985) branch3501 branch3502)
    (Tr.node (0) branch3262 branch3503))) (Tr.node (0) (Tr.node (2945188492063492063492063493)
    (Tr.node (1870173745173745173745173746) branch3007 branch3504) (Tr.node (0) branch3381
    branch3382)) (Tr.node (0) (Tr.node (2159804894179894179894179897) branch3505 branch3506)
    (Tr.node (0) branch3507 branch3383))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3509 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) .nil .nil) (Tr.node (0)
    (Tr.node (-270562770562770562770562770) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-793650793650793650793650793) .nil .nil) (Tr.node (0) (Tr.node (328083989501312335958005249)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3510 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1096491228070175438596491228) (Tr.node (438596491228070175438596491)
    .nil .nil) (Tr.node (0) (Tr.node (-366032210834553440702781844) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node
    (393081761006289308176100628) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1364087301587301587301587302`. -/
def branch3511 : Tr ℤ :=
  (Tr.node (1364087301587301587301587302) (Tr.node (-923645320197044334975369458) (Tr.node
    (452898550724637681159420289) .nil .nil) (Tr.node (0) (Tr.node (262054507337526205450733752)
    .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-425894378194207836456558773) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1302083333333333333333333334`. -/
def branch3512 : Tr ℤ :=
  (Tr.node (1302083333333333333333333334) (Tr.node (-825991189427312775330396476) (Tr.node
    (-517598343685300207039337474) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) .nil .nil) (Tr.node (0) (Tr.node (357142857142857142857142857)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1967592592592592592592592593`. -/
def branch3513 : Tr ℤ :=
  (Tr.node (1967592592592592592592592593) (Tr.node (892857142857142857142857143) (Tr.node
    (415282392026578073089700996) .nil .nil) (Tr.node (0) (Tr.node (322997416020671834625322997)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-773993808049535603715170278) .nil .nil) (Tr.node
    (0) (Tr.node (359195402298850574712643678) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3514 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3168412329003560402741467362) (Tr.node (-2122832157554379776601998827)
    (Tr.node (1880787037037037037037037039) branch3385 branch3509) (Tr.node (0) branch3267
    branch3386)) (Tr.node (0) (Tr.node (0) branch3148 branch3510) (Tr.node (0) branch3511
    branch3387))) (Tr.node (0) (Tr.node (0) (Tr.node (1785714285714285714285714287) branch3388
    branch3150) (Tr.node (0) branch3269 branch3389)) (Tr.node (0) (Tr.node
    (-1712018140589569160997732429) branch3512 branch3390) (Tr.node (0) branch3513 branch3391))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3515 : Tr ℤ :=
  (Tr.node (0) (Tr.node (822368421052631578947368421) (Tr.node (420875420875420875420875420) .nil
    .nil) (Tr.node (0) (Tr.node (-356633380884450784593437945) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (686813186813186813186813186) .nil .nil) (Tr.node (0) (Tr.node
    (416666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1388888888888888888888888888`. -/
def branch3516 : Tr ℤ :=
  (Tr.node (-1388888888888888888888888888) (Tr.node (-791139240506329113924050633) .nil .nil)
    (Tr.node (0) (Tr.node (-684931506849315068493150684) .nil .nil) (Tr.node (0) (Tr.node
    (372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3517 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1083815028901734104046242775) .nil (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (621890547263681592039800995) .nil .nil) (Tr.node (0) (Tr.node (420875420875420875420875420)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1488095238095238095238095239`. -/
def branch3518 : Tr ℤ :=
  (Tr.node (-1488095238095238095238095239) (Tr.node (0) (Tr.node (510204081632653061224489795)
    .nil .nil) (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (-263713080168776371308016877) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3519 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1034278959810874704491725769) .nil (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (-476190476190476190476190476) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3520 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1033057851239669421487603305) (Tr.node (-572082379862700228832951945)
    .nil .nil) (Tr.node (0) (Tr.node (338753387533875338753387533) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-595238095238095238095238095) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1553362573099415204678362573`. -/
def branch3521 : Tr ℤ :=
  (Tr.node (1553362573099415204678362573) (Tr.node (822368421052631578947368421) .nil (Tr.node
    (0) (Tr.node (318877551020408163265306122) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node (-325520833333333333333333333)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1023065476190476190476190477`. -/
def branch3522 : Tr ℤ :=
  (Tr.node (1023065476190476190476190477) (Tr.node (-672043010752688172043010752) (Tr.node
    (449640287769784172661870503) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-700280112044817927170868347) .nil .nil) (Tr.node (0) (Tr.node
    (-284090909090909090909090909) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3523 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1136363636363636363636363637) .nil (Tr.node (0) (Tr.node
    (-369276218611521418020679468) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-853242320819112627986348122) .nil .nil) (Tr.node (0) (Tr.node (378787878787878787878787878)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4513648601392996412390454800`. -/
def branch3524 : Tr ℤ :=
  (Tr.node (-4513648601392996412390454800) (Tr.node (4442211290712752701056794629) (Tr.node
    (2749531525573192239858906526) (Tr.node (0) branch3273 branch3515) (Tr.node (0) branch3393
    branch3154)) (Tr.node (0) (Tr.node (-1917989417989417989417989421) branch3516 branch3517)
    (Tr.node (0) branch3518 branch3519))) (Tr.node (0) (Tr.node (-2208522297808012093726379442)
    (Tr.node (-1431940700808625336927223723) branch3395 branch3520) (Tr.node (0) branch3521
    branch3397)) (Tr.node (0) (Tr.node (0) branch3522 branch3523) (Tr.node (0) branch3280
    branch3398))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3525 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1013513513513513513513513514) (Tr.node (541125541125541125541125541)
    .nil .nil) (Tr.node (0) (Tr.node (268817204301075268817204301) .nil .nil) .nil)) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3526 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-588235294117647058823529411) .nil .nil) (Tr.node (0)
    (Tr.node (320512820512820512820512820) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-841750841750841750841750841) .nil .nil) (Tr.node (0) (Tr.node
    (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1806972789115646258503401361`. -/
def branch3527 : Tr ℤ :=
  (Tr.node (1806972789115646258503401361) (Tr.node (844594594594594594594594595) .nil (Tr.node
    (0) (Tr.node (-350631136044880785413744740) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (631313131313131313131313131) .nil .nil) (Tr.node (0) (Tr.node (-427350427350427350427350427)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3528 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1064476885644768856447688564) (Tr.node (-636132315521628498727735368)
    .nil .nil) (Tr.node (0) (Tr.node (-239463601532567049808429118) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (706214689265536723163841807) .nil .nil) (Tr.node (0) (Tr.node
    (-479846449136276391554702495) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3529 : Tr ℤ :=
  (Tr.node (0) (Tr.node (919117647058823529411764706) (Tr.node (432525951557093425605536332) .nil
    .nil) (Tr.node (0) (Tr.node (-277777777777777777777777777) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (771604938271604938271604938) .nil .nil) (Tr.node (0) (Tr.node
    (-445632798573975044563279857) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3530 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1073883161512027491408934708) (Tr.node (543478260869565217391304347)
    .nil .nil) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-915750915750915750915750915) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1644736842105263157894736842`. -/
def branch3531 : Tr ℤ :=
  (Tr.node (1644736842105263157894736842) (Tr.node (968992248062015503875968992) (Tr.node
    (462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (-354609929078014184397163120)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-778816199376947040498442367) .nil .nil) (Tr.node
    (0) (Tr.node (324675324675324675324675324) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3532 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5402503122628418077667386903) (Tr.node (0) (Tr.node
    (-1644736842105263157894736842) branch3400 branch3525) (Tr.node (0) branch3283 branch3401))
    (Tr.node (0) (Tr.node (-1766356949283778552071235000) branch3284 branch3526) (Tr.node (0)
    branch3527 branch3528))) (Tr.node (0) (Tr.node (-2225790635233359691564025932) (Tr.node
    (-2356150793650793650793650794) branch3163 branch3529) (Tr.node (0) branch3403 branch3530))
    (Tr.node (0) (Tr.node (-2052519240019240019240019243) branch3405 branch3166) (Tr.node (0)
    branch3531 branch3406))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3533 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-558659217877094972067039106) .nil .nil) (Tr.node (0)
    (Tr.node (340136054421768707482993197) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-782472613458528951486697965) .nil .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3534 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1068376068376068376068376068) .nil (Tr.node (0) (Tr.node
    (-363636363636363636363636363) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-823723228995057660626029654) .nil .nil) (Tr.node (0) (Tr.node
    (-446827524575513851653261840) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1441299790356394129979035641`. -/
def branch3535 : Tr ℤ :=
  (Tr.node (-1441299790356394129979035641) (Tr.node (-903614457831325301204819277) (Tr.node
    (505050505050505050505050505) .nil .nil) (Tr.node (0) (Tr.node (-226449275362318840579710144)
    .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-315656565656565656565656565) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3536 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1085069444444444444444444445) (Tr.node (-625782227784730913642052565)
    .nil .nil) (Tr.node (0) (Tr.node (-381388253241800152555301296) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-651041666666666666666666666) .nil .nil) (Tr.node (0) (Tr.node
    (-328947368421052631578947368) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3537 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1116071428571428571428571428) (Tr.node (-590318772136953955135773317)
    .nil .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-846023688663282571912013536) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1822916666666666666666666667`. -/
def branch3538 : Tr ℤ :=
  (Tr.node (-1822916666666666666666666667) (Tr.node (-939849624060150375939849624) (Tr.node
    (411184210526315789473684210) .nil .nil) (Tr.node (0) (Tr.node (292397660818713450292397660)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-578703703703703703703703703) .nil .nil) (Tr.node
    (0) (Tr.node (-428449014567266495287060839) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3539 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1076260762607626076260762608) (Tr.node (530785562632696390658174097)
    .nil .nil) (Tr.node (0) (Tr.node (289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (459558823529411764705882352) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4402028112859537959289235016`. -/
def branch3540 : Tr ℤ :=
  (Tr.node (-4402028112859537959289235016) (Tr.node (-2105168223589276220855168226) (Tr.node (0)
    (Tr.node (1591435185185185185185185187) branch3408 branch3533) (Tr.node (0) branch3409
    branch3410)) (Tr.node (0) (Tr.node (0) branch3041 branch3534) (Tr.node (0) branch3535
    branch3536))) (Tr.node (0) (Tr.node (2914186507936507936507936511) (Tr.node
    (1488095238095238095238095239) branch3042 branch3172) (Tr.node (0) branch3293 branch3412))
    (Tr.node (0) (Tr.node (-1833433795459111914808117342) branch3294 branch3537) (Tr.node (0)
    branch3538 branch3539))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3541 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) .nil (Tr.node (0) (Tr.node
    (-357398141529664045746962115) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (728862973760932944606413994) .nil .nil) (Tr.node (0) (Tr.node (363901018922852983988355167)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1240079365079365079365079365`. -/
def branch3542 : Tr ℤ :=
  (Tr.node (-1240079365079365079365079365) (Tr.node (-796178343949044585987261147) (Tr.node
    (-315656565656565656565656565) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-687757909215955983493810178) .nil .nil) (Tr.node (0) (Tr.node
    (-403551251008878127522195318) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3543 : Tr ℤ :=
  (Tr.node (0) (Tr.node (905797101449275362318840579) (Tr.node (-584795321637426900584795321)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (-450045004500450045004500450) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1657196969696969696969696970`. -/
def branch3544 : Tr ℤ :=
  (Tr.node (1657196969696969696969696970) (Tr.node (919117647058823529411764705) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (-349406009783368273934311670)
    .nil .nil) .nil)) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3545 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1045400238948626045400238949) (Tr.node (-434027777777777777777777777)
    .nil .nil) (Tr.node (0) (Tr.node (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-934579439252336448598130841) .nil .nil) (Tr.node (0) (Tr.node
    (-372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3546 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) (Tr.node (-574052812858783008036739380)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-813008130081300813008130081) .nil .nil) (Tr.node (0) (Tr.node
    (332446808510638297872340425) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3547 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0)
    (Tr.node (315656565656565656565656565) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node (-419815281276238455079764903)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1151591289782244556113902848`. -/
def branch3548 : Tr ℤ :=
  (Tr.node (-1151591289782244556113902848) (Tr.node (0) (Tr.node (-517063081695966907962771458)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-254065040650406504065040650) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3549 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1146788990825688073394495413) (Tr.node (-405844155844155844155844155)
    .nil .nil) (Tr.node (0) (Tr.node (355618776671408250355618776) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (712250712250712250712250712) .nil .nil) (Tr.node (0) (Tr.node
    (416666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1697530864197530864197530866`. -/
def branch3550 : Tr ℤ :=
  (Tr.node (-1697530864197530864197530866) (Tr.node (868055555555555555555555556) .nil (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703703) .nil .nil) (Tr.node (0) (Tr.node (376506024096385542168674698)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3551 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-2084235209235209235209235211) (Tr.node
    (1953125000000000000000000001) branch3297 branch3541) (Tr.node (0) branch3415 branch3416))
    (Tr.node (0) (Tr.node (-1984126984126984126984126985) branch3542 branch3543) (Tr.node (0)
    branch3544 branch3545))) (Tr.node (0) (Tr.node (3285938370231133389028125872) (Tr.node
    (1866024187452758881330309903) branch3418 branch3546) (Tr.node (0) branch3547 branch2924))
    (Tr.node (0) (Tr.node (2333416005291005291005291009) branch3548 branch3549) (Tr.node (0)
    branch3550 branch3419))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3552 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-989445910290237467018469657) (Tr.node (517598343685300207039337474)
    .nil .nil) (Tr.node (0) (Tr.node (192901234567901234567901234) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (-435919790758500435919790758) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1215277777777777777777777778`. -/
def branch3553 : Tr ℤ :=
  (Tr.node (1215277777777777777777777778) (Tr.node (723938223938223938223938224) (Tr.node
    (-506585612968591691995947315) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (512295081967213114754098360) .nil .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3554 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (544662309368191721132897603) .nil .nil) (Tr.node (0)
    (Tr.node (-364697301239970824215900802) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (688705234159779614325068870) .nil .nil) (Tr.node (0) (Tr.node (336021505376344086021505376)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1702724358974358974358974359`. -/
def branch3555 : Tr ℤ :=
  (Tr.node (1702724358974358974358974359) (Tr.node (-912408759124087591240875912) .nil (Tr.node
    (0) (Tr.node (328947368421052631578947368) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (710227272727272727272727272) .nil .nil) (Tr.node (0) (Tr.node (-424088210347752332485156912)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3556 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-385802469135802469135802469) .nil .nil) (Tr.node (0)
    (Tr.node (347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-807754442649434571890145395) .nil .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3557 : Tr ℤ :=
  (Tr.node (0) (Tr.node (710227272727272727272727272) (Tr.node (385802469135802469135802469) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-699300699300699300699300699) .nil .nil) (Tr.node (0)
    (Tr.node (372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1648681055155875299760191847`. -/
def branch3558 : Tr ℤ :=
  (Tr.node (-1648681055155875299760191847) (Tr.node (946969696969696969696969696) .nil (Tr.node
    (0) (Tr.node (-352360817477096546863988724) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-768049155145929339477726574) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `6721629559672931560052836563`. -/
def branch3559 : Tr ℤ :=
  (Tr.node (6721629559672931560052836563) (Tr.node (-2674246643544889158924246648) (Tr.node (0)
    (Tr.node (0) branch3421 branch3552) (Tr.node (0) branch3422 branch3423)) (Tr.node (0)
    (Tr.node (-1896912611198325484039769756) branch3553 branch3554) (Tr.node (0) branch3555
    branch3424))) (Tr.node (0) (Tr.node (3389550264550264550264550267) (Tr.node
    (1922123015873015873015873018) branch3425 branch3556) (Tr.node (0) branch3426 branch2816))
    (Tr.node (0) (Tr.node (-1597883597883597883597883599) branch3557 branch3061) (Tr.node (0)
    branch3558 branch3427))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3560 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-892857142857142857142857142) (Tr.node (470809792843691148775894538)
    .nil .nil) (Tr.node (0) (Tr.node (-358422939068100358422939068) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (694444444444444444444444444) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1370614035087719298245614035`. -/
def branch3561 : Tr ℤ :=
  (Tr.node (1370614035087719298245614035) (Tr.node (644329896907216494845360825) .nil .nil)
    (Tr.node (0) (Tr.node (589622641509433962264150943) .nil .nil) (Tr.node (0) (Tr.node
    (384024577572964669738863287) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3562 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1056338028169014084507042254) (Tr.node (-576701268742791234140715109)
    .nil .nil) (Tr.node (0) (Tr.node (271739130434782608695652173) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-548245614035087719298245614) .nil .nil) (Tr.node (0) (Tr.node
    (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3563 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-537056928034371643394199785) .nil .nil) (Tr.node (0)
    (Tr.node (288350634371395617070357554) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1175213675213675213675213676`. -/
def branch3564 : Tr ℤ :=
  (Tr.node (-1175213675213675213675213676) (Tr.node (771604938271604938271604939) .nil .nil)
    (Tr.node (0) .nil (Tr.node (0) (Tr.node (-410172272354388843314191960) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3565 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-968992248062015503875968992) (Tr.node (416666666666666666666666666)
    .nil .nil) (Tr.node (0) (Tr.node (-279017857142857142857142857) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (645994832041343669250645994) .nil .nil) (Tr.node (0) (Tr.node
    (-432900432900432900432900432) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3566 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3590252372460501892240631883) (Tr.node (-2247704637410519763460939933)
    (Tr.node (-1630434782608695652173913046) branch3429 branch3560) (Tr.node (0) branch3430
    branch3431)) (Tr.node (0) (Tr.node (-2597277336860670194003527338) branch3312 branch3192)
    (Tr.node (0) branch3313 branch3069))) (Tr.node (0) (Tr.node (3688964163881927039821776665)
    (Tr.node (-1533189033189033189033189036) branch3561 branch3562) (Tr.node (0) branch3563
    branch3433)) (Tr.node (0) (Tr.node (2591765873015873015873015874) branch3564 branch3434)
    (Tr.node (0) branch3565 branch3435))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3567 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-786163522012578616352201258) (Tr.node (378787878787878787878787878)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (566893424036281179138321995) .nil .nil) (Tr.node (0)
    (Tr.node (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3568 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1023391812865497076023391813) .nil (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (868055555555555555555555555) .nil .nil) (Tr.node (0) (Tr.node (394944707740916271721958925)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3569 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-570125427594070695553021664) .nil .nil) (Tr.node (0)
    (Tr.node (-359971202303815694744420446) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (750750750750750750750750750) .nil .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1117886178861788617886178863`. -/
def branch3570 : Tr ℤ :=
  (Tr.node (-1117886178861788617886178863) (Tr.node (811688311688311688311688311) (Tr.node
    (427350427350427350427350427) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-697350069735006973500697350) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3571 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (443262411347517730496453900)
    .nil .nil) (Tr.node (0) (Tr.node (-368459837877671333824613117) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (771604938271604938271604938) .nil .nil) (Tr.node (0) (Tr.node
    (434027777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1625295508274231678486997637`. -/
def branch3572 : Tr ℤ :=
  (Tr.node (-1625295508274231678486997637) (Tr.node (864055299539170506912442396) (Tr.node
    (520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node (263713080168776371308016877)
    .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node (402576489533011272141706924) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3573 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3986416087567403356877041092) (Tr.node (0) (Tr.node
    (1860119047619047619047619048) branch3437 branch3198) (Tr.node (0) branch3438 branch3439))
    (Tr.node (0) (Tr.node (2062447786131996658312447786) branch3567 branch3199) (Tr.node (0)
    branch3319 branch3568))) (Tr.node (0) (Tr.node (-1829805996472663139329806002) (Tr.node
    (1674107142857142857142857144) branch3441 branch3569) (Tr.node (0) branch3442 branch3443))
    (Tr.node (0) (Tr.node (0) branch3570 branch3571) (Tr.node (0) branch3572 branch3444))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3574 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-799573560767590618336886994) (Tr.node (487329434697855750487329434)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-404203718674211802748585286) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3575 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1096491228070175438596491228) (Tr.node (-434027777777777777777777777)
    .nil .nil) (Tr.node (0) (Tr.node (-366300366300366300366300366) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-837520938023450586264656616) .nil .nil) (Tr.node (0) (Tr.node
    (337837837837837837837837837) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3576 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-925925925925925925925925926) (Tr.node (-372023809523809523809523809)
    .nil .nil) (Tr.node (0) (Tr.node (-349895031490552834149755073) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-756429652042360060514372163) .nil .nil) (Tr.node (0) (Tr.node
    (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3577 : Tr ℤ :=
  (Tr.node (0) (Tr.node (911458333333333333333333334) (Tr.node (595238095238095238095238095) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-578703703703703703703703703) .nil .nil) (Tr.node (0)
    (Tr.node (-478468899521531100478468899) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3578 : Tr ℤ :=
  (Tr.node (0) (Tr.node (976562500000000000000000000) .nil (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (410509031198686371100164203) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1341540404040404040404040404`. -/
def branch3579 : Tr ℤ :=
  (Tr.node (1341540404040404040404040404) (Tr.node (686813186813186813186813187) (Tr.node
    (388198757763975155279503105) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (649350649350649350649350649) .nil .nil) (Tr.node (0) (Tr.node (-409500409500409500409500409)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3580 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3593072862501771586627940037) (Tr.node (-3635499338624338624338624342)
    (Tr.node (-1602564102564102564102564103) branch3446 branch3206) (Tr.node (0) branch3325
    branch3447)) (Tr.node (0) (Tr.node (0) branch3574 branch3575) (Tr.node (0) branch3576
    branch3577))) (Tr.node (0) (Tr.node (-2674196753144121565174196755) (Tr.node
    (2035189075630252100840336137) branch3448 branch3578) (Tr.node (0) branch3328 branch3449))
    (Tr.node (0) (Tr.node (-1963279273061881757533931449) branch3579 branch3450) (Tr.node (0)
    branch2957 branch3451))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3581 : Tr ℤ :=
  (Tr.node (0) (Tr.node (992063492063492063492063492) (Tr.node (-562429696287964004499437570)
    .nil .nil) (Tr.node (0) (Tr.node (-356887937187723054960742326) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-578703703703703703703703703) .nil .nil) (Tr.node (0) (Tr.node
    (-284090909090909090909090909) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3582 : Tr ℤ :=
  (Tr.node (0) (Tr.node (992063492063492063492063492) (Tr.node (437062937062937062937062937) .nil
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-831946755407653910149750415) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1680107526881720430107526882`. -/
def branch3583 : Tr ℤ :=
  (Tr.node (1680107526881720430107526882) (Tr.node (852272727272727272727272727) (Tr.node
    (473484848484848484848484848) .nil .nil) (Tr.node (0) (Tr.node (-217013888888888888888888888)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (563063063063063063063063063) .nil .nil) (Tr.node (0)
    (Tr.node (392464678178963893249607535) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3584 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-964506172839506172839506173) (Tr.node (524109014675052410901467505)
    .nil .nil) (Tr.node (0) (Tr.node (-383141762452107279693486590) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (877192982456140350877192982) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3585 : Tr ℤ :=
  (Tr.node (0) (Tr.node (901442307692307692307692307) (Tr.node (476190476190476190476190476) .nil
    .nil) (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (424448217317487266553480475) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1356015779092702169625246549`. -/
def branch3586 : Tr ℤ :=
  (Tr.node (-1356015779092702169625246549) (Tr.node (880281690140845070422535211) (Tr.node
    (-533617929562433297758804695) .nil .nil) (Tr.node (0) (Tr.node
    (-345065562456866804692891649) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-734214390602055800293685756) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1140132669983416252072968492`. -/
def branch3587 : Tr ℤ :=
  (Tr.node (-1140132669983416252072968492) (Tr.node (744047619047619047619047619) (Tr.node
    (476190476190476190476190476) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (390625000000000000000000000) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3588 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) (Tr.node (307503075030750307503075030) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (744047619047619047619047619) .nil .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1860119047619047619047619048`. -/
def branch3589 : Tr ℤ :=
  (Tr.node (-1860119047619047619047619048) (Tr.node (791139240506329113924050633) .nil (Tr.node
    (0) (Tr.node (-352858151023288637967537050) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-770416024653312788906009244) .nil .nil) (Tr.node (0) (Tr.node (393081761006289308176100628)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4778571474788275401570761374`. -/
def branch3590 : Tr ℤ :=
  (Tr.node (-4778571474788275401570761374) (Tr.node (0) (Tr.node (-2011104149262043998886104150)
    (Tr.node (-1549586776859504132231404961) branch3453 branch3581) (Tr.node (0) branch3454
    branch3215)) (Tr.node (0) (Tr.node (2306547619047619047619047620) branch3333 branch3582)
    (Tr.node (0) branch3583 branch3584))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1612103174603174603174603176) branch3456 branch3585) (Tr.node (0) branch3586 branch3457))
    (Tr.node (0) (Tr.node (2026014109347442680776014113) branch3587 branch3588) (Tr.node (0)
    branch3589 branch3458))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3591 : Tr ℤ :=
  (Tr.node (0) (Tr.node (919117647058823529411764706) (Tr.node (425170068027210884353741496) .nil
    .nil) (Tr.node (0) (Tr.node (298685782556750298685782556) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-800000000000000000000000000) .nil .nil) (Tr.node (0) (Tr.node
    (-439753737906772207563764291) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1488095238095238095238095238`. -/
def branch3592 : Tr ℤ :=
  (Tr.node (1488095238095238095238095238) (Tr.node (-806451612903225806451612903) .nil .nil)
    (Tr.node (0) (Tr.node (631313131313131313131313131) .nil .nil) (Tr.node (0) (Tr.node
    (-308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3593 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1112759643916913946587537092) (Tr.node (-588928150765606595995288574)
    .nil .nil) (Tr.node (0) (Tr.node (275330396475770925110132158) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-520833333333333333333333333) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3594 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (700280112044817927170868347) .nil .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3595 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (-446428571428571428571428571)
    .nil .nil) (Tr.node (0) (Tr.node (-363108206245461147421931735) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-821018062397372742200328407) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1639660493827160493827160494`. -/
def branch3596 : Tr ℤ :=
  (Tr.node (1639660493827160493827160494) (Tr.node (0) (Tr.node (403225806451612903225806451)
    .nil .nil) (Tr.node (0) (Tr.node (334224598930481283422459893) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (617283950617283950617283950) .nil .nil) (Tr.node (0) (Tr.node
    (400641025641025641025641025) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3597 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1009227220299884659746251442) (Tr.node (-624219725343320848938826466)
    .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-473036896877956480605487228) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1453488372093023255813953489`. -/
def branch3598 : Tr ℤ :=
  (Tr.node (-1453488372093023255813953489) (Tr.node (-974025974025974025974025974) (Tr.node
    (508130081300813008130081300) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-504032258064516129032258064) .nil .nil) (Tr.node (0) (Tr.node (360750360750360750360750360)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3599 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5324653695820657936573912479) (Tr.node (-1999311629413670229996760612)
    (Tr.node (0) branch3339 branch3591) (Tr.node (0) branch3460 branch3461)) (Tr.node (0)
    (Tr.node (2159804894179894179894179896) branch3592 branch3593) (Tr.node (0) branch3594
    branch3462))) (Tr.node (0) (Tr.node (3679664981356710680018950698) (Tr.node
    (-1779577810505645557191948945) branch3343 branch3595) (Tr.node (0) branch3596 branch3597))
    (Tr.node (0) (Tr.node (2545544733044733044733044736) branch3345 branch3463) (Tr.node (0)
    branch3598 branch3464))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `4765477985491936413385208610`. -/
def branch3600 : Tr ℤ :=
  (Tr.node (4765477985491936413385208610) (Tr.node (-10172057001301368158061065448) (Tr.node
    (-7638676665454027398303891217) (Tr.node (7867936007296632201380790115) branch3474
    branch3484) (Tr.node (0) branch3490 branch3499)) (Tr.node (0) (Tr.node
    (-5915663016571948032637431277) branch3508 branch3514) (Tr.node (0) branch3524 branch3532)))
    (Tr.node (0) (Tr.node (-8458054153401979000771231891) (Tr.node
    (-6334458037716816443531952079) branch3540 branch3551) (Tr.node (0) branch3559 branch3566))
    (Tr.node (0) (Tr.node (0) branch3573 branch3580) (Tr.node (0) branch3590 branch3599))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `985360360360360360360360361`. -/
def branch3601 : Tr ℤ :=
  (Tr.node (985360360360360360360360361) (Tr.node (-651041666666666666666666666) (Tr.node
    (462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (541125541125541125541125541) .nil .nil) (Tr.node (0)
    (Tr.node (292740046838407494145199063) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1388888888888888888888888889`. -/
def branch3602 : Tr ℤ :=
  (Tr.node (1388888888888888888888888889) (Tr.node (679347826086956521739130435) (Tr.node
    (377643504531722054380664652) .nil .nil) (Tr.node (0) (Tr.node (318877551020408163265306122)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-679347826086956521739130434) .nil .nil) (Tr.node
    (0) (Tr.node (333333333333333333333333333) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1215277777777777777777777778`. -/
def branch3603 : Tr ℤ :=
  (Tr.node (-1215277777777777777777777778) (Tr.node (-756048387096774193548387097) (Tr.node
    (-372023809523809523809523809) .nil .nil) (Tr.node (0) (Tr.node (246548323471400394477317554)
    .nil .nil) .nil)) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3604 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-365497076023391812865497076)
    .nil .nil) (Tr.node (0) (Tr.node (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (-416666666666666666666666666) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3605 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-959429824561403508771929825) (Tr.node (534188034188034188034188034)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (668449197860962566844919786) .nil .nil) (Tr.node (0)
    (Tr.node (-466417910447761194029850746) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1240079365079365079365079365`. -/
def branch3606 : Tr ℤ :=
  (Tr.node (1240079365079365079365079365) (Tr.node (0) (Tr.node (-512295081967213114754098360)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-694444444444444444444444444) .nil .nil) (Tr.node (0)
    (Tr.node (304136253041362530413625304) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4078073230805816836833657825`. -/
def branch3607 : Tr ℤ :=
  (Tr.node (-4078073230805816836833657825) (Tr.node (0) (Tr.node (-1791139632936507936507936510)
    (Tr.node (-1832561728395061728395061729) branch3601 branch3467) (Tr.node (0) branch3350
    branch3351)) (Tr.node (0) (Tr.node (-1798115079365079365079365081) branch3602 branch3469)
    (Tr.node (0) branch3470 branch3352))) (Tr.node (0) (Tr.node (2830687830687830687830687834)
    (Tr.node (-1355229591836734693877551022) branch3603 branch3110) (Tr.node (0) branch3604
    branch3605)) (Tr.node (0) (Tr.node (2074147560258671369782480896) branch3606 branch3471)
    (Tr.node (0) branch3472 branch3473))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3608 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444444) (Tr.node (368731563421828908554572271) .nil
    .nil) (Tr.node (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (-393081761006289308176100628) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1245471014492753623188405799`. -/
def branch3609 : Tr ℤ :=
  (Tr.node (-1245471014492753623188405799) (Tr.node (850340136054421768707482993) (Tr.node
    (478927203065134099616858237) .nil .nil) (Tr.node (0) (Tr.node (-341530054644808743169398907)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (661375661375661375661375661) .nil .nil) (Tr.node (0)
    (Tr.node (217013888888888888888888888) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1060956790123456790123456791`. -/
def branch3610 : Tr ℤ :=
  (Tr.node (-1060956790123456790123456791) (Tr.node (744047619047619047619047619) (Tr.node
    (443262411347517730496453900) .nil .nil) (Tr.node (0) (Tr.node (250501002004008016032064128)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-425170068027210884353741496) .nil .nil) (Tr.node
    (0) (Tr.node (386996904024767801857585139) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1257183908045977011494252873`. -/
def branch3611 : Tr ℤ :=
  (Tr.node (-1257183908045977011494252873) (Tr.node (0) (Tr.node (-500000000000000000000000000)
    .nil .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-672043010752688172043010752) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3612 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1052188552188552188552188552) (Tr.node (-462962962962962962962962962)
    .nil .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-905797101449275362318840579) .nil .nil) (Tr.node (0) (Tr.node
    (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch3613 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-822368421052631578947368421) .nil (Tr.node
    (0) (Tr.node (308641975308641975308641975) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-702247191011235955056179775) .nil .nil) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1378676470588235294117647062`. -/
def branch3614 : Tr ℤ :=
  (Tr.node (-1378676470588235294117647062) (Tr.node (0) (Tr.node (510204081632653061224489795)
    .nil .nil) (Tr.node (0) (Tr.node (333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-548245614035087719298245614) .nil .nil) (Tr.node (0) (Tr.node
    (322997416020671834625322997) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3615 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3171293446565800838579559575) (Tr.node (2673350041771094402673350042)
    (Tr.node (-1562500000000000000000000001) branch3608 branch3114) (Tr.node (0) branch3609
    branch3358)) (Tr.node (0) (Tr.node (0) branch3610 branch3476) (Tr.node (0) branch3477
    branch3478))) (Tr.node (0) (Tr.node (-2473631996658312447786131998) (Tr.node (0) branch3611
    branch3479) (Tr.node (0) branch3480 branch3612)) (Tr.node (0) (Tr.node
    (2533895502645502645502645503) branch3613 branch3482) (Tr.node (0) branch3614 branch3361))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1157407407407407407407407408`. -/
def branch3616 : Tr ℤ :=
  (Tr.node (-1157407407407407407407407408) (Tr.node (-520833333333333333333333333) (Tr.node
    (-490196078431372549019607843) .nil .nil) (Tr.node (0) (Tr.node (244618395303326810176125244)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (490196078431372549019607843) .nil .nil) (Tr.node (0)
    (Tr.node (-391849529780564263322884012) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3617 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-844594594594594594594594595) .nil (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-714285714285714285714285714) .nil .nil) (Tr.node (0) (Tr.node
    (-412541254125412541254125412) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1041666666666666666666666667`. -/
def branch3618 : Tr ℤ :=
  (Tr.node (-1041666666666666666666666667) (Tr.node (786163522012578616352201257) .nil (Tr.node
    (0) (Tr.node (-333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node (301204819277108433734939759)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1318565400843881856540084388`. -/
def branch3619 : Tr ℤ :=
  (Tr.node (1318565400843881856540084388) (Tr.node (-762195121951219512195121951) .nil (Tr.node
    (0) (Tr.node (288018433179723502304147465) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3620 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-531914893617021276595744680) .nil .nil) (Tr.node (0)
    (Tr.node (-344352617079889807162534435) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-730994152046783625730994152) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3621 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-972222222222222222222222223) (Tr.node (461254612546125461254612546)
    .nil .nil) (Tr.node (0) (Tr.node (-377643504531722054380664652) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (816993464052287581699346405) .nil .nil) (Tr.node (0) (Tr.node
    (-336021505376344086021505376) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1005116959064327485380116959`. -/
def branch3622 : Tr ℤ :=
  (Tr.node (1005116959064327485380116959) (Tr.node (-815217391304347826086956522) (Tr.node
    (490196078431372549019607843) .nil .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424)
    .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node (338753387533875338753387533) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3623 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1157407407407407407407407407) (Tr.node (-641025641025641025641025641)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (714285714285714285714285714) (Tr.node
    (268817204301075268817204301) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (454545454545454545454545454) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4274184961042418371699829621`. -/
def branch3624 : Tr ℤ :=
  (Tr.node (-4274184961042418371699829621) (Tr.node (4063298151382946704584131489) (Tr.node
    (2628968253968253968253968255) (Tr.node (1339285714285714285714285716) branch3616 branch3485)
    (Tr.node (0) branch3617 branch3365)) (Tr.node (0) (Tr.node (2232142857142857142857142859)
    branch3618 branch3486) (Tr.node (0) branch3248 branch3366))) (Tr.node (0) (Tr.node
    (3299437830687830687830687835) (Tr.node (1781204906204906204906204908) branch3619 branch3127)
    (Tr.node (0) branch3620 branch3621)) (Tr.node (0) (Tr.node (-1576858813700918964076858814)
    branch3622 branch3488) (Tr.node (0) branch3489 branch3623))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1195355191256830601092896175`. -/
def branch3625 : Tr ℤ :=
  (Tr.node (-1195355191256830601092896175) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (299760191846522781774580335) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-661375661375661375661375661) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1273148148148148148148148149`. -/
def branch3626 : Tr ℤ :=
  (Tr.node (-1273148148148148148148148149) (Tr.node (787815126050420168067226891) (Tr.node
    (438596491228070175438596491) .nil .nil) (Tr.node (0) (Tr.node (-223214285714285714285714285)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (541125541125541125541125541) .nil .nil) (Tr.node (0)
    (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3627 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-578703703703703703703703704) (Tr.node (382262996941896024464831804)
    .nil .nil) (Tr.node (0) (Tr.node (316455696202531645569620253) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-690607734806629834254143646) .nil .nil) (Tr.node (0) (Tr.node
    (353107344632768361581920903) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1116071428571428571428571429`. -/
def branch3628 : Tr ℤ :=
  (Tr.node (-1116071428571428571428571429) (Tr.node (-774793388429752066115702479) (Tr.node
    (457875457875457875457875457) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node
    (-399361022364217252396166134) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3629 : Tr ℤ :=
  (Tr.node (0) (Tr.node (900205761316872427983539095) (Tr.node (-621890547263681592039800995)
    .nil .nil) (Tr.node (0) (Tr.node (284738041002277904328018223) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-563063063063063063063063063) .nil .nil) (Tr.node (0) (Tr.node
    (435540069686411149825783972) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1060956790123456790123456791`. -/
def branch3630 : Tr ℤ :=
  (Tr.node (1060956790123456790123456791) (Tr.node (-710227272727272727272727272) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (586854460093896713615023474) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3631 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1197318007662835249042145594) (Tr.node (-647668393782383419689119170)
    .nil .nil) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-726744186046511627906976744) (Tr.node (-324675324675324675324675324) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-301932367149758454106280193) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3632 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4620087710552249508748916667) (Tr.node (-1883966727716727716727716732)
    (Tr.node (-1984126984126984126984126985) branch3625 branch3491) (Tr.node (0) branch3626
    branch3371)) (Tr.node (0) (Tr.node (-1724300831443688586545729404) branch3627 branch3132)
    (Tr.node (0) branch3493 branch3494))) (Tr.node (0) (Tr.node (-2102135599942617486477135602)
    (Tr.node (-1726190476190476190476190477) branch3628 branch3495) (Tr.node (0) branch3496
    branch3629)) (Tr.node (0) (Tr.node (0) branch3630 branch3136) (Tr.node (0) branch3498
    branch3631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3633 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-735294117647058823529411765) .nil (Tr.node (0) (Tr.node
    (-325945241199478487614080834) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-652741514360313315926892950) .nil .nil) (Tr.node (0) (Tr.node
    (-281531531531531531531531531) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1206140350877192982456140352`. -/
def branch3634 : Tr ℤ :=
  (Tr.node (-1206140350877192982456140352) (Tr.node (0) (Tr.node (434027777777777777777777777)
    .nil .nil) (Tr.node (0) (Tr.node (-340136054421768707482993197) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (672043010752688172043010752) .nil .nil) (Tr.node (0) (Tr.node
    (308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1313813813813813813813813814`. -/
def branch3635 : Tr ℤ :=
  (Tr.node (-1313813813813813813813813814) (Tr.node (651041666666666666666666667) (Tr.node
    (-505050505050505050505050505) .nil .nil) (Tr.node (0) (Tr.node (186011904761904761904761904)
    .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node (385802469135802469135802469) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3636 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-651041666666666666666666666) (Tr.node (-497017892644135188866799204)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-666666666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1283212560386473429951690822`. -/
def branch3637 : Tr ℤ :=
  (Tr.node (1283212560386473429951690822) (Tr.node (744047619047619047619047619) (Tr.node
    (-347222222222222222222222222) .nil .nil) (Tr.node (0) (Tr.node
    (-336473755047106325706594885) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node
    (-406504065040650406504065040) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3638 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) .nil .nil) (Tr.node (0)
    (Tr.node (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-950570342205323193916349809) (Tr.node (241779497098646034816247582) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3639 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2406821979190400243031821984) (Tr.node (2418745275888133030990173849)
    (Tr.node (-1488095238095238095238095239) branch3633 branch3500) (Tr.node (0) branch3634
    branch3380)) (Tr.node (0) (Tr.node (1984126984126984126984126985) branch3635 branch3502)
    (Tr.node (0) branch3262 branch3503))) (Tr.node (0) (Tr.node (3131200396825396825396825397)
    (Tr.node (1870173745173745173745173746) branch3636 branch3504) (Tr.node (0) branch3381
    branch3382)) (Tr.node (0) (Tr.node (1899388227513227513227513231) branch3637 branch3506)
    (Tr.node (0) branch3507 branch3638))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1185636856368563685636856370`. -/
def branch3640 : Tr ℤ :=
  (Tr.node (-1185636856368563685636856370) (Tr.node (694444444444444444444444444) (Tr.node
    (-493096646942800788954635108) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-408496732026143790849673202) .nil .nil) (Tr.node (0) (Tr.node
    (-393700787401574803149606299) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3641 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) .nil (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil)
    .nil)) (Tr.node (0) (Tr.node (675675675675675675675675675) .nil .nil) (Tr.node (0) (Tr.node
    (-414593698175787728026533996) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3642 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-940860215053763440860215054) (Tr.node (578703703703703703703703703)
    .nil .nil) (Tr.node (0) (Tr.node (-244140625000000000000000000) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-595238095238095238095238095) .nil .nil) (Tr.node (0) (Tr.node
    (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1176075268817204301075268818`. -/
def branch3643 : Tr ℤ :=
  (Tr.node (1176075268817204301075268818) (Tr.node (796178343949044585987261146) (Tr.node
    (469924812030075187969924812) .nil .nil) (Tr.node (0) (Tr.node (320512820512820512820512820)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-688705234159779614325068870) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3644 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604939) (Tr.node (260416666666666666666666666)
    .nil .nil) (Tr.node (0) (Tr.node (-331125827814569536423841059) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-673854447439353099730458221) .nil .nil) (Tr.node (0) (Tr.node
    (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3645 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-992063492063492063492063493) .nil (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (791139240506329113924050632) .nil .nil) (Tr.node (0) (Tr.node (429553264604810996563573883)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1302083333333333333333333334`. -/
def branch3646 : Tr ℤ :=
  (Tr.node (1302083333333333333333333334) (Tr.node (-825991189427312775330396476) (Tr.node
    (-517598343685300207039337474) .nil .nil) (Tr.node (0) (Tr.node
    (-210437710437710437710437710) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) .nil .nil) (Tr.node (0) (Tr.node (357142857142857142857142857)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1736111111111111111111111112`. -/
def branch3647 : Tr ℤ :=
  (Tr.node (1736111111111111111111111112) (Tr.node (892857142857142857142857143) (Tr.node
    (415282392026578073089700996) .nil .nil) (Tr.node (0) (Tr.node (322997416020671834625322997)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-773993808049535603715170278) .nil .nil) (Tr.node
    (0) (Tr.node (359195402298850574712643678) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3648 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1113231552162849872773536896) (Tr.node (-496031746031746031746031746)
    .nil .nil) (Tr.node (0) (Tr.node (291375291375291375291375291) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-324254215304798962386511024) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (462962962962962962962962962) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3649 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3089498187589418988600053221) (Tr.node (-2122832157554379776601998827)
    (Tr.node (1632771164021164021164021166) branch3640 branch3509) (Tr.node (0) branch3641
    branch3642)) (Tr.node (0) (Tr.node (0) branch3643 branch3510) (Tr.node (0) branch3511
    branch3387))) (Tr.node (0) (Tr.node (0) (Tr.node (1959325396825396825396825398) branch3644
    branch3150) (Tr.node (0) branch3269 branch3645)) (Tr.node (0) (Tr.node
    (-1935232426303854875283446714) branch3646 branch3390) (Tr.node (0) branch3647 branch3648))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1166666666666666666666666667`. -/
def branch3650 : Tr ℤ :=
  (Tr.node (-1166666666666666666666666667) (Tr.node (739644970414201183431952662) (Tr.node
    (-365497076023391812865497076) .nil .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-656167979002624671916010498) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1350308641975308641975308642`. -/
def branch3651 : Tr ℤ :=
  (Tr.node (1350308641975308641975308642) (Tr.node (-848416289592760180995475113) (Tr.node
    (-524109014675052410901467505) .nil .nil) (Tr.node (0) (Tr.node (255623721881390593047034764)
    .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node (396825396825396825396825396) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1215277777777777777777777777`. -/
def branch3652 : Tr ℤ :=
  (Tr.node (-1215277777777777777777777777) (Tr.node (-791139240506329113924050633) .nil (Tr.node
    (0) (Tr.node (277777777777777777777777777) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-684931506849315068493150684) .nil .nil) (Tr.node (0) (Tr.node (372023809523809523809523809)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1246438746438746438746438746`. -/
def branch3653 : Tr ℤ :=
  (Tr.node (-1246438746438746438746438746) (Tr.node (694444444444444444444444444) (Tr.node
    (-499001996007984031936127744) .nil .nil) (Tr.node (0) (Tr.node (247524752475247524752475247)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-434027777777777777777777777) .nil .nil) (Tr.node
    (0) (Tr.node (330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1023065476190476190476190477`. -/
def branch3654 : Tr ℤ :=
  (Tr.node (1023065476190476190476190477) (Tr.node (-672043010752688172043010752) (Tr.node
    (449640287769784172661870503) .nil .nil) (Tr.node (0) (Tr.node (-337381916329284750337381916)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-700280112044817927170868347) .nil .nil) (Tr.node
    (0) (Tr.node (-284090909090909090909090909) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3655 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (534188034188034188034188034) .nil .nil) (Tr.node (0)
    (Tr.node (-387596899224806201550387596) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (833333333333333333333333333) (Tr.node (295508274231678486997635933) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4644629671224791776757600580`. -/
def branch3656 : Tr ℤ :=
  (Tr.node (-4644629671224791776757600580) (Tr.node (4210729809231271219575313148) (Tr.node
    (2749531525573192239858906526) (Tr.node (0) branch3650 branch3515) (Tr.node (0) branch3651
    branch3154)) (Tr.node (0) (Tr.node (-1609347442680776014109347446) branch3652 branch3517)
    (Tr.node (0) branch3518 branch3519))) (Tr.node (0) (Tr.node (-2143254962803834984286112107)
    (Tr.node (-1431940700808625336927223723) branch3653 branch3520) (Tr.node (0) branch3521
    branch3397)) (Tr.node (0) (Tr.node (0) branch3654 branch3523) (Tr.node (0) branch3280
    branch3655))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1085069444444444444444444445`. -/
def branch3657 : Tr ℤ :=
  (Tr.node (-1085069444444444444444444445) (Tr.node (625000000000000000000000000) (Tr.node
    (370919881305637982195845697) .nil .nil) (Tr.node (0) (Tr.node (308641975308641975308641975)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (603864734299516908212560386) .nil .nil) (Tr.node (0)
    (Tr.node (-394944707740916271721958925) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1446759259259259259259259260`. -/
def branch3658 : Tr ℤ :=
  (Tr.node (1446759259259259259259259260) (Tr.node (0) (Tr.node (504032258064516129032258064)
    .nil .nil) (Tr.node (0) (Tr.node (-257201646090534979423868312) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (631313131313131313131313131) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3659 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (-378787878787878787878787878)
    .nil .nil) (Tr.node (0) (Tr.node (-375939849624060150375939849) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-889679715302491103202846975) .nil .nil) (Tr.node (0) (Tr.node
    (438596491228070175438596491) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1091269841269841269841269842`. -/
def branch3660 : Tr ℤ :=
  (Tr.node (-1091269841269841269841269842) (Tr.node (0) (Tr.node (-385802469135802469135802469)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-469924812030075187969924812) .nil .nil) (Tr.node (0)
    (Tr.node (-405186385737439222042139384) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1157407407407407407407407408`. -/
def branch3661 : Tr ℤ :=
  (Tr.node (1157407407407407407407407408) (Tr.node (0) (Tr.node (-503018108651911468812877263)
    .nil .nil) (Tr.node (0) (Tr.node (-332005312084993359893758300) .nil .nil) .nil)) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3662 : Tr ℤ :=
  (Tr.node (0) (Tr.node (781250000000000000000000000) (Tr.node (389408099688473520249221183) .nil
    .nil) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (661375661375661375661375661) .nil .nil) (Tr.node (0) (Tr.node
    (341530054644808743169398907) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3663 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1201923076923076923076923077) .nil (Tr.node (0) (Tr.node
    (356125356125356125356125356) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (669642857142857142857142857) .nil .nil) (Tr.node (0) (Tr.node (425170068027210884353741496)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3664 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5328098360723656172905482141) (Tr.node (0) (Tr.node
    (-1331453634085213032581453634) branch3657 branch3525) (Tr.node (0) branch3658 branch3659))
    (Tr.node (0) (Tr.node (-1461478900503290747193186220) branch3660 branch3526) (Tr.node (0)
    branch3527 branch3528))) (Tr.node (0) (Tr.node (-2225790635233359691564025932) (Tr.node
    (-2356150793650793650793650794) branch3661 branch3529) (Tr.node (0) branch3403 branch3530))
    (Tr.node (0) (Tr.node (-1736862674362674362674362678) branch3662 branch3166) (Tr.node (0)
    branch3531 branch3663))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1143790849673202614379084967`. -/
def branch3665 : Tr ℤ :=
  (Tr.node (-1143790849673202614379084967) (Tr.node (-733855185909980430528375734) (Tr.node
    (406504065040650406504065040) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-422297297297297297297297297) .nil .nil) (Tr.node (0) (Tr.node
    (-390930414386239249413604378) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1383463541666666666666666667`. -/
def branch3666 : Tr ℤ :=
  (Tr.node (1383463541666666666666666667) (Tr.node (781250000000000000000000000) .nil (Tr.node
    (0) (Tr.node (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (591016548463356973995271867) .nil .nil) (Tr.node (0) (Tr.node (359195402298850574712643678)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1388888888888888888888888889`. -/
def branch3667 : Tr ℤ :=
  (Tr.node (1388888888888888888888888889) (Tr.node (-694444444444444444444444444) (Tr.node
    (440140845070422535211267605) .nil .nil) (Tr.node (0) (Tr.node (276854928017718715393133997)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (626566416040100250626566416) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3668 : Tr ℤ :=
  (Tr.node (0) (Tr.node (710227272727272727272727272) (Tr.node (-336021505376344086021505376)
    .nil .nil) (Tr.node (0) (Tr.node (-329163923633969716919025674) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (625000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1309523809523809523809523810`. -/
def branch3669 : Tr ℤ :=
  (Tr.node (-1309523809523809523809523810) (Tr.node (-744047619047619047619047619) (Tr.node
    (-396825396825396825396825396) .nil .nil) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-727802037845705967976710334) .nil .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1215277777777777777777777778`. -/
def branch3670 : Tr ℤ :=
  (Tr.node (1215277777777777777777777778) (Tr.node (0) (Tr.node (-512820512820512820512820512)
    .nil .nil) (Tr.node (0) (Tr.node (252016129032258064516129032) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node
    (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3581106795614691302677872523`. -/
def branch3671 : Tr ℤ :=
  (Tr.node (-3581106795614691302677872523) (Tr.node (-2105168223589276220855168226) (Tr.node (0)
    (Tr.node (1591435185185185185185185187) branch3665 branch3533) (Tr.node (0) branch3666
    branch3410)) (Tr.node (0) (Tr.node (0) branch3667 branch3534) (Tr.node (0) branch3535
    branch3536))) (Tr.node (0) (Tr.node (2914186507936507936507936511) (Tr.node
    (1488095238095238095238095239) branch3668 branch3172) (Tr.node (0) branch3669 branch3412))
    (Tr.node (0) (Tr.node (-1516978099256580269238497089) branch3670 branch3537) (Tr.node (0)
    branch3538 branch3539))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1080246913580246913580246914`. -/
def branch3672 : Tr ℤ :=
  (Tr.node (1080246913580246913580246914) (Tr.node (-612745098039215686274509803) (Tr.node
    (-492610837438423645320197044) .nil .nil) (Tr.node (0) (Tr.node (315656565656565656565656565)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (626566416040100250626566416) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1054067460317460317460317461`. -/
def branch3673 : Tr ℤ :=
  (Tr.node (-1054067460317460317460317461) (Tr.node (-796178343949044585987261147) (Tr.node
    (-315656565656565656565656565) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-687757909215955983493810178) .nil .nil) (Tr.node (0) (Tr.node
    (-403551251008878127522195318) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1262626262626262626262626263`. -/
def branch3674 : Tr ℤ :=
  (Tr.node (-1262626262626262626262626263) (Tr.node (669642857142857142857142857) (Tr.node
    (-500500500500500500500500500) .nil .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (368188512518409425625920471) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3675 : Tr ℤ :=
  (Tr.node (0) (Tr.node (911458333333333333333333334) (Tr.node (-619578686493184634448574969)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (679347826086956521739130434) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1151591289782244556113902848`. -/
def branch3676 : Tr ℤ :=
  (Tr.node (-1151591289782244556113902848) (Tr.node (0) (Tr.node (-517063081695966907962771458)
    .nil .nil) (Tr.node (0) (Tr.node (-338066260987153482082488167) .nil .nil) .nil)) (Tr.node
    (0) .nil (Tr.node (0) (Tr.node (-254065040650406504065040650) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1388888888888888888888888891`. -/
def branch3677 : Tr ℤ :=
  (Tr.node (-1388888888888888888888888891) (Tr.node (868055555555555555555555556) .nil (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703703) .nil .nil) (Tr.node (0) (Tr.node (376506024096385542168674698)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3678 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-645161290322580645161290322) .nil .nil) (Tr.node (0)
    (Tr.node (372023809523809523809523809) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (896057347670250896057347670) (Tr.node (269687162891046386192017259) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3679 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-2084235209235209235209235211) (Tr.node
    (1729910714285714285714285716) branch3672 branch3541) (Tr.node (0) branch3415 branch3416))
    (Tr.node (0) (Tr.node (-1664842182083561393906221494) branch3673 branch3543) (Tr.node (0)
    branch3544 branch3545))) (Tr.node (0) (Tr.node (3471950274993038150932887776) (Tr.node
    (1866024187452758881330309903) branch3674 branch3546) (Tr.node (0) branch3547 branch3675))
    (Tr.node (0) (Tr.node (2333416005291005291005291009) branch3676 branch3549) (Tr.node (0)
    branch3677 branch3678))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1240079365079365079365079365`. -/
def branch3680 : Tr ℤ :=
  (Tr.node (1240079365079365079365079365) (Tr.node (-739644970414201183431952662) (Tr.node
    (-318877551020408163265306122) .nil .nil) (Tr.node (0) (Tr.node
    (-326583932070542129327237099) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (-392156862745098039215686274) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1225490196078431372549019608`. -/
def branch3681 : Tr ℤ :=
  (Tr.node (-1225490196078431372549019608) (Tr.node (-694444444444444444444444444) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (297619047619047619047619047)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (651041666666666666666666666) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `954861111111111111111111112`. -/
def branch3682 : Tr ℤ :=
  (Tr.node (954861111111111111111111112) (Tr.node (723938223938223938223938224) (Tr.node
    (-506585612968591691995947315) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (512295081967213114754098360) .nil .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1072303921568627450980392158`. -/
def branch3683 : Tr ℤ :=
  (Tr.node (1072303921568627450980392158) (Tr.node (0) (Tr.node (414593698175787728026533996)
    .nil .nil) (Tr.node (0) (Tr.node (305250305250305250305250305) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-669344042838018741633199464) .nil .nil) (Tr.node (0) (Tr.node
    (297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1193576388888888888888888890`. -/
def branch3684 : Tr ℤ :=
  (Tr.node (1193576388888888888888888890) (Tr.node (-878220140515222482435597189) (Tr.node
    (-532481363152289669861554845) .nil .nil) (Tr.node (0) (Tr.node (258264462809917355371900826)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) (Tr.node (0)
    (Tr.node (-418410041841004184100418410) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3685 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666667) (Tr.node (-616522811344019728729963008)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-900900900900900900900900900) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3686 : Tr ℤ :=
  (Tr.node (0) (Tr.node (710227272727272727272727272) (Tr.node (385802469135802469135802469) .nil
    .nil) (Tr.node (0) (Tr.node (280583613916947250280583613) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-699300699300699300699300699) .nil .nil) (Tr.node (0) (Tr.node
    (372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1348920863309352517985611512`. -/
def branch3687 : Tr ℤ :=
  (Tr.node (-1348920863309352517985611512) (Tr.node (946969696969696969696969696) .nil (Tr.node
    (0) (Tr.node (-352360817477096546863988724) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-768049155145929339477726574) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3688 : Tr ℤ :=
  (Tr.node (0) (Tr.node (992063492063492063492063493) .nil (Tr.node (0) (Tr.node
    (370370370370370370370370370) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-694444444444444444444444444) (Tr.node (242248062015503875968992248) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-483091787439613526570048309) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `6858038289831661718782995293`. -/
def branch3689 : Tr ℤ :=
  (Tr.node (6858038289831661718782995293) (Tr.node (-3162929771116905619829596441) (Tr.node (0)
    (Tr.node (0) branch3680 branch3552) (Tr.node (0) branch3681 branch3423)) (Tr.node (0)
    (Tr.node (-1591662305948020233734519451) branch3682 branch3554) (Tr.node (0) branch3555
    branch3424))) (Tr.node (0) (Tr.node (3389550264550264550264550267) (Tr.node
    (1922123015873015873015873018) branch3683 branch3556) (Tr.node (0) branch3684 branch3685))
    (Tr.node (0) (Tr.node (-1597883597883597883597883599) branch3686 branch3061) (Tr.node (0)
    branch3687 branch3688))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1275510204081632653061224490`. -/
def branch3690 : Tr ℤ :=
  (Tr.node (1275510204081632653061224490) (Tr.node (-751503006012024048096192385) (Tr.node
    (473484848484848484848484848) .nil .nil) (Tr.node (0) (Tr.node (173611111111111111111111111)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (496031746031746031746031746) .nil .nil) (Tr.node (0)
    (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1446759259259259259259259260`. -/
def branch3691 : Tr ℤ :=
  (Tr.node (-1446759259259259259259259260) (Tr.node (781250000000000000000000000) (Tr.node
    (395569620253164556962025316) .nil .nil) (Tr.node (0) (Tr.node (-342700479780671692940370116)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-723589001447178002894356005) .nil .nil) (Tr.node
    (0) (Tr.node (-313283208020050125313283208) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3692 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-950054288816503800217155266) (Tr.node (-610500610500610500610500610)
    .nil .nil) (Tr.node (0) (Tr.node (281531531531531531531531531) .nil .nil) .nil)) (Tr.node (0)
    .nil (Tr.node (0) (Tr.node (405844155844155844155844155) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1086097946287519747235387047`. -/
def branch3693 : Tr ℤ :=
  (Tr.node (-1086097946287519747235387047) (Tr.node (801282051282051282051282051) (Tr.node
    (480769230769230769230769230) .nil .nil) (Tr.node (0) (Tr.node (306372549019607843137254901)
    .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node (303398058252427184466019417) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1370614035087719298245614035`. -/
def branch3694 : Tr ℤ :=
  (Tr.node (1370614035087719298245614035) (Tr.node (644329896907216494845360825) .nil (Tr.node
    (0) (Tr.node (315656565656565656565656565) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (589622641509433962264150943) .nil .nil) (Tr.node (0) (Tr.node (384024577572964669738863287)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3695 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555556) (Tr.node (-385802469135802469135802469)
    .nil .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-914076782449725776965265082) .nil .nil) (Tr.node (0) (Tr.node
    (450450450450450450450450450) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1175213675213675213675213676`. -/
def branch3696 : Tr ℤ :=
  (Tr.node (-1175213675213675213675213676) (Tr.node (771604938271604938271604939) .nil (Tr.node
    (0) (Tr.node (254065040650406504065040650) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0)
    (Tr.node (-410172272354388843314191960) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3697 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1012731481481481481481481483) (Tr.node (612745098039215686274509803)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (0) (Tr.node (305250305250305250305250305) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-486854917234664070107108081) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3698 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2948021796019399135348401307) (Tr.node (-1920907251789604730781201371)
    (Tr.node (-1319875776397515527950310562) branch3690 branch3560) (Tr.node (0) branch3691
    branch3692)) (Tr.node (0) (Tr.node (-2597277336860670194003527338) branch3693 branch3192)
    (Tr.node (0) branch3313 branch3069))) (Tr.node (0) (Tr.node (3452221739639502797397534241)
    (Tr.node (-1743626743626743626743626746) branch3694 branch3562) (Tr.node (0) branch3563
    branch3695)) (Tr.node (0) (Tr.node (2331349206349206349206349208) branch3696 branch3434)
    (Tr.node (0) branch3565 branch3697))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1225490196078431372549019608`. -/
def branch3699 : Tr ℤ :=
  (Tr.node (1225490196078431372549019608) (Tr.node (0) (Tr.node (452079566003616636528028933)
    .nil .nil) (Tr.node (0) (Tr.node (271444082519001085776330076) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (595238095238095238095238095) .nil .nil) (Tr.node (0) (Tr.node
    (-274122807017543859649122807) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1091269841269841269841269842`. -/
def branch3700 : Tr ℤ :=
  (Tr.node (1091269841269841269841269842) (Tr.node (732421875000000000000000000) (Tr.node
    (-522466039707419017763845350) .nil .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (534188034188034188034188034) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3701 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-786163522012578616352201258) (Tr.node (378787878787878787878787878)
    .nil .nil) (Tr.node (0) (Tr.node (-333111259160559626915389740) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (566893424036281179138321995) .nil .nil) (Tr.node (0) (Tr.node
    (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1104797979797979797979797980`. -/
def branch3702 : Tr ℤ :=
  (Tr.node (1104797979797979797979797980) (Tr.node (631313131313131313131313131) .nil .nil)
    (Tr.node (0) (Tr.node (500000000000000000000000000) .nil .nil) (Tr.node (0) (Tr.node
    (-396510705789056304520222045) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1519097222222222222222222223`. -/
def branch3703 : Tr ℤ :=
  (Tr.node (-1519097222222222222222222223) (Tr.node (-874125874125874125874125874) .nil (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0)
    (Tr.node (-417710944026733500417710944) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3704 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-968992248062015503875968993) .nil (Tr.node (0) (Tr.node
    (282805429864253393665158371) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) .nil .nil) (Tr.node (0) (Tr.node
    (-467726847521047708138447146) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1117886178861788617886178863`. -/
def branch3705 : Tr ℤ :=
  (Tr.node (-1117886178861788617886178863) (Tr.node (811688311688311688311688311) (Tr.node
    (427350427350427350427350427) .nil .nil) (Tr.node (0) (Tr.node (-336700336700336700336700336)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-697350069735006973500697350) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1329787234042553191489361704`. -/
def branch3706 : Tr ℤ :=
  (Tr.node (-1329787234042553191489361704) (Tr.node (864055299539170506912442396) (Tr.node
    (520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node (263713080168776371308016877)
    .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node (402576489533011272141706924) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3707 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1157407407407407407407407407) (Tr.node (558035714285714285714285714)
    .nil .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-952380952380952380952380952) (Tr.node (304878048780487804878048780) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (361271676300578034682080924) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3708 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3754934606085921875395559611) (Tr.node (0) (Tr.node
    (1860119047619047619047619048) branch3699 branch3198) (Tr.node (0) branch3700 branch3439))
    (Tr.node (0) (Tr.node (2062447786131996658312447786) branch3701 branch3199) (Tr.node (0)
    branch3319 branch3568))) (Tr.node (0) (Tr.node (-2061287477954144620811287483) (Tr.node
    (1674107142857142857142857144) branch3702 branch3569) (Tr.node (0) branch3703 branch3704))
    (Tr.node (0) (Tr.node (0) branch3705 branch3571) (Tr.node (0) branch3706 branch3707))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1270325203252032520325203252`. -/
def branch3709 : Tr ℤ :=
  (Tr.node (1270325203252032520325203252) (Tr.node (-558035714285714285714285715) .nil (Tr.node
    (0) (Tr.node (-327868852459016393442622950) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (617283950617283950617283950) .nil .nil) (Tr.node (0) (Tr.node (378787878787878787878787878)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3710 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (459558823529411764705882352) .nil .nil) (Tr.node (0)
    (Tr.node (325520833333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (599520383693045563549160671) .nil .nil) (Tr.node (0) (Tr.node (-281531531531531531531531531)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3711 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-943905070118662351672060411) (Tr.node (456204379562043795620437956)
    .nil .nil) (Tr.node (0) (Tr.node (-283446712018140589569160997) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-884955752212389380530973451) .nil .nil) (Tr.node (0) (Tr.node
    (-464252553389043639740018570) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3712 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-799573560767590618336886994) (Tr.node (487329434697855750487329434)
    .nil .nil) (Tr.node (0) (Tr.node (-208333333333333333333333333) .nil .nil) .nil)) (Tr.node
    (0) .nil (Tr.node (0) (Tr.node (-404203718674211802748585286) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1273653566229985443959243086`. -/
def branch3713 : Tr ℤ :=
  (Tr.node (-1273653566229985443959243086) (Tr.node (-694444444444444444444444444) (Tr.node
    (-501504513540621865596790371) .nil .nil) (Tr.node (0) (Tr.node (289351851851851851851851851)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-674763832658569500674763832) .nil .nil) (Tr.node
    (0) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1341540404040404040404040404`. -/
def branch3714 : Tr ℤ :=
  (Tr.node (1341540404040404040404040404) (Tr.node (686813186813186813186813187) (Tr.node
    (388198757763975155279503105) .nil .nil) (Tr.node (0) (Tr.node (-338524035206499661475964793)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (649350649350649350649350649) .nil .nil) (Tr.node (0)
    (Tr.node (-409500409500409500409500409) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1671810699588477366255144034`. -/
def branch3715 : Tr ℤ :=
  (Tr.node (1671810699588477366255144034) (Tr.node (-822368421052631578947368421) (Tr.node
    (-554938956714761376248612652) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-775193798449612403100775193) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3716 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1117496807151979565772669222) (Tr.node (-400641025641025641025641025)
    .nil .nil) (Tr.node (0) (Tr.node (339673913043478260869565217) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-725338491295938104448742746) (Tr.node (-223214285714285714285714285) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3717 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2940634710063619148475501886) (Tr.node (-3461888227513227513227513231)
    (Tr.node (-1297313797313797313797313798) branch3709 branch3206) (Tr.node (0) branch3710
    branch3711)) (Tr.node (0) (Tr.node (0) branch3712 branch3575) (Tr.node (0) branch3576
    branch3577))) (Tr.node (0) (Tr.node (-2352446431393799814852446434) (Tr.node
    (2035189075630252100840336137) branch3713 branch3578) (Tr.node (0) branch3328 branch3449))
    (Tr.node (0) (Tr.node (-1963279273061881757533931449) branch3714 branch3450) (Tr.node (0)
    branch3715 branch3716))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1012731481481481481481481483`. -/
def branch3718 : Tr ℤ :=
  (Tr.node (1012731481481481481481481483) (Tr.node (-742574257425742574257425743) (Tr.node
    (462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (245098039215686274509803921)
    .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node (326797385620915032679738562) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3719 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-850340136054421768707482993) (Tr.node (-325520833333333333333333333)
    .nil .nil) (Tr.node (0) (Tr.node (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (625000000000000000000000000) .nil .nil) (Tr.node (0) (Tr.node
    (-413564929693961952026468155) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1056067588325652841781874041`. -/
def branch3720 : Tr ℤ :=
  (Tr.node (-1056067588325652841781874041) (Tr.node (0) (Tr.node (462962962962962962962962962)
    .nil .nil) (Tr.node (0) (Tr.node (321750321750321750321750321) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (651041666666666666666666666) .nil .nil) (Tr.node (0) (Tr.node
    (301932367149758454106280193) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333333`. -/
def branch3721 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333333) (Tr.node (-766871165644171779141104295) (Tr.node
    (-347222222222222222222222222) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-671140939597315436241610738) .nil .nil) (Tr.node (0) (Tr.node (347222222222222222222222222)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3722 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-982042648709315375982042650) .nil (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-661375661375661375661375661) .nil .nil) (Tr.node (0) (Tr.node
    (-469483568075117370892018779) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1674107142857142857142857144`. -/
def branch3723 : Tr ℤ :=
  (Tr.node (-1674107142857142857142857144) (Tr.node (791139240506329113924050633) .nil (Tr.node
    (0) (Tr.node (-352858151023288637967537050) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-770416024653312788906009244) .nil .nil) (Tr.node (0) (Tr.node (393081761006289308176100628)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3724 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-643500643500643500643500643) .nil .nil) (Tr.node (0)
    (Tr.node (290697674418604651162790697) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (718390804597701149425287356) (Tr.node (-323624595469255663430420711) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4076875873667386924360445084`. -/
def branch3725 : Tr ℤ :=
  (Tr.node (-4076875873667386924360445084) (Tr.node (0) (Tr.node (-2011104149262043998886104150)
    (Tr.node (-1549586776859504132231404961) branch3718 branch3581) (Tr.node (0) branch3719
    branch3215)) (Tr.node (0) (Tr.node (2075066137566137566137566139) branch3720 branch3582)
    (Tr.node (0) branch3583 branch3584))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1612103174603174603174603176) branch3721 branch3585) (Tr.node (0) branch3586 branch3722))
    (Tr.node (0) (Tr.node (2199625220458553791887125224) branch3587 branch3588) (Tr.node (0)
    branch3723 branch3724))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1096491228070175438596491228`. -/
def branch3726 : Tr ℤ :=
  (Tr.node (1096491228070175438596491228) (Tr.node (753012048192771084337349397) (Tr.node
    (-495540138751238850346878097) .nil .nil) (Tr.node (0) (Tr.node
    (-328731097961867192636423405) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1294726930320150659133709983`. -/
def branch3727 : Tr ℤ :=
  (Tr.node (-1294726930320150659133709983) (Tr.node (718390804597701149425287357) (Tr.node
    (-529100529100529100529100529) .nil .nil) (Tr.node (0) (Tr.node (257201646090534979423868312)
    .nil .nil) .nil)) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3728 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (578703703703703703703703703)
    .nil .nil) (Tr.node (0) (Tr.node (-376222723852520692249811888) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (833333333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node
    (248015873015873015873015873) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1264880952380952380952380953`. -/
def branch3729 : Tr ℤ :=
  (Tr.node (1264880952380952380952380953) (Tr.node (-806451612903225806451612903) .nil (Tr.node
    (0) (Tr.node (310559006211180124223602484) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (631313131313131313131313131) .nil .nil) (Tr.node (0) (Tr.node (-308641975308641975308641975)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1296296296296296296296296297`. -/
def branch3730 : Tr ℤ :=
  (Tr.node (-1296296296296296296296296297) (Tr.node (0) (Tr.node (418760469011725293132328308)
    .nil .nil) (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (508130081300813008130081300) .nil .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch3731 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-744047619047619047619047619) (Tr.node
    (487329434697855750487329434) .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-709219858156028368794326241) .nil .nil) (Tr.node
    (0) (Tr.node (307881773399014778325123152) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3732 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (617283950617283950617283950) .nil .nil) (Tr.node (0)
    (Tr.node (360750360750360750360750360) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3733 : Tr ℤ :=
  (Tr.node (0) (Tr.node (5279184119101081216997192902) (Tr.node (-1680434078393262066731454490)
    (Tr.node (0) branch3726 branch3591) (Tr.node (0) branch3727 branch3728)) (Tr.node (0)
    (Tr.node (1899388227513227513227513230) branch3729 branch3593) (Tr.node (0) branch3594
    branch3462))) (Tr.node (0) (Tr.node (3431649108340837664145934825) (Tr.node
    (-1779577810505645557191948945) branch3730 branch3595) (Tr.node (0) branch3596 branch3597))
    (Tr.node (0) (Tr.node (2308802308802308802308802312) branch3731 branch3463) (Tr.node (0)
    branch3598 branch3732))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `7949117845493981796981766054`. -/
def branch3734 : Tr ℤ :=
  (Tr.node (7949117845493981796981766054) (Tr.node (-8613331397266509744372079405) (Tr.node
    (-6555411702430617654209236560) (Tr.node (7622776074636699541448130183) branch3607
    branch3615) (Tr.node (0) branch3624 branch3632)) (Tr.node (0) (Tr.node
    (-5008051248975608644419906022) branch3639 branch3649) (Tr.node (0) branch3656 branch3664)))
    (Tr.node (0) (Tr.node (-7514129856391608405085127720) (Tr.node
    (-5690583772203534911943784336) branch3671 branch3679) (Tr.node (0) branch3689 branch3698))
    (Tr.node (0) (Tr.node (0) branch3708 branch3717) (Tr.node (0) branch3725 branch3733))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3735 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-600961538461538461538461538) .nil .nil) (Tr.node (0)
    (Tr.node (-372023809523809523809523809) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-868055555555555555555555555) (Tr.node (272925764192139737991266375) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1180555555555555555555555556`. -/
def branch3736 : Tr ℤ :=
  (Tr.node (1180555555555555555555555556) (Tr.node (679347826086956521739130435) (Tr.node
    (377643504531722054380664652) .nil .nil) (Tr.node (0) (Tr.node (318877551020408163265306122)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-679347826086956521739130434) .nil .nil) (Tr.node
    (0) (Tr.node (333333333333333333333333333) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3737 : Tr ℤ :=
  (Tr.node (0) (Tr.node (986842105263157894736842105) (Tr.node (527426160337552742616033755) .nil
    .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-446428571428571428571428571) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3738 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) .nil .nil) (Tr.node (0)
    (Tr.node (366568914956011730205278592) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-689338235294117647058823529) (Tr.node (173611111111111111111111111) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-473484848484848484848484848) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3739 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-568181818181818181818181818) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (757575757575757575757575757) (Tr.node (252525252525252525252525252) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (329815303430079155672823218) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3740 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-959429824561403508771929825) (Tr.node (534188034188034188034188034)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (668449197860962566844919786) (Tr.node
    (-315656565656565656565656565) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-466417910447761194029850746) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1488095238095238095238095238`. -/
def branch3741 : Tr ℤ :=
  (Tr.node (1488095238095238095238095238) (Tr.node (868055555555555555555555556) (Tr.node
    (-548245614035087719298245614) .nil .nil) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node (356125356125356125356125356)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3742 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1144688644688644688644688645) (Tr.node (-637755102040816326530612244)
    .nil .nil) (Tr.node (0) (Tr.node (-385802469135802469135802469) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (589622641509433962264150943) (Tr.node (308641975308641975308641975) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3308459495888773096260505489`. -/
def branch3743 : Tr ℤ :=
  (Tr.node (-3308459495888773096260505489) (Tr.node (0) (Tr.node (-1791139632936507936507936510)
    (Tr.node (-1832561728395061728395061729) branch3601 branch3467) (Tr.node (0) branch3350
    branch3735)) (Tr.node (0) (Tr.node (-1508763227513227513227513230) branch3736 branch3737)
    (Tr.node (0) branch3470 branch3738))) (Tr.node (0) (Tr.node (3004298941798941798941798945)
    (Tr.node (-1355229591836734693877551022) branch3603 branch3739) (Tr.node (0) branch3604
    branch3740)) (Tr.node (0) (Tr.node (2074147560258671369782480896) branch3606 branch3471)
    (Tr.node (0) branch3741 branch3742))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3744 : Tr ℤ :=
  (Tr.node (0) (Tr.node (810185185185185185185185185) .nil (Tr.node (0) (Tr.node
    (-374251497005988023952095808) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (730994152046783625730994152) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (434027777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3745 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1086956521739130434782608695) (Tr.node (555555555555555555555555555)
    .nil .nil) (Tr.node (0) (Tr.node (304136253041362530413625304) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (757575757575757575757575757) (Tr.node (289351851851851851851851851) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3746 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969698) (Tr.node (-631313131313131313131313131)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (-320512820512820512820512820) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-987787356321839080459770115`. -/
def branch3747 : Tr ℤ :=
  (Tr.node (-987787356321839080459770115) (Tr.node (0) (Tr.node (-500000000000000000000000000)
    .nil .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-672043010752688172043010752) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3748 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1041666666666666666666666666) (Tr.node (-372023809523809523809523809)
    .nil .nil) (Tr.node (0) (Tr.node (-361271676300578034682080924) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-811688311688311688311688311) (Tr.node (228519195612431444241316270) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3749 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1052188552188552188552188552) (Tr.node (-462962962962962962962962962)
    .nil .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-905797101449275362318840579) (Tr.node (301932367149758454106280193) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3750 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969697) (Tr.node (563063063063063063063063063) .nil
    .nil) (Tr.node (0) (Tr.node (-257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (641025641025641025641025641) (Tr.node (258799171842650103519668737) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (398089171974522292993630573) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3751 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1012731481481481481481481483) (Tr.node (-434027777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-721153846153846153846153846) .nil .nil) (Tr.node (0)
    (Tr.node (-484496124031007751937984496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3752 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3081934786435081884331193562) (Tr.node (2454051796157059314954051797)
    (Tr.node (-1264880952380952380952380954) branch3608 branch3114) (Tr.node (0) branch3609
    branch3744)) (Tr.node (0) (Tr.node (0) branch3610 branch3745) (Tr.node (0) branch3477
    branch3746))) (Tr.node (0) (Tr.node (-2176012949039264828738512951) (Tr.node (0) branch3747
    branch3748) (Tr.node (0) branch3480 branch3749)) (Tr.node (0) (Tr.node
    (2285879629629629629629629630) branch3613 branch3750) (Tr.node (0) branch3614 branch3751))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3753 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-922995780590717299578059072) (Tr.node (502008032128514056224899598)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (420875420875420875420875420) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3754 : Tr ℤ :=
  (Tr.node (0) (Tr.node (892857142857142857142857143) .nil (Tr.node (0) (Tr.node
    (336927223719676549865229110) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (771604938271604938271604938) (Tr.node (162760416666666666666666666) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (425170068027210884353741496) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3755 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (598086124401913875598086124) .nil .nil) (Tr.node (0)
    (Tr.node (318066157760814249363867684) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (637755102040816326530612245) (Tr.node (308641975308641975308641975) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1120780590717299578059071730`. -/
def branch3756 : Tr ℤ :=
  (Tr.node (1120780590717299578059071730) (Tr.node (-762195121951219512195121951) .nil (Tr.node
    (0) (Tr.node (288018433179723502304147465) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3757 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1030219780219780219780219780) (Tr.node (534188034188034188034188034)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-520833333333333333333333333) (Tr.node
    (287356321839080459770114942) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (422297297297297297297297297) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3758 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-992063492063492063492063492) (Tr.node (516528925619834710743801652)
    .nil .nil) (Tr.node (0) (Tr.node (-368731563421828908554572271) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (340599455040871934604904632) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4139663308178374203307835142`. -/
def branch3759 : Tr ℤ :=
  (Tr.node (-4139663308178374203307835142) (Tr.node (4005427781012576334213761119) (Tr.node
    (2628968253968253968253968255) (Tr.node (1339285714285714285714285716) branch3616 branch3485)
    (Tr.node (0) branch3617 branch3753)) (Tr.node (0) (Tr.node (2008128520225294418842805942)
    branch3618 branch3754) (Tr.node (0) branch3248 branch3755))) (Tr.node (0) (Tr.node
    (3080139585073795600111389590) (Tr.node (1781204906204906204906204908) branch3756 branch3757)
    (Tr.node (0) branch3620 branch3621)) (Tr.node (0) (Tr.node (-1782450918964076858813700919)
    branch3622 branch3758) (Tr.node (0) branch3489 branch3623))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3760 : Tr ℤ :=
  (Tr.node (0) (Tr.node (956632653061224489795918367) (Tr.node (541125541125541125541125541) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (628140703517587939698492462) (Tr.node
    (297619047619047619047619047) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (375375375375375375375375375) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1504629629629629629629629630`. -/
def branch3761 : Tr ℤ :=
  (Tr.node (1504629629629629629629629630) (Tr.node (925925925925925925925925925) (Tr.node
    (-545851528384279475982532751) .nil .nil) (Tr.node (0) (Tr.node (291375291375291375291375291)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-757575757575757575757575757) .nil .nil) (Tr.node
    (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3762 : Tr ℤ :=
  (Tr.node (0) (Tr.node (972222222222222222222222223) .nil (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-704887218045112781954887218) (Tr.node (-224014336917562724014336917) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-478927203065134099616858237) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3763 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) .nil .nil) (Tr.node (0)
    (Tr.node (347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-816993464052287581699346405) (Tr.node (-305623471882640586797066014) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3764 : Tr ℤ :=
  (Tr.node (0) (Tr.node (900205761316872427983539095) (Tr.node (-621890547263681592039800995)
    .nil .nil) (Tr.node (0) (Tr.node (284738041002277904328018223) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-563063063063063063063063063) (Tr.node (277777777777777777777777777) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (435540069686411149825783972) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3765 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-900205761316872427983539095) (Tr.node (448028673835125448028673835)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (806451612903225806451612903) (Tr.node
    (233644859813084112149532710) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (438596491228070175438596491) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3766 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4407502676538644066572045919) (Tr.node (-1583485958485958485958485963)
    (Tr.node (-1984126984126984126984126985) branch3625 branch3491) (Tr.node (0) branch3626
    branch3371)) (Tr.node (0) (Tr.node (-1426681783824640967498110357) branch3627 branch3760)
    (Tr.node (0) branch3761 branch3762))) (Tr.node (0) (Tr.node (-2102135599942617486477135602)
    (Tr.node (-1726190476190476190476190477) branch3628 branch3763) (Tr.node (0) branch3496
    branch3764)) (Tr.node (0) (Tr.node (0) branch3630 branch3765) (Tr.node (0) branch3498
    branch3631))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1032282282282282282282282283`. -/
def branch3767 : Tr ℤ :=
  (Tr.node (-1032282282282282282282282283) (Tr.node (651041666666666666666666667) (Tr.node
    (-505050505050505050505050505) .nil .nil) (Tr.node (0) (Tr.node (186011904761904761904761904)
    .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node (385802469135802469135802469) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3768 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1068376068376068376068376068) (Tr.node (-580046403712296983758700696)
    .nil .nil) (Tr.node (0) (Tr.node (350140056022408963585434173) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (718390804597701149425287356) (Tr.node (-306748466257668711656441717) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-277777777777777777777777777) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3769 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1019813519813519813519813520) (Tr.node (-462962962962962962962962962)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (0) (Tr.node (306372549019607843137254901) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3770 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969697) .nil (Tr.node (0) (Tr.node
    (314070351758793969849246231) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (730994152046783625730994152) (Tr.node (227686703096539162112932604) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-440917107583774250440917107) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3771 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-614250614250614250614250614) .nil .nil) (Tr.node (0)
    (Tr.node (344352617079889807162534435) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (744047619047619047619047619) (Tr.node (-316055625790139064475347661) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-325520833333333333333333333) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3772 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1041666666666666666666666666) (Tr.node (555555555555555555555555555)
    .nil .nil) (Tr.node (0) (Tr.node (-228937728937728937728937728) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (-453720508166969147005444646) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1320422535211267605633802818`. -/
def branch3773 : Tr ℤ :=
  (Tr.node (-1320422535211267605633802818) (Tr.node (-771604938271604938271604938) (Tr.node
    (514403292181069958847736625) .nil .nil) (Tr.node (0) (Tr.node (-351617440225035161744022503)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-764525993883792048929663608) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3774 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) .nil .nil) (Tr.node (0)
    (Tr.node (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-712927756653992395437262357) (Tr.node (241779497098646034816247582) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3775 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2329661485363239749204661490) (Tr.node (2418745275888133030990173849)
    (Tr.node (-1204648526077097505668934242) branch3633 branch3500) (Tr.node (0) branch3634
    branch3380)) (Tr.node (0) (Tr.node (1984126984126984126984126985) branch3767 branch3768)
    (Tr.node (0) branch3262 branch3769))) (Tr.node (0) (Tr.node (3131200396825396825396825397)
    (Tr.node (1870173745173745173745173746) branch3636 branch3770) (Tr.node (0) branch3381
    branch3771)) (Tr.node (0) (Tr.node (2062148644179894179894179897) branch3637 branch3772)
    (Tr.node (0) branch3773 branch3774))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3776 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1096491228070175438596491228) (Tr.node (438596491228070175438596491)
    .nil .nil) (Tr.node (0) (Tr.node (-366032210834553440702781844) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (694444444444444444444444444) (Tr.node (-217013888888888888888888888) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1116071428571428571428571429`. -/
def branch3777 : Tr ℤ :=
  (Tr.node (1116071428571428571428571429) (Tr.node (-923645320197044334975369458) (Tr.node
    (452898550724637681159420289) .nil .nil) (Tr.node (0) (Tr.node (262054507337526205450733752)
    .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node (-425894378194207836456558773) .nil
    .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3778 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1096491228070175438596491228) (Tr.node (-632911392405063291139240506)
    .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (637755102040816326530612245) (Tr.node (-231481481481481481481481481) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch3779 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-992063492063492063492063493) .nil (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (593354430379746835443037974) (Tr.node (238095238095238095238095238) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (429553264604810996563573883) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.SmallG2
