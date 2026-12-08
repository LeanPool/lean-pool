/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup006
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.TreeGroup007
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Concrete trie branches shared by replay states -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-916666666666666666666666667`. -/
def branch4320 : Tr ℤ :=
  (Tr.node (-916666666666666666666666667) (Tr.node (739644970414201183431952662) (Tr.node
    (-365497076023391812865497076) (Tr.node (183553597650513950073421439) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-656167979002624671916010498) (Tr.node (-279955207166853303471444568) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1157407407407407407407407408`. -/
def branch4321 : Tr ℤ :=
  (Tr.node (1157407407407407407407407408) (Tr.node (-848416289592760180995475113) (Tr.node
    (-524109014675052410901467505) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (265392781316348195329087048) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1215277777777777777777777777`. -/
def branch4322 : Tr ℤ :=
  (Tr.node (-1215277777777777777777777777) (Tr.node (-791139240506329113924050633) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (277777777777777777777777777) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-684931506849315068493150684) (Tr.node (-186011904761904761904761904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-985621521335807050092764380`. -/
def branch4323 : Tr ℤ :=
  (Tr.node (-985621521335807050092764380) (Tr.node (0) (Tr.node (510204081632653061224489795)
    (Tr.node (192604006163328197226502311) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (336021505376344086021505376) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-263713080168776371308016877) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4324 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-812647754137115839243498819) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (-476190476190476190476190476) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-979344729344729344729344729`. -/
def branch4325 : Tr ℤ :=
  (Tr.node (-979344729344729344729344729) (Tr.node (694444444444444444444444444) (Tr.node
    (-499001996007984031936127744) (Tr.node (-246791707798617966436327739) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (247524752475247524752475247) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-434027777777777777777777777) (Tr.node (-282485875706214689265536723) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1370614035087719298245614035`. -/
def branch4326 : Tr ℤ :=
  (Tr.node (1370614035087719298245614035) (Tr.node (822368421052631578947368421) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node (-325520833333333333333333333)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4327 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-740270727580372250423011844) (Tr.node (-551876379690949227373068432)
    (Tr.node (243664717348927875243664717) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (576036866359447004608294930) (Tr.node (-298685782556750298685782556) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (408496732026143790849673202) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3742508255101900210601066588`. -/
def branch4328 : Tr ℤ :=
  (Tr.node (-3742508255101900210601066588) (Tr.node (3538286914203777836610709438) (Tr.node
    (2445712081128747795414462082) (Tr.node (0) branch4320 branch4194) (Tr.node (0) branch4321
    branch3923)) (Tr.node (0) (Tr.node (-1505180776014109347442680780) branch4322 branch4195)
    (Tr.node (0) branch4323 branch4324))) (Tr.node (0) (Tr.node (-1553814641220656258250243215)
    (Tr.node (-1130578017370470200658879908) branch4325 branch4197) (Tr.node (0) branch4326
    branch4068)) (Tr.node (0) (Tr.node (0) branch3654 branch4199) (Tr.node (0) branch4327
    branch4070))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1253858024691358024691358026`. -/
def branch4329 : Tr ℤ :=
  (Tr.node (1253858024691358024691358026) (Tr.node (0) (Tr.node (504032258064516129032258064)
    (Tr.node (-175070028011204481792717086) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (631313131313131313131313131) (Tr.node (277777777777777777777777777) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1091269841269841269841269842`. -/
def branch4330 : Tr ℤ :=
  (Tr.node (-1091269841269841269841269842) (Tr.node (0) (Tr.node (-385802469135802469135802469)
    (Tr.node (-249750249750249750249750249) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-469924812030075187969924812) (Tr.node (-286368843069873997709049255) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-405186385737439222042139384) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1412172011661807580174927115`. -/
def branch4331 : Tr ℤ :=
  (Tr.node (1412172011661807580174927115) (Tr.node (656906906906906906906906908) .nil (Tr.node
    (0) (Tr.node (-350631136044880785413744740) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (-208333333333333333333333333) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-427350427350427350427350427) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `909391534391534391534391535`. -/
def branch4332 : Tr ℤ :=
  (Tr.node (909391534391534391534391535) (Tr.node (0) (Tr.node (-503018108651911468812877263)
    (Tr.node (-154320987654320987654320987) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-332005312084993359893758300) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (262605042016806722689075630) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1041666666666666666666666668`. -/
def branch4333 : Tr ℤ :=
  (Tr.node (1041666666666666666666666668) (Tr.node (744047619047619047619047619) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (555555555555555555555555555) (Tr.node (-212585034013605442176870748) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-421585160202360876897133220) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4334 : Tr ℤ :=
  (Tr.node (0) (Tr.node (912800687285223367697594502) (Tr.node (543478260869565217391304347)
    (Tr.node (205254515599343185550082101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-686813186813186813186813187) (Tr.node (307125307125307125307125307) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-243902439024390243902439024`. -/
def branch4335 : Tr ℤ :=
  (Tr.node (-243902439024390243902439024) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4336 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1001602564102564102564102565) (Tr.node (0) (Tr.node
    (262054507337526205450733752) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (356125356125356125356125356) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (669642857142857142857142857) .nil .nil) (Tr.node (0) (Tr.node (425170068027210884353741496)
    .nil .nil) (Tr.node (0) branch4335 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4337 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4214241074596886594860657157) (Tr.node (0) (Tr.node
    (-1270537454747981063770537455) branch3657 branch4202) (Tr.node (0) branch4329 branch4073))
    (Tr.node (0) (Tr.node (-1397962640340689121176926057) branch4330 branch4203) (Tr.node (0)
    branch4331 branch4205))) (Tr.node (0) (Tr.node (-1757117502897988267008540657) (Tr.node
    (-2041997354497354497354497356) branch4332 branch4206) (Tr.node (0) branch4333 branch4334))
    (Tr.node (0) (Tr.node (-1247594997594997594997595002) branch3933 branch4207) (Tr.node (0)
    branch4208 branch4336))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-898692810457516339869281046`. -/
def branch4338 : Tr ℤ :=
  (Tr.node (-898692810457516339869281046) (Tr.node (-733855185909980430528375734) (Tr.node
    (406504065040650406504065040) (Tr.node (-244259892525647288715192965) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-422297297297297297297297297) (Tr.node (-279173646007816862088218872)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-390930414386239249413604378) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1383463541666666666666666667`. -/
def branch4339 : Tr ℤ :=
  (Tr.node (1383463541666666666666666667) (Tr.node (781250000000000000000000000) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (591016548463356973995271867) (Tr.node (217013888888888888888888888) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (359195402298850574712643678) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1157407407407407407407407408`. -/
def branch4340 : Tr ℤ :=
  (Tr.node (1157407407407407407407407408) (Tr.node (-694444444444444444444444444) (Tr.node
    (440140845070422535211267605) (Tr.node (-173611111111111111111111111) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (276854928017718715393133997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (626566416040100250626566416) (Tr.node (-284252416145537237066515065) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1179245283018867924528301889`. -/
def branch4341 : Tr ℤ :=
  (Tr.node (-1179245283018867924528301889) (Tr.node (-903614457831325301204819277) (Tr.node
    (505050505050505050505050505) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-294985250737463126843657817) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4342 : Tr ℤ :=
  (Tr.node (0) (Tr.node (922309027777777777777777779) (Tr.node (-625782227784730913642052565)
    .nil .nil) (Tr.node (0) (Tr.node (-381388253241800152555301296) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-488281250000000000000000000) (Tr.node (295159386068476977567886658) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-328947368421052631578947368) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4343 : Tr ℤ :=
  (Tr.node (0) (Tr.node (710227272727272727272727272) (Tr.node (-336021505376344086021505376)
    (Tr.node (236742424242424242424242424) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-329163923633969716919025674) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (625000000000000000000000000) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1215277777777777777777777778`. -/
def branch4344 : Tr ℤ :=
  (Tr.node (1215277777777777777777777778) (Tr.node (0) (Tr.node (-512820512820512820512820512)
    (Tr.node (218531468531468531468531468) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (252016129032258064516129032) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-220458553791887125220458553) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (385802469135802469135802469) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1500496031746031746031746033`. -/
def branch4345 : Tr ℤ :=
  (Tr.node (-1500496031746031746031746033) (Tr.node (-730994152046783625730994152) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (292397660818713450292397660) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-434027777777777777777777778) .nil .nil) (Tr.node (0) (Tr.node
    (-428449014567266495287060839) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3136466096278149098096003563`. -/
def branch4346 : Tr ℤ :=
  (Tr.node (-3136466096278149098096003563) (Tr.node (-2142127451724974944789186276) (Tr.node (0)
    (Tr.node (1488095238095238095238095239) branch4338 branch4210) (Tr.node (0) branch4339
    branch4211)) (Tr.node (0) (Tr.node (0) branch4340 branch4084) (Tr.node (0) branch4341
    branch4342))) (Tr.node (0) (Tr.node (2507786096396293764714817350) (Tr.node
    (1653439153439153439153439154) branch4343 branch4212) (Tr.node (0) branch4213 branch4086))
    (Tr.node (0) (Tr.node (-1451049829214386176411492870) branch4344 branch4214) (Tr.node (0)
    branch4345 branch4216))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1219969969969969969969969971`. -/
def branch4347 : Tr ℤ :=
  (Tr.node (1219969969969969969969969971) (Tr.node (-854214123006833712984054669) (Tr.node
    (-525762355415352260778128286) (Tr.node (231481481481481481481481481) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (538793103448275862068965517) (Tr.node (254065040650406504065040650)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (390625000000000000000000000) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1054067460317460317460317461`. -/
def branch4348 : Tr ℤ :=
  (Tr.node (-1054067460317460317460317461) (Tr.node (-796178343949044585987261147) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-687757909215955983493810178) .nil .nil) (Tr.node (0) (Tr.node
    (-403551251008878127522195318) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1217532467532467532467532469`. -/
def branch4349 : Tr ℤ :=
  (Tr.node (1217532467532467532467532469) (Tr.node (765931372549019607843137255) (Tr.node
    (496031746031746031746031746) (Tr.node (137061403508771929824561403) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-296384113811499703615886188) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-992063492063492063492063493`. -/
def branch4350 : Tr ℤ :=
  (Tr.node (-992063492063492063492063493) (Tr.node (669642857142857142857142857) (Tr.node
    (-500500500500500500500500500) (Tr.node (205761316872427983539094650) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-282965478211658177702320316) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (368188512518409425625920471) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4351 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) (Tr.node
    (-255232261357835630423685553) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-419815281276238455079764903) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1151591289782244556113902848`. -/
def branch4352 : Tr ℤ :=
  (Tr.node (-1151591289782244556113902848) (Tr.node (0) (Tr.node (-517063081695966907962771458)
    (Tr.node (188253012048192771084337349) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-338066260987153482082488167) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-288184438040345821325648414) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-254065040650406504065040650) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1278659611992945326278659614`. -/
def branch4353 : Tr ℤ :=
  (Tr.node (-1278659611992945326278659614) (Tr.node (675154320987654320987654322) (Tr.node (0)
    (Tr.node (-259470679813181110534509600) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703703) (Tr.node (276854928017718715393133997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (376506024096385542168674698) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4354 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1636667426141110351636667428) (Tr.node
    (1556299603174603174603174605) branch4090 branch4218) (Tr.node (0) branch4347 branch4091))
    (Tr.node (0) (Tr.node (-1317619959861339171683999273) branch4348 branch3809) (Tr.node (0)
    branch4349 branch4220))) (Tr.node (0) (Tr.node (2721952780203876695104765282) (Tr.node
    (1447152935248173343411438652) branch4350 branch4094) (Tr.node (0) branch4351 branch4095))
    (Tr.node (0) (Tr.node (1942791005291005291005291010) branch4352 branch3950) (Tr.node (0)
    branch4353 branch4096))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1054067460317460317460317461`. -/
def branch4355 : Tr ℤ :=
  (Tr.node (1054067460317460317460317461) (Tr.node (-739644970414201183431952662) (Tr.node
    (-318877551020408163265306122) (Tr.node (-189393939393939393939393939) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-326583932070542129327237099) .nil .nil) .nil)) (Tr.node (0) .nil
    (Tr.node (0) (Tr.node (-392156862745098039215686274) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1225490196078431372549019608`. -/
def branch4356 : Tr ℤ :=
  (Tr.node (-1225490196078431372549019608) (Tr.node (-694444444444444444444444444) (Tr.node
    (496031746031746031746031746) (Tr.node (189393939393939393939393939) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (651041666666666666666666666) (Tr.node (-220458553791887125220458553) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `954861111111111111111111112`. -/
def branch4357 : Tr ℤ :=
  (Tr.node (954861111111111111111111112) (Tr.node (723938223938223938223938224) (Tr.node
    (-506585612968591691995947315) (Tr.node (-248632521133764296369965191) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (512295081967213114754098360) .nil .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1330700549450549450549450551`. -/
def branch4358 : Tr ℤ :=
  (Tr.node (1330700549450549450549450551) (Tr.node (-912408759124087591240875912) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (328947368421052631578947368) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (532670454545454545454545454) .nil .nil) (Tr.node (0) (Tr.node (-424088210347752332485156912)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4359 : Tr ℤ :=
  (Tr.node (0) (Tr.node (913742690058479532163742690) (Tr.node (548245614035087719298245614)
    (Tr.node (-274876305662451896646509070) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-262605042016806722689075630) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (694444444444444444444444444) .nil .nil) (Tr.node (0) (Tr.node (434027777777777777777777777)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1072303921568627450980392158`. -/
def branch4360 : Tr ℤ :=
  (Tr.node (1072303921568627450980392158) (Tr.node (0) (Tr.node (414593698175787728026533996)
    (Tr.node (-161082474226804123711340206) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (305250305250305250305250305) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-669344042838018741633199464) (Tr.node (-282326369282891022021456804) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4361 : Tr ℤ :=
  (Tr.node (0) (Tr.node (710227272727272727272727272) (Tr.node (385802469135802469135802469)
    (Tr.node (-250626566416040100250626566) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (280583613916947250280583613) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-699300699300699300699300699) (Tr.node (-201612903225806451612903225) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1091983556012332990750256939`. -/
def branch4362 : Tr ℤ :=
  (Tr.node (-1091983556012332990750256939) (Tr.node (789141414141414141414141414) .nil (Tr.node
    (0) (Tr.node (-352360817477096546863988724) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-576036866359447004608294931) (Tr.node (280583613916947250280583613) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5465510102102939202553275682`. -/
def branch4363 : Tr ℤ :=
  (Tr.node (5465510102102939202553275682) (Tr.node (-2382079985154321849950865568) (Tr.node (0)
    (Tr.node (0) branch4355 branch4223) (Tr.node (0) branch4356 branch4224)) (Tr.node (0)
    (Tr.node (-1488640327926042211756497473) branch4357 branch4225) (Tr.node (0) branch4358
    branch4359))) (Tr.node (0) (Tr.node (2687431963747753221437431968) (Tr.node
    (1555610670194003527336860673) branch4360 branch4227) (Tr.node (0) branch3957 branch4102))
    (Tr.node (0) (Tr.node (-1528439153439153439153439155) branch4361 branch4228) (Tr.node (0)
    branch4362 branch4229))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1062925170068027210884353742`. -/
def branch4364 : Tr ℤ :=
  (Tr.node (1062925170068027210884353742) (Tr.node (-751503006012024048096192385) (Tr.node
    (473484848484848484848484848) (Tr.node (227479526842584167424931756) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (173611111111111111111111111) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (496031746031746031746031746) (Tr.node (-281056773468240584598088813) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (370370370370370370370370370) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333335`. -/
def branch4365 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333335) (Tr.node (781250000000000000000000000) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-342700479780671692940370116) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-723589001447178002894356005) .nil .nil) (Tr.node (0) (Tr.node
    (-313283208020050125313283208) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1165021929824561403508771930`. -/
def branch4366 : Tr ℤ :=
  (Tr.node (1165021929824561403508771930) (Tr.node (644329896907216494845360825) (Tr.node (0)
    (Tr.node (226449275362318840579710144) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (589622641509433962264150943) .nil .nil) (Tr.node (0) (Tr.node (384024577572964669738863287)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4367 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-537056928034371643394199785) (Tr.node
    (191717791411042944785276073) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (288350634371395617070357554) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (284090909090909090909090909) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1175213675213675213675213676`. -/
def branch4368 : Tr ℤ :=
  (Tr.node (-1175213675213675213675213676) (Tr.node (771604938271604938271604939) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-288850375505488157134604274) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-410172272354388843314191960) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4369 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2378916447156752616797415708) (Tr.node (-1940103526790833292381279999)
    (Tr.node (-1259489302967563837129054523) branch4364 branch4231) (Tr.node (0) branch4365
    branch4107)) (Tr.node (0) (Tr.node (-2278990299823633156966490302) branch3965 branch4232)
    (Tr.node (0) branch4233 branch4109))) (Tr.node (0) (Tr.node (3013371430997527488755558933)
    (Tr.node (-1210517877184543851210517881) branch4366 branch4234) (Tr.node (0) branch4367
    branch4111)) (Tr.node (0) (Tr.node (2123015873015873015873015875) branch4368 branch3970)
    (Tr.node (0) branch4235 branch4112))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1021241830065359477124183007`. -/
def branch4370 : Tr ℤ :=
  (Tr.node (1021241830065359477124183007) (Tr.node (0) (Tr.node (452079566003616636528028933)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (271444082519001085776330076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (595238095238095238095238095) .nil .nil) (Tr.node (0) (Tr.node (-274122807017543859649122807)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1091269841269841269841269842`. -/
def branch4371 : Tr ℤ :=
  (Tr.node (1091269841269841269841269842) (Tr.node (732421875000000000000000000) (Tr.node
    (-522466039707419017763845350) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (534188034188034188034188034) (Tr.node (-289855072463768115942028985) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-966787989080982711555959965`. -/
def branch4372 : Tr ℤ :=
  (Tr.node (-966787989080982711555959965) .nil (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (245821042281219272369714847) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (317258883248730964467005076) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4373 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-804093567251461988304093568) (Tr.node (0) (Tr.node
    (251004016064257028112449799) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (651041666666666666666666667) (Tr.node (-208333333333333333333333333) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (394944707740916271721958925) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868055555555555555555555556`. -/
def branch4374 : Tr ℤ :=
  (Tr.node (868055555555555555555555556) (Tr.node (631313131313131313131313131) (Tr.node (0)
    (Tr.node (-246426811237062592410054213) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (500000000000000000000000000) (Tr.node (234741784037558685446009389) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-396510705789056304520222045) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1374421296296296296296296298`. -/
def branch4375 : Tr ℤ :=
  (Tr.node (-1374421296296296296296296298) (Tr.node (-874125874125874125874125874) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-417710944026733500417710944) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1076494427558257345491388047`. -/
def branch4376 : Tr ℤ :=
  (Tr.node (-1076494427558257345491388047) (Tr.node (672043010752688172043010753) (Tr.node
    (520833333333333333333333333) (Tr.node (215331610680447889750215331) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (402576489533011272141706924) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4377 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3309974363924541194090779635) (Tr.node (0) (Tr.node
    (1647534013605442176870748300) branch4370 branch4237) (Tr.node (0) branch4371 branch4238))
    (Tr.node (0) (Tr.node (1736546226677805625174046227) branch4115 branch4239) (Tr.node (0)
    branch4372 branch4373))) (Tr.node (0) (Tr.node (-1681708479954093989181708486) (Tr.node
    (1619853670634920634920634922) branch4374 branch4240) (Tr.node (0) branch4375 branch4118))
    (Tr.node (0) (Tr.node (0) branch3705 branch4242) (Tr.node (0) branch4376 branch4244))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1079776422764227642276422765`. -/
def branch4378 : Tr ℤ :=
  (Tr.node (1079776422764227642276422765) (Tr.node (-558035714285714285714285715) (Tr.node (0)
    (Tr.node (-245459008345606283750613647) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-327868852459016393442622950) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (617283950617283950617283950) (Tr.node (210437710437710437710437710) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4379 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (459558823529411764705882352) (Tr.node
    (-157828282828282828282828282) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (325520833333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (599520383693045563549160671) (Tr.node (-291205591147350029120559114) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4380 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-799573560767590618336886994) (Tr.node (487329434697855750487329434)
    (Tr.node (235849056603773584905660377) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-208333333333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-404203718674211802748585286) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4381 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-720164609053497942386831276) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-349895031490552834149755073) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-567322239031770045385779123) (Tr.node (222419928825622775800711743) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1302083333333333333333333335`. -/
def branch4382 : Tr ℤ :=
  (Tr.node (1302083333333333333333333335) (Tr.node (0) (Tr.node (445632798573975044563279857)
    (Tr.node (-202922077922077922077922077) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (277777777777777777777777777) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-420521446593776282590412111) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1341540404040404040404040404`. -/
def branch4383 : Tr ℤ :=
  (Tr.node (1341540404040404040404040404) (Tr.node (686813186813186813186813187) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-338524035206499661475964793) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (649350649350649350649350649) .nil .nil) (Tr.node (0) (Tr.node (-409500409500409500409500409)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4384 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-3115961123697855911963966054) (Tr.node (-3162066407337788916736285162)
    (Tr.node (-1237959571292904626237959572) branch4378 branch4246) (Tr.node (0) branch4379
    branch4123)) (Tr.node (0) (Tr.node (0) branch4380 branch4124) (Tr.node (0) branch4381
    branch3840))) (Tr.node (0) (Tr.node (-1888914717862086283138914720) (Tr.node
    (1647117180205415499533146595) branch4125 branch4248) (Tr.node (0) branch4382 branch4128))
    (Tr.node (0) (Tr.node (-1419801012192316540142627102) branch4383 branch3844) (Tr.node (0)
    branch4249 branch4129))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1012731481481481481481481483`. -/
def branch4385 : Tr ℤ :=
  (Tr.node (1012731481481481481481481483) (Tr.node (-742574257425742574257425743) (Tr.node
    (462962962962962962962962962) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (245098039215686274509803921) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (326797385620915032679738562) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4386 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-850340136054421768707482993) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (625000000000000000000000000) (Tr.node (-205592105263157894736842105) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-413564929693961952026468155) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1056067588325652841781874041`. -/
def branch4387 : Tr ℤ :=
  (Tr.node (-1056067588325652841781874041) (Tr.node (0) (Tr.node (462962962962962962962962962)
    (Tr.node (-171703296703296703296703296) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (321750321750321750321750321) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (651041666666666666666666666) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1264080901177675371223758322`. -/
def branch4388 : Tr ℤ :=
  (Tr.node (1264080901177675371223758322) (Tr.node (662878787878787878787878788) (Tr.node
    (473484848484848484848484848) (Tr.node (-257069408740359897172236503) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-217013888888888888888888888) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (563063063063063063063063063) (Tr.node (270562770562770562770562770) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (392464678178963893249607535) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4389 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-819830246913580246913580248) (Tr.node (524109014675052410901467505)
    (Tr.node (-179597701149425287356321839) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-383141762452107279693486590) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (657894736842105263157894737) (Tr.node (-320307495195387572069186418) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1139322916666666666666666667`. -/
def branch4390 : Tr ℤ :=
  (Tr.node (-1139322916666666666666666667) (Tr.node (-766871165644171779141104295) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-671140939597315436241610738) .nil .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1109467455621301775147928995`. -/
def branch4391 : Tr ℤ :=
  (Tr.node (-1109467455621301775147928995) (Tr.node (880281690140845070422535211) (Tr.node
    (-533617929562433297758804695) (Tr.node (191131498470948012232415902) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-550660792951541850220264317) (Tr.node (256147540983606557377049180) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1140132669983416252072968492`. -/
def branch4392 : Tr ℤ :=
  (Tr.node (-1140132669983416252072968492) (Tr.node (744047619047619047619047619) (Tr.node
    (476190476190476190476190476) (Tr.node (208855472013366750208855472) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (390625000000000000000000000) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3468927961702928657953740525`. -/
def branch4393 : Tr ℤ :=
  (Tr.node (-3468927961702928657953740525) (Tr.node (0) (Tr.node (-1810080757449178501810080759)
    (Tr.node (-1197035287944378853469762564) branch4385 branch4251) (Tr.node (0) branch4386
    branch4132)) (Tr.node (0) (Tr.node (1693121693121693121693121695) branch4387 branch4252)
    (Tr.node (0) branch4388 branch4389))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1554232804232804232804232806) branch4390 branch4254) (Tr.node (0) branch4391 branch4137))
    (Tr.node (0) (Tr.node (1968143738977072310405643743) branch4392 branch4256) (Tr.node (0)
    branch4257 branch4139))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `861528822055137844611528822`. -/
def branch4394 : Tr ℤ :=
  (Tr.node (861528822055137844611528822) (Tr.node (753012048192771084337349397) (Tr.node
    (-495540138751238850346878097) (Tr.node (-153186274509803921568627450) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-328731097961867192636423405) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) (Tr.node (-231481481481481481481481481) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1059322033898305084745762714`. -/
def branch4395 : Tr ℤ :=
  (Tr.node (-1059322033898305084745762714) (Tr.node (718390804597701149425287357) (Tr.node
    (-529100529100529100529100529) (Tr.node (244140625000000000000000000) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) .nil .nil) .nil)) .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1264880952380952380952380953`. -/
def branch4396 : Tr ℤ :=
  (Tr.node (1264880952380952380952380953) (Tr.node (-806451612903225806451612903) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (310559006211180124223602484) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (631313131313131313131313131) (Tr.node (214776632302405498281786941) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4397 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (525210084033613445378151261) (Tr.node (-297441998810232004759071980) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1018518518518518518518518520`. -/
def branch4398 : Tr ℤ :=
  (Tr.node (-1018518518518518518518518520) (Tr.node (0) (Tr.node (418760469011725293132328308)
    (Tr.node (239234449760765550239234449) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (508130081300813008130081300) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1446759259259259259259259260`. -/
def branch4399 : Tr ℤ :=
  (Tr.node (1446759259259259259259259260) (Tr.node (0) (Tr.node (403225806451612903225806451)
    (Tr.node (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (462962962962962962962962963) .nil .nil) (Tr.node (0) (Tr.node (400641025641025641025641025)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4400 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-792964244521337946943483276) (Tr.node (-624219725343320848938826466)
    (Tr.node (264550264550264550264550264) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node (0)
    (Tr.node (-318674314850223072020395156) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-473036896877956480605487228) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `229568411386593204775022956`. -/
def branch4401 : Tr ℤ :=
  (Tr.node (229568411386593204775022956) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4402 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (617283950617283950617283950) (Tr.node
    (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (360750360750360750360750360) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) (Tr.node (0) branch4401 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4403 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4559949457243317486905584291) (Tr.node (-1776337101256542717337561594)
    (Tr.node (0) branch4394 branch4259) (Tr.node (0) branch4395 branch4001)) (Tr.node (0)
    (Tr.node (1899388227513227513227513230) branch4396 branch4261) (Tr.node (0) branch4397
    branch4263))) (Tr.node (0) (Tr.node (3134919006503208944796785369) (Tr.node
    (-1396559482899689085256095567) branch4398 branch4264) (Tr.node (0) branch4399 branch4400))
    (Tr.node (0) (Tr.node (1941851551226551226551226555) branch4005 branch4265) (Tr.node (0)
    branch4266 branch4402))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3570623613390254009209660020`. -/
def branch4404 : Tr ℤ :=
  (Tr.node (3570623613390254009209660020) (Tr.node (-7973620911520161546086840980) (Tr.node
    (-6374078116993812448536208180) (Tr.node (6492549361375620857421996717) branch4276
    branch4286) (Tr.node (0) branch4294 branch4303)) (Tr.node (0) (Tr.node
    (-4831364941908659808766723402) branch4312 branch4319) (Tr.node (0) branch4328 branch4337)))
    (Tr.node (0) (Tr.node (-7323978891994886703534419124) (Tr.node
    (-4181966220064347800849480427) branch4346 branch4354) (Tr.node (0) branch4363 branch4369))
    (Tr.node (0) (Tr.node (0) branch4377 branch4384) (Tr.node (0) branch4393 branch4403))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-976562500000000000000000002`. -/
def branch4405 : Tr ℤ :=
  (Tr.node (-976562500000000000000000002) (Tr.node (694444444444444444444444444) (Tr.node
    (490196078431372549019607843) (Tr.node (-252016129032258064516129032) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-459558823529411764705882352) (Tr.node (240847784200385356454720616)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `228937728937728937728937728`. -/
def branch4406 : Tr ℤ :=
  (Tr.node (228937728937728937728937728) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4407 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-600961538461538461538461538) (Tr.node
    (201938610662358642972536348) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-372023809523809523809523809) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-651041666666666666666666667) (Tr.node (272925764192139737991266375) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `174825174825174825174825174`. -/
def branch4408 : Tr ℤ :=
  (Tr.node (174825174825174825174825174) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4409 : Tr ℤ :=
  (Tr.node (0) (Tr.node (767543859649122807017543860) (Tr.node (527426160337552742616033755) .nil
    .nil) (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-446428571428571428571428571) .nil .nil) (Tr.node (0) branch4408 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1074735449735449735449735451`. -/
def branch4410 : Tr ℤ :=
  (Tr.node (1074735449735449735449735451) (Tr.node (749400479616306954436450840) (Tr.node
    (-385802469135802469135802469) (Tr.node (192012288786482334869431643) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-294811320754716981132075471) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-240384615384615384615384615`. -/
def branch4411 : Tr ℤ :=
  (Tr.node (-240384615384615384615384615) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4412 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-425170068027210884353741496) (Tr.node
    (239463601532567049808429118) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (366568914956011730205278592) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-689338235294117647058823529) (Tr.node (173611111111111111111111111) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-473484848484848484848484848) .nil .nil) (Tr.node (0) branch4411
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-162760416666666666666666666`. -/
def branch4413 : Tr ℤ :=
  (Tr.node (-162760416666666666666666666) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4414 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-753837719298245614035087720) (Tr.node (534188034188034188034188034)
    (Tr.node (251509054325955734406438631) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (668449197860962566844919786) (Tr.node (-315656565656565656565656565) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-466417910447761194029850746) .nil .nil) (Tr.node (0) branch4413
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-182748538011695906432748538`. -/
def branch4415 : Tr ℤ :=
  (Tr.node (-182748538011695906432748538) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4416 : Tr ℤ :=
  (Tr.node (0) (Tr.node (784050179211469534050179212) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-367647058823529411764705882) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (-452898550724637681159420289) .nil .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-242248062015503875968992248`. -/
def branch4417 : Tr ℤ :=
  (Tr.node (-242248062015503875968992248) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4418 : Tr ℤ :=
  (Tr.node (0) (Tr.node (972985347985347985347985349) (Tr.node (-637755102040816326530612244)
    (Tr.node (-172176308539944903581267217) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-385802469135802469135802469) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (589622641509433962264150943) (Tr.node (308641975308641975308641975) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4417 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2952062709308383827084050957`. -/
def branch4419 : Tr ℤ :=
  (Tr.node (-2952062709308383827084050957) (Tr.node (0) (Tr.node (-1449342757936507936507936510)
    (Tr.node (-1667217813051146384479717814) branch4010 branch4151) (Tr.node (0) branch4405
    branch4407)) (Tr.node (0) (Tr.node (-1411106977513227513227513230) branch4270 branch4409)
    (Tr.node (0) branch4410 branch4412))) (Tr.node (0) (Tr.node (2546003582187792714108503586)
    (Tr.node (-1070011337868480725623582768) branch4272 branch4153) (Tr.node (0) branch4273
    branch4414)) (Tr.node (0) (Tr.node (1881246325690770135214579662) branch4274 branch4416)
    (Tr.node (0) branch4275 branch4418))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1019021739130434782608695655`. -/
def branch4420 : Tr ℤ :=
  (Tr.node (-1019021739130434782608695655) (Tr.node (850340136054421768707482993) (Tr.node
    (478927203065134099616858237) .nil .nil) (Tr.node (0) (Tr.node (-341530054644808743169398907)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (274725274725274725274725274) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (217013888888888888888888888) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `207641196013289036544850498`. -/
def branch4421 : Tr ℤ :=
  (Tr.node (207641196013289036544850498) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4422 : Tr ℤ :=
  (Tr.node (0) (Tr.node (810185185185185185185185185) (Tr.node (0) (Tr.node
    (225225225225225225225225225) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-374251497005988023952095808) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (548245614035087719298245614) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (434027777777777777777777777) .nil .nil) (Tr.node (0) branch4421
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-234082397003745318352059925`. -/
def branch4423 : Tr ℤ :=
  (Tr.node (-234082397003745318352059925) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4424 : Tr ℤ :=
  (Tr.node (0) (Tr.node (905797101449275362318840580) (Tr.node (555555555555555555555555555)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (304136253041362530413625304) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (568181818181818181818181818) (Tr.node (289351851851851851851851851) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4423 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `180897250361794500723589001`. -/
def branch4425 : Tr ℤ :=
  (Tr.node (180897250361794500723589001) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4426 : Tr ℤ :=
  (Tr.node (0) (Tr.node (744047619047619047619047621) (Tr.node (-631313131313131313131313131)
    (Tr.node (-275330396475770925110132158) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-320512820512820512820512820) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) (Tr.node (0) branch4425 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4427 : Tr ℤ :=
  (Tr.node (0) (Tr.node (894360269360269360269360270) (Tr.node (-462962962962962962962962962)
    .nil .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-679347826086956521739130435) (Tr.node (301932367149758454106280193) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch4428 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-822368421052631578947368421) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (308641975308641975308641975) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-526685393258426966292134832) (Tr.node (-198412698412698412698412698) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-408496732026143790849673202) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-243190661478599221789883268`. -/
def branch4429 : Tr ℤ :=
  (Tr.node (-243190661478599221789883268) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4430 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795717592592592592592592595) (Tr.node (-434027777777777777777777777)
    (Tr.node (268817204301075268817204301) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-721153846153846153846153846) .nil .nil) (Tr.node (0) (Tr.node
    (-484496124031007751937984496) .nil .nil) (Tr.node (0) branch4429 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4431 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2540675521217483333399309297) (Tr.node (2385521094402673350041771095)
    (Tr.node (-1207010582010582010582010584) branch4277 branch4158) (Tr.node (0) branch4420
    branch4422)) (Tr.node (0) (Tr.node (0) branch4279 branch4424) (Tr.node (0) branch4280
    branch4426))) (Tr.node (0) (Tr.node (-1573635002911318700792385006) (Tr.node (0) branch4282
    branch4160) (Tr.node (0) branch4283 branch4427)) (Tr.node (0) (Tr.node
    (2087466931216931216931216932) branch4428 branch4161) (Tr.node (0) branch4285 branch4430))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4432 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-844594594594594594594594595) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-535714285714285714285714286) .nil .nil) (Tr.node (0) (Tr.node
    (-412541254125412541254125412) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-147754137115839243498817966`. -/
def branch4433 : Tr ℤ :=
  (Tr.node (-147754137115839243498817966) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4434 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-922995780590717299578059072) (Tr.node (502008032128514056224899598)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (420875420875420875420875420) .nil .nil) (Tr.node (0) branch4433 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `213675213675213675213675213`. -/
def branch4435 : Tr ℤ :=
  (Tr.node (213675213675213675213675213) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4436 : Tr ℤ :=
  (Tr.node (0) (Tr.node (892857142857142857142857143) (Tr.node (0) (Tr.node
    (-265392781316348195329087048) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (336927223719676549865229110) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703704) (Tr.node (162760416666666666666666666) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (425170068027210884353741496) .nil .nil) (Tr.node (0) branch4435
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-972985347985347985347985350`. -/
def branch4437 : Tr ℤ :=
  (Tr.node (-972985347985347985347985350) (Tr.node (-707928802588996763754045308) (Tr.node
    (-541125541125541125541125541) (Tr.node (-198412698412698412698412698) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node (277777777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (369822485207100591715976331) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `210437710437710437710437710`. -/
def branch4438 : Tr ℤ :=
  (Tr.node (210437710437710437710437710) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4439 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (598086124401913875598086124) (Tr.node
    (205930807248764415156507413) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318066157760814249363867684) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (637755102040816326530612245) (Tr.node (308641975308641975308641975) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil) (Tr.node (0) branch4438
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4440 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-531914893617021276595744680) (Tr.node
    (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-344352617079889807162534435) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-548245614035087719298245614) (Tr.node (243664717348927875243664717) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (313283208020050125313283208) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `231481481481481481481481481`. -/
def branch4441 : Tr ℤ :=
  (Tr.node (231481481481481481481481481) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4442 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-763888888888888888888888890) (Tr.node (461254612546125461254612546)
    (Tr.node (-272331154684095860566448801) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-377643504531722054380664652) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (612745098039215686274509804) .nil .nil) (Tr.node (0) (Tr.node (-336021505376344086021505376)
    .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `226449275362318840579710144`. -/
def branch4443 : Tr ℤ :=
  (Tr.node (226449275362318840579710144) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4444 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-826719576719576719576719577) (Tr.node (516528925619834710743801652)
    .nil .nil) (Tr.node (0) (Tr.node (-368731563421828908554572271) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (340599455040871934604904632) .nil .nil) (Tr.node (0) branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `181950509461426491994177583`. -/
def branch4445 : Tr ℤ :=
  (Tr.node (181950509461426491994177583) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4446 : Tr ℤ :=
  (Tr.node (0) (Tr.node (964506172839506172839506173) (Tr.node (-641025641025641025641025641)
    (Tr.node (-277161862527716186252771618) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (714285714285714285714285714) (Tr.node (268817204301075268817204301) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (454545454545454545454545454) .nil .nil) (Tr.node (0) branch4445
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3143176998419543945182970846`. -/
def branch4447 : Tr ℤ :=
  (Tr.node (-3143176998419543945182970846) (Tr.node (3341252081752278718444924605) (Tr.node
    (2325148809523809523809523811) (Tr.node (1289682539682539682539682541) branch4287 branch4164)
    (Tr.node (0) branch4432 branch4434)) (Tr.node (0) (Tr.node (1638504864311315924219150029)
    branch4029 branch4436) (Tr.node (0) branch4437 branch4439))) (Tr.node (0) (Tr.node
    (2518721836156046682362471842) (Tr.node (1381373256373256373256373259) branch4290 branch4167)
    (Tr.node (0) branch4440 branch4442)) (Tr.node (0) (Tr.node (-1508328111946532999164578112)
    branch4292 branch4444) (Tr.node (0) branch4293 branch4446))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-198412698412698412698412698`. -/
def branch4448 : Tr ℤ :=
  (Tr.node (-198412698412698412698412698) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4449 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-992063492063492063492063492) (Tr.node (555555555555555555555555555)
    (Tr.node (203252032520325203252032520) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-375375375375375375375375375) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) .nil (Tr.node
    (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `201288244766505636070853462`. -/
def branch4450 : Tr ℤ :=
  (Tr.node (201288244766505636070853462) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4451 : Tr ℤ :=
  (Tr.node (0) (Tr.node (763888888888888888888888890) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-704887218045112781954887218) (Tr.node (-224014336917562724014336917) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-478927203065134099616858237) .nil .nil) (Tr.node (0) branch4450
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `193798449612403100775193798`. -/
def branch4452 : Tr ℤ :=
  (Tr.node (193798449612403100775193798) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4453 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) (Tr.node
    (-182215743440233236151603498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-612745098039215686274509804) (Tr.node (-305623471882640586797066014) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4452
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1258116883116883116883116884`. -/
def branch4454 : Tr ℤ :=
  (Tr.node (1258116883116883116883116884) (Tr.node (-694444444444444444444444445) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-346260387811634349030470914) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (483247422680412371134020618) (Tr.node (-200320512820512820512820512) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1060956790123456790123456791`. -/
def branch4455 : Tr ℤ :=
  (Tr.node (1060956790123456790123456791) (Tr.node (-710227272727272727272727272) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (440140845070422535211267606) (Tr.node
    (-288683602771362586605080831) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-236294896030245746691871455`. -/
def branch4456 : Tr ℤ :=
  (Tr.node (-236294896030245746691871455) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4457 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-900205761316872427983539095) (Tr.node (448028673835125448028673835)
    (Tr.node (-268817204301075268817204301) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (604838709677419354838709678) (Tr.node (233644859813084112149532710) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (438596491228070175438596491) .nil .nil) (Tr.node (0) branch4456
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `222816399286987522281639928`. -/
def branch4458 : Tr ℤ :=
  (Tr.node (222816399286987522281639928) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4459 : Tr ℤ :=
  (Tr.node (0) (Tr.node (1017720306513409961685823755) (Tr.node (-647668393782383419689119170)
    .nil .nil) (Tr.node (0) (Tr.node (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-726744186046511627906976744) (Tr.node (-324675324675324675324675324) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-301932367149758454106280193) .nil .nil) (Tr.node (0) branch4458
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4460 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3666572771443072704494081202) (Tr.node (-1673856114645588329798856118)
    (Tr.node (-1839451058201058201058201060) branch4295 branch4171) (Tr.node (0) branch4296
    branch4449)) (Tr.node (0) (Tr.node (-1364677815570672713529856388) branch4297 branch3892)
    (Tr.node (0) branch4298 branch4451))) (Tr.node (0) (Tr.node (-1883514200765662753966847537)
    (Tr.node (-1354662698412698412698412700) branch4299 branch4453) (Tr.node (0) branch4454
    branch4301)) (Tr.node (0) (Tr.node (0) branch4455 branch4457) (Tr.node (0) branch4302
    branch4459))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-986842105263157894736842107`. -/
def branch4461 : Tr ℤ :=
  (Tr.node (-986842105263157894736842107) (Tr.node (0) (Tr.node (434027777777777777777777777)
    (Tr.node (189107413010590015128593040) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-340136054421768707482993197) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (504032258064516129032258064) (Tr.node (-231481481481481481481481481) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-236966824644549763033175355`. -/
def branch4462 : Tr ℤ :=
  (Tr.node (-236966824644549763033175355) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4463 : Tr ℤ :=
  (Tr.node (0) (Tr.node (976562500000000000000000000) (Tr.node (-390625000000000000000000000)
    (Tr.node (246548323471400394477317554) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-372578241430700447093889716) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (616776315789473684210526316) .nil .nil) (Tr.node (0) (Tr.node (425170068027210884353741496)
    .nil .nil) (Tr.node (0) branch4462 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-233426704014939309056956115`. -/
def branch4464 : Tr ℤ :=
  (Tr.node (-233426704014939309056956115) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4465 : Tr ℤ :=
  (Tr.node (0) (Tr.node (890313390313390313390313390) (Tr.node (-580046403712296983758700696)
    .nil .nil) (Tr.node (0) (Tr.node (350140056022408963585434173) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (538793103448275862068965517) (Tr.node (-306748466257668711656441717) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-277777777777777777777777777) .nil .nil) (Tr.node (0) branch4464
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4466 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-704508856682769726247987117) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (515109890109890109890109890) (Tr.node (221238938053097345132743362) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-149880095923261390887290167`. -/
def branch4467 : Tr ℤ :=
  (Tr.node (-149880095923261390887290167) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4468 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-801282051282051282051282052) (Tr.node (-462962962962962962962962962)
    (Tr.node (-274423710208562019758507135) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node (0)
    (Tr.node (306372549019607843137254901) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4467 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1077586206896551724137931036`. -/
def branch4469 : Tr ℤ :=
  (Tr.node (-1077586206896551724137931036) (Tr.node (-678294573643410852713178295) (Tr.node
    (462962962962962962962962962) (Tr.node (-254323499491353001017293997) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (545851528384279475982532751) (Tr.node (270562770562770562770562770)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4470 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-614250614250614250614250614) .nil .nil) (Tr.node (0)
    (Tr.node (344352617079889807162534435) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (558035714285714285714285715) (Tr.node (-316055625790139064475347661) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-325520833333333333333333333) .nil .nil) (Tr.node (0) branch4441
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-162337662337662337662337662`. -/
def branch4471 : Tr ℤ :=
  (Tr.node (-162337662337662337662337662) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4472 : Tr ℤ :=
  (Tr.node (0) (Tr.node (810185185185185185185185185) (Tr.node (555555555555555555555555555)
    (Tr.node (-267379679144385026737967914) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-228937728937728937728937728) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (270562770562770562770562770) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-453720508166969147005444646) .nil .nil) (Tr.node (0) branch4471 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1215627095908786049631120055`. -/
def branch4473 : Tr ℤ :=
  (Tr.node (-1215627095908786049631120055) (Tr.node (-771604938271604938271604938) (Tr.node
    (514403292181069958847736625) (Tr.node (193798449612403100775193798) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-351617440225035161744022503) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-573394495412844036697247706) (Tr.node (-224014336917562724014336917) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-195312500000000000000000000`. -/
def branch4474 : Tr ℤ :=
  (Tr.node (-195312500000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4475 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (478927203065134099616858237) (Tr.node
    (263713080168776371308016877) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-712927756653992395437262357) (Tr.node (241779497098646034816247582) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4474 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4476 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2164621903222139581539028929) (Tr.node (2034320672713529856386999247)
    (Tr.node (-1149533887629125724363819604) branch4304 branch4178) (Tr.node (0) branch4461
    branch4463)) (Tr.node (0) (Tr.node (1897321428571428571428571429) branch4306 branch4465)
    (Tr.node (0) branch4466 branch4468))) (Tr.node (0) (Tr.node (2294718974112771105252308262)
    (Tr.node (1513567138567138567138567141) branch4050 branch4181) (Tr.node (0) branch4469
    branch4470)) (Tr.node (0) (Tr.node (1845134755291005291005291009) branch4310 branch4472)
    (Tr.node (0) branch4473 branch4475))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4477 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-253292806484295845997973657) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (506756756756756756756756757) (Tr.node (-181159420289855072463768115) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-414593698175787728026533996) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `220458553791887125220458553`. -/
def branch4478 : Tr ℤ :=
  (Tr.node (220458553791887125220458553) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4479 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-852826510721247563352826511) (Tr.node (438596491228070175438596491)
    (Tr.node (221631205673758865248226950) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-366032210834553440702781844) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-217013888888888888888888888) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) (Tr.node (0) branch4478
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-241545893719806763285024154`. -/
def branch4480 : Tr ℤ :=
  (Tr.node (-241545893719806763285024154) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4481 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-959429824561403508771929825) (Tr.node (-632911392405063291139240506)
    .nil .nil) (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (637755102040816326530612245) (Tr.node (-231481481481481481481481481) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch4480
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `174337517433751743375174337`. -/
def branch4482 : Tr ℤ :=
  (Tr.node (174337517433751743375174337) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4483 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-744047619047619047619047619) (Tr.node (548245614035087719298245614)
    (Tr.node (230627306273062730627306273) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (609756097560975609756097560) .nil .nil) (Tr.node (0) (Tr.node (-444049733570159857904085257)
    .nil .nil) (Tr.node (0) branch4482 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1129518072289156626506024098`. -/
def branch4484 : Tr ℤ :=
  (Tr.node (-1129518072289156626506024098) (Tr.node (738770685579196217494089835) (Tr.node
    (-535331905781584582441113490) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (459558823529411764705882353) (Tr.node (283446712018140589569160997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-288018433179723502304147465) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `231910946196660482374768089`. -/
def branch4485 : Tr ℤ :=
  (Tr.node (231910946196660482374768089) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4486 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-779478458049886621315192745) (Tr.node (0) (Tr.node
    (-273224043715846994535519125) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (593354430379746835443037974) (Tr.node (238095238095238095238095238) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (429553264604810996563573883) .nil .nil) (Tr.node (0) branch4485
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4487 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2949729911660428773895552801) (Tr.node (-1832319997524675887248986667)
    (Tr.node (1439869929453262786596119932) branch4055 branch4186) (Tr.node (0) branch4477
    branch4056)) (Tr.node (0) (Tr.node (0) branch4314 branch4479) (Tr.node (0) branch4315
    branch4481))) (Tr.node (0) (Tr.node (0) (Tr.node (1519510582010582010582010584) branch4316
    branch4483) (Tr.node (0) branch4484 branch4486)) (Tr.node (0) (Tr.node
    (-1399518140589569160997732429) branch4318 branch4191) (Tr.node (0) branch4192 branch4061))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-237416904083570750237416904`. -/
def branch4488 : Tr ℤ :=
  (Tr.node (-237416904083570750237416904) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4489 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (558035714285714285714285714)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (612745098039215686274509804) (Tr.node
    (-313676286072772898368883312) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-300480769230769230769230769) .nil .nil) (Tr.node (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4490 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-812647754137115839243498819) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (-476190476190476190476190476) .nil .nil) (Tr.node (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1370614035087719298245614035`. -/
def branch4491 : Tr ℤ :=
  (Tr.node (1370614035087719298245614035) (Tr.node (639619883040935672514619883) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node (-325520833333333333333333333)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-156250000000000000000000000`. -/
def branch4492 : Tr ℤ :=
  (Tr.node (-156250000000000000000000000) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4493 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (-617283950617283950617283950)
    (Tr.node (257731958762886597938144329) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (263713080168776371308016877) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-469043151969981238273921200) .nil .nil) (Tr.node (0) branch4492 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1023065476190476190476190477`. -/
def branch4494 : Tr ℤ :=
  (Tr.node (1023065476190476190476190477) (Tr.node (-672043010752688172043010752) (Tr.node
    (449640287769784172661870503) .nil .nil) (Tr.node (0) (Tr.node (-337381916329284750337381916)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-525210084033613445378151261) .nil .nil) (Tr.node
    (0) (Tr.node (-284090909090909090909090909) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-235626767200754005655042412`. -/
def branch4495 : Tr ℤ :=
  (Tr.node (-235626767200754005655042412) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4496 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-883838383838383838383838385) (Tr.node (0) (Tr.node
    (-212585034013605442176870748) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-369276218611521418020679468) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-639931740614334470989761092) (Tr.node (-219298245614035087719298245) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) (Tr.node (0) branch4495
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `202265372168284789644012944`. -/
def branch4497 : Tr ℤ :=
  (Tr.node (202265372168284789644012944) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4498 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (534188034188034188034188034) (Tr.node
    (207986688851913477537437603) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-387596899224806201550387596) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (625000000000000000000000000) (Tr.node (295508274231678486997635933) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch4497
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-4081938086719231827932683919`. -/
def branch4499 : Tr ℤ :=
  (Tr.node (-4081938086719231827932683919) (Tr.node (3372942998859862492695365523) (Tr.node
    (2262963543117051888981713544) (Tr.node (0) branch4320 branch4194) (Tr.node (0) branch4321
    branch4489)) (Tr.node (0) (Tr.node (-1273699294532627865961199299) branch4322 branch4195)
    (Tr.node (0) branch4323 branch4490))) (Tr.node (0) (Tr.node (-1719158556564571602165587130)
    (Tr.node (-1130578017370470200658879908) branch4325 branch4197) (Tr.node (0) branch4491
    branch4493)) (Tr.node (0) (Tr.node (0) branch4494 branch4496) (Tr.node (0) branch4327
    branch4498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1253858024691358024691358026`. -/
def branch4500 : Tr ℤ :=
  (Tr.node (1253858024691358024691358026) (Tr.node (0) (Tr.node (504032258064516129032258064)
    (Tr.node (-175070028011204481792717086) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (277777777777777777777777777) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `198412698412698412698412698`. -/
def branch4501 : Tr ℤ :=
  (Tr.node (198412698412698412698412698) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4502 : Tr ℤ :=
  (Tr.node (0) (Tr.node (682043650793650793650793652) (Tr.node (-378787878787878787878787878)
    (Tr.node (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-375939849624060150375939849) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-667259786476868327402135232) (Tr.node (-205592105263157894736842105) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (438596491228070175438596491) .nil .nil) (Tr.node (0) branch4501
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-234741784037558685446009389`. -/
def branch4503 : Tr ℤ :=
  (Tr.node (-234741784037558685446009389) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4504 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-588235294117647058823529411) (Tr.node
    (200000000000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (320512820512820512820512820) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-631313131313131313131313131) (Tr.node (257201646090534979423868312) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) (Tr.node (0) branch4503
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `203583061889250814332247557`. -/
def branch4505 : Tr ℤ :=
  (Tr.node (203583061889250814332247557) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4506 : Tr ℤ :=
  (Tr.node (0) (Tr.node (714869281045751633986928105) (Tr.node (432525951557093425605536332)
    (Tr.node (-264550264550264550264550264) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-277777777777777777777777777) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703704) .nil .nil) (Tr.node (0) (Tr.node (-445632798573975044563279857)
    .nil .nil) (Tr.node (0) branch4505 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `843253968253968253968253970`. -/
def branch4507 : Tr ℤ :=
  (Tr.node (843253968253968253968253970) (Tr.node (744047619047619047619047619) (Tr.node (0)
    (Tr.node (-255885363357215967246673490) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (555555555555555555555555555) (Tr.node (-212585034013605442176870748) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-421585160202360876897133220) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4508 : Tr ℤ :=
  (Tr.node (0) (Tr.node (912800687285223367697594502) (Tr.node (543478260869565217391304347)
    (Tr.node (205254515599343185550082101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-686813186813186813186813187) (Tr.node (307125307125307125307125307) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4406 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4509 : Tr ℤ :=
  (Tr.node (0) (Tr.node (781250000000000000000000000) (Tr.node (389408099688473520249221183) .nil
    .nil) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (496031746031746031746031746) (Tr.node (216637781629116117850953206) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (341530054644808743169398907) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `177304964539007092198581560`. -/
def branch4510 : Tr ℤ :=
  (Tr.node (177304964539007092198581560) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4511 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-905797101449275362318840580) (Tr.node (-599520383693045563549160671)
    (Tr.node (224014336917562724014336917) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (434027777777777777777777777) (Tr.node (-312109862671660424469413233) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-458715596330275229357798165) .nil .nil) (Tr.node (0) branch4510
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4512 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4214241074596886594860657157) (Tr.node (0) (Tr.node
    (-1270537454747981063770537455) branch3657 branch4202) (Tr.node (0) branch4500 branch4502))
    (Tr.node (0) (Tr.node (-1397962640340689121176926057) branch4330 branch4504) (Tr.node (0)
    branch4331 branch4205))) (Tr.node (0) (Tr.node (-1757117502897988267008540657) (Tr.node
    (-2041997354497354497354497356) branch4332 branch4506) (Tr.node (0) branch4507 branch4508))
    (Tr.node (0) (Tr.node (-1247594997594997594997595002) branch4509 branch4511) (Tr.node (0)
    branch4208 branch4336))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1220703125000000000000000001`. -/
def branch4513 : Tr ℤ :=
  (Tr.node (1220703125000000000000000001) (Tr.node (781250000000000000000000000) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (443262411347517730496453901) (Tr.node (217013888888888888888888888) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (359195402298850574712643678) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `194250194250194250194250194`. -/
def branch4514 : Tr ℤ :=
  (Tr.node (194250194250194250194250194) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4515 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-830959164292497625830959164) .nil (Tr.node (0) (Tr.node
    (-363636363636363636363636363) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-617792421746293245469522241) (Tr.node (229779411764705882352941176) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-446827524575513851653261840) .nil .nil) (Tr.node (0) branch4514
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-954627133872416891284815816`. -/
def branch4516 : Tr ℤ :=
  (Tr.node (-954627133872416891284815816) (Tr.node (-702811244979919678714859438) (Tr.node
    (505050505050505050505050505) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-294985250737463126843657817) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-240500240500240500240500240`. -/
def branch4517 : Tr ℤ :=
  (Tr.node (-240500240500240500240500240) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4518 : Tr ℤ :=
  (Tr.node (0) (Tr.node (922309027777777777777777779) (Tr.node (-625782227784730913642052565)
    .nil .nil) (Tr.node (0) (Tr.node (-381388253241800152555301296) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-488281250000000000000000000) (Tr.node (295159386068476977567886658) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-328947368421052631578947368) .nil .nil) (Tr.node (0) branch4517
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1071428571428571428571428572`. -/
def branch4519 : Tr ℤ :=
  (Tr.node (-1071428571428571428571428572) (Tr.node (-744047619047619047619047619) (Tr.node
    (-396825396825396825396825396) .nil .nil) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-545851528384279475982532751) (Tr.node (267094017094017094017094017) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4520 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-271886895051658510059815116) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328947368421052631578947368) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-670840787119856887298747764) (Tr.node (-196540880503144654088050314) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-466853408029878618113912231) .nil .nil) (Tr.node (0) branch4441
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-235072872590503055947343676`. -/
def branch4521 : Tr ℤ :=
  (Tr.node (-235072872590503055947343676) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4522 : Tr ℤ :=
  (Tr.node (0) (Tr.node (930059523809523809523809524) (Tr.node (-590318772136953955135773317)
    (Tr.node (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-634517766497461928934010152) (Tr.node (-309597523219814241486068111) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4521 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3334878794690847510794416261`. -/
def branch4523 : Tr ℤ :=
  (Tr.node (-3334878794690847510794416261) (Tr.node (-2310138204413146987799938964) (Tr.node (0)
    (Tr.node (1488095238095238095238095239) branch4338 branch4210) (Tr.node (0) branch4513
    branch4211)) (Tr.node (0) (Tr.node (0) branch4340 branch4515) (Tr.node (0) branch4516
    branch4518))) (Tr.node (0) (Tr.node (2507786096396293764714817350) (Tr.node
    (1455026455026455026455026456) branch4343 branch4212) (Tr.node (0) branch4519 branch4520))
    (Tr.node (0) (Tr.node (-1451049829214386176411492870) branch4344 branch4522) (Tr.node (0)
    branch4345 branch4216))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `175561797752808988764044943`. -/
def branch4524 : Tr ℤ :=
  (Tr.node (175561797752808988764044943) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4525 : Tr ℤ :=
  (Tr.node (0) (Tr.node (905797101449275362318840579) (Tr.node (-584795321637426900584795321)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-450045004500450045004500450) .nil .nil) (Tr.node (0) branch4524 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `233426704014939309056956115`. -/
def branch4526 : Tr ℤ :=
  (Tr.node (233426704014939309056956115) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4527 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-821385902031063321385902032) (Tr.node (-434027777777777777777777777)
    (Tr.node (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-700934579439252336448598131) (Tr.node (240384615384615384615384615) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-372023809523809523809523809) .nil .nil) (Tr.node (0) branch4526
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-165343915343915343915343915`. -/
def branch4528 : Tr ℤ :=
  (Tr.node (-165343915343915343915343915) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4529 : Tr ℤ :=
  (Tr.node (0) (Tr.node (716145833333333333333333334) (Tr.node (-619578686493184634448574969)
    (Tr.node (238549618320610687022900763) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (679347826086956521739130434) (Tr.node (306372549019607843137254901) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `223214285714285714285714285`. -/
def branch4530 : Tr ℤ :=
  (Tr.node (223214285714285714285714285) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4531 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-891946992864424057084607544) (Tr.node (-405844155844155844155844155)
    .nil .nil) (Tr.node (0) (Tr.node (355618776671408250355618776) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (534188034188034188034188034) .nil .nil) (Tr.node (0) (Tr.node
    (416666666666666666666666666) .nil .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `212585034013605442176870748`. -/
def branch4532 : Tr ℤ :=
  (Tr.node (212585034013605442176870748) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4533 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-645161290322580645161290322) (Tr.node
    (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (372023809523809523809523809) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (672043010752688172043010753) (Tr.node (269687162891046386192017259) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4534 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1799005088478772689299005090) (Tr.node
    (1556299603174603174603174605) branch4090 branch4218) (Tr.node (0) branch4347 branch4091))
    (Tr.node (0) (Tr.node (-1317619959861339171683999273) branch4348 branch4525) (Tr.node (0)
    branch4349 branch4527))) (Tr.node (0) (Tr.node (2721952780203876695104765282) (Tr.node
    (1447152935248173343411438652) branch4350 branch4094) (Tr.node (0) branch4351 branch4529))
    (Tr.node (0) (Tr.node (1942791005291005291005291010) branch4352 branch4531) (Tr.node (0)
    branch4353 branch4533))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1002673796791443850267379680`. -/
def branch4535 : Tr ℤ :=
  (Tr.node (-1002673796791443850267379680) (Tr.node (-694444444444444444444444444) (Tr.node
    (496031746031746031746031746) (Tr.node (189393939393939393939393939) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (-220458553791887125220458553) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `217013888888888888888888888`. -/
def branch4536 : Tr ℤ :=
  (Tr.node (217013888888888888888888888) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4537 : Tr ℤ :=
  (Tr.node (0) (Tr.node (852826510721247563352826511) (Tr.node (-416666666666666666666666666)
    (Tr.node (-270124257158292814694759589) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-373412994772218073188946975) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (571646341463414634146341464) (Tr.node (234962406015037593984962406) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (384024577572964669738863287) .nil .nil) (Tr.node (0) branch4536
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-186011904761904761904761904`. -/
def branch4538 : Tr ℤ :=
  (Tr.node (-186011904761904761904761904) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4539 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (544662309368191721132897603) (Tr.node
    (-165343915343915343915343915) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-364697301239970824215900802) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (516528925619834710743801653) (Tr.node (-307314074984634296250768285) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (336021505376344086021505376) .nil .nil) (Tr.node (0) branch4538
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1330700549450549450549450551`. -/
def branch4540 : Tr ℤ :=
  (Tr.node (1330700549450549450549450551) (Tr.node (-709651257096512570965125710) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (328947368421052631578947368) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (532670454545454545454545454) .nil .nil) (Tr.node (0) (Tr.node (-424088210347752332485156912)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1193576388888888888888888890`. -/
def branch4541 : Tr ℤ :=
  (Tr.node (1193576388888888888888888890) (Tr.node (-683060109289617486338797814) (Tr.node
    (-532481363152289669861554845) .nil .nil) (Tr.node (0) (Tr.node (258264462809917355371900826)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (372023809523809523809523809) (Tr.node
    (-292911540714704159343878148) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-418410041841004184100418410) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `230840258541089566020313942`. -/
def branch4542 : Tr ℤ :=
  (Tr.node (230840258541089566020313942) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4543 : Tr ℤ :=
  (Tr.node (0) (Tr.node (885416666666666666666666667) (Tr.node (-616522811344019728729963008)
    (Tr.node (204248366013071895424836601) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-675675675675675675675675675) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4542 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4544 : Tr ℤ :=
  (Tr.node (0) (Tr.node (710227272727272727272727272) (Tr.node (385802469135802469135802469)
    (Tr.node (-250626566416040100250626566) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (280583613916947250280583613) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-524475524475524475524475525) (Tr.node (-201612903225806451612903225) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-146713615023474178403755868`. -/
def branch4545 : Tr ℤ :=
  (Tr.node (-146713615023474178403755868) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4546 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-881168177240684793554884190) (Tr.node (493096646942800788954635108)
    (Tr.node (-267809319764327798607391537) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) (Tr.node (-310366232153941651148355058) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4545 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1241863651935594381637547106`. -/
def branch4547 : Tr ℤ :=
  (Tr.node (-1241863651935594381637547106) (Tr.node (789141414141414141414141414) .nil (Tr.node
    (0) (Tr.node (-352360817477096546863988724) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-576036866359447004608294931) (Tr.node (280583613916947250280583613) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4548 : Tr ℤ :=
  (Tr.node (0) (Tr.node (779478458049886621315192745) (Tr.node (0) (Tr.node
    (-200320512820512820512820512) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (370370370370370370370370370) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (242248062015503875968992248) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-483091787439613526570048309) .nil .nil) (Tr.node (0) branch4441
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5151431819274656374270447400`. -/
def branch4549 : Tr ℤ :=
  (Tr.node (5151431819274656374270447400) (Tr.node (-2150598503672840368469384087) (Tr.node (0)
    (Tr.node (0) branch4355 branch4223) (Tr.node (0) branch4535 branch4537)) (Tr.node (0)
    (Tr.node (-1259702598988313274027559745) branch4357 branch4539) (Tr.node (0) branch4540
    branch4359))) (Tr.node (0) (Tr.node (2687431963747753221437431968) (Tr.node
    (1555610670194003527336860673) branch4360 branch4227) (Tr.node (0) branch4541 branch4543))
    (Tr.node (0) (Tr.node (-1528439153439153439153439155) branch4544 branch4546) (Tr.node (0)
    branch4547 branch4548))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333335`. -/
def branch4550 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333335) (Tr.node (781250000000000000000000000) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-342700479780671692940370116) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-542691751085383502170767004) .nil .nil) (Tr.node (0) (Tr.node
    (-313283208020050125313283208) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `178571428571428571428571428`. -/
def branch4551 : Tr ℤ :=
  (Tr.node (178571428571428571428571428) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4552 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-746471226927252985884907709) (Tr.node (-610500610500610500610500610)
    (Tr.node (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (281531531531531531531531531) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (297619047619047619047619047) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (405844155844155844155844155) .nil .nil) (Tr.node (0) branch4551 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-234631628343500703894885030`. -/
def branch4553 : Tr ℤ :=
  (Tr.node (-234631628343500703894885030) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4554 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-860373647984267453294001967) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (595238095238095238095238095) (Tr.node (-212585034013605442176870748) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-451671183378500451671183378) .nil .nil) (Tr.node (0) branch4553
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-241896468311562651185292694`. -/
def branch4555 : Tr ℤ :=
  (Tr.node (-241896468311562651185292694) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4556 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    .nil) (Tr.node (0) (Tr.node (-706214689265536723163841808) (Tr.node
    (-321543408360128617363344051) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch4555 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-961538461538461538461538463`. -/
def branch4557 : Tr ℤ :=
  (Tr.node (-961538461538461538461538463) (Tr.node (771604938271604938271604939) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-288850375505488157134604274) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-410172272354388843314191960) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-236406619385342789598108747`. -/
def branch4558 : Tr ℤ :=
  (Tr.node (-236406619385342789598108747) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4559 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-946969696969696969696969696) (Tr.node (-598802395209580838323353293)
    .nil .nil) (Tr.node (0) (Tr.node (-371195248700816629547141796) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (595238095238095238095238095) (Tr.node (259605399792315680166147455) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (343406593406593406593406593) .nil .nil) (Tr.node (0) branch4558
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `182748538011695906432748538`. -/
def branch4560 : Tr ℤ :=
  (Tr.node (182748538011695906432748538) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4561 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795717592592592592592592595) (Tr.node (612745098039215686274509803)
    (Tr.node (268528464017185821697099892) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node (0)
    (Tr.node (305250305250305250305250305) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-486854917234664070107108081) .nil .nil) (Tr.node (0) branch4560 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4562 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2330824726627358957209850304) (Tr.node (-1706676822775893983324323884)
    (Tr.node (-1259489302967563837129054523) branch4364 branch4231) (Tr.node (0) branch4550
    branch4552)) (Tr.node (0) (Tr.node (-2278990299823633156966490302) branch3965 branch4554)
    (Tr.node (0) branch4233 branch4556))) (Tr.node (0) (Tr.node (2845360678309355445744806245)
    (Tr.node (-1368346160012826679493346163) branch4366 branch4234) (Tr.node (0) branch4367
    branch4111)) (Tr.node (0) (Tr.node (1927703373015873015873015875) branch4557 branch4559)
    (Tr.node (0) branch4235 branch4561))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `892857142857142857142857144`. -/
def branch4563 : Tr ℤ :=
  (Tr.node (892857142857142857142857144) (Tr.node (732421875000000000000000000) (Tr.node
    (-522466039707419017763845350) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (534188034188034188034188034) (Tr.node (-289855072463768115942028985) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-237079184447605500237079184`. -/
def branch4564 : Tr ℤ :=
  (Tr.node (-237079184447605500237079184) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4565 : Tr ℤ :=
  (Tr.node (0) (Tr.node (982704402515723270440251572) (Tr.node (-603136308805790108564535585)
    (Tr.node (148809523809523809523809523) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (325520833333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (543478260869565217391304348) (Tr.node (300480769230769230769230769) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4564 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `175070028011204481792717086`. -/
def branch4566 : Tr ℤ :=
  (Tr.node (175070028011204481792717086) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4567 : Tr ℤ :=
  (Tr.node (0) (Tr.node (771604938271604938271604939) (Tr.node (-580720092915214866434378629)
    (Tr.node (-265251989389920424403183023) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-558035714285714285714285714) (Tr.node (-306936771025168815224063842) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4566
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-240731824747231584015406836`. -/
def branch4568 : Tr ℤ :=
  (Tr.node (-240731824747231584015406836) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4569 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-804093567251461988304093568) (Tr.node (0) (Tr.node
    (251004016064257028112449799) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-381970970206264323911382734) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (651041666666666666666666667) (Tr.node (-208333333333333333333333333) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (394944707740916271721958925) .nil .nil) (Tr.node (0) branch4568
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1374421296296296296296296298`. -/
def branch4570 : Tr ℤ :=
  (Tr.node (-1374421296296296296296296298) (Tr.node (-679875679875679875679875680) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-417710944026733500417710944) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4571 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-761351052048726467331118495) (Tr.node (0) (Tr.node
    (-272182906913445835601524224) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (282805429864253393665158371) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-578703703703703703703703703) (Tr.node (303030303030303030303030303) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-467726847521047708138447146) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1117886178861788617886178863`. -/
def branch4572 : Tr ℤ :=
  (Tr.node (-1117886178861788617886178863) (Tr.node (811688311688311688311688311) (Tr.node
    (427350427350427350427350427) .nil .nil) (Tr.node (0) (Tr.node (-336700336700336700336700336)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-523012552301255230125523013) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `205592105263157894736842105`. -/
def branch4573 : Tr ℤ :=
  (Tr.node (205592105263157894736842105) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4574 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-781250000000000000000000000) (Tr.node (443262411347517730496453900)
    (Tr.node (257997936016511867905056759) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-368459837877671333824613117) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (578703703703703703703703704) .nil .nil) (Tr.node (0) (Tr.node (434027777777777777777777777)
    .nil .nil) (Tr.node (0) branch4573 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1224248564674096588990206013`. -/
def branch4575 : Tr ℤ :=
  (Tr.node (-1224248564674096588990206013) (Tr.node (672043010752688172043010753) (Tr.node
    (520833333333333333333333333) (Tr.node (215331610680447889750215331) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (402576489533011272141706924) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `224618149146451033243486073`. -/
def branch4576 : Tr ℤ :=
  (Tr.node (224618149146451033243486073) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4577 : Tr ℤ :=
  (Tr.node (0) (Tr.node (983796296296296296296296296) (Tr.node (558035714285714285714285714) .nil
    .nil) (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-714285714285714285714285714) (Tr.node (304878048780487804878048780) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (361271676300578034682080924) .nil .nil) (Tr.node (0) branch4576
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4578 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3141055445005622275171860717) (Tr.node (0) (Tr.node
    (1482190098261526832955404385) branch4370 branch4237) (Tr.node (0) branch4563 branch4565))
    (Tr.node (0) (Tr.node (1553797688666109718741297689) branch4115 branch4567) (Tr.node (0)
    branch4372 branch4569))) (Tr.node (0) (Tr.node (-1450226998472612507700227005) (Tr.node
    (1424541170634920634920634922) branch4374 branch4240) (Tr.node (0) branch4570 branch4571))
    (Tr.node (0) (Tr.node (0) branch4572 branch4574) (Tr.node (0) branch4575 branch4577))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4579 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (459558823529411764705882352) (Tr.node
    (-157828282828282828282828282) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (325520833333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (449640287769784172661870504) (Tr.node (-291205591147350029120559114) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-237981913374583531651594478`. -/
def branch4580 : Tr ℤ :=
  (Tr.node (-237981913374583531651594478) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4581 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-943905070118662351672060411) (Tr.node (456204379562043795620437956)
    (Tr.node (-217013888888888888888888888) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-283446712018140589569160997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-663716814159292035398230089) .nil .nil) (Tr.node (0) (Tr.node
    (-464252553389043639740018570) .nil .nil) (Tr.node (0) branch4580 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `195160031225604996096799375`. -/
def branch4582 : Tr ℤ :=
  (Tr.node (195160031225604996096799375) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4583 : Tr ℤ :=
  (Tr.node (0) (Tr.node (913742690058479532163742690) (Tr.node (-434027777777777777777777777)
    .nil .nil) (Tr.node (0) (Tr.node (-366300366300366300366300366) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-628140703517587939698492462) (Tr.node (269396551724137931034482758) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (337837837837837837837837837) .nil .nil) (Tr.node (0) branch4582
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-157828282828282828282828282`. -/
def branch4584 : Tr ℤ :=
  (Tr.node (-157828282828282828282828282) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4585 : Tr ℤ :=
  (Tr.node (0) (Tr.node (911458333333333333333333334) (Tr.node (595238095238095238095238095) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-578703703703703703703703703) (Tr.node
    (293427230046948356807511737) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-478468899521531100478468899) .nil .nil) (Tr.node (0) branch4584 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-232666356444858073522568636`. -/
def branch4586 : Tr ℤ :=
  (Tr.node (-232666356444858073522568636) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4587 : Tr ℤ :=
  (Tr.node (0) (Tr.node (759548611111111111111111112) (Tr.node (0) (Tr.node
    (219876868953386103781882145) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (410509031198686371100164203) .nil .nil) (Tr.node (0) branch4586 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1116071428571428571428571431`. -/
def branch4588 : Tr ℤ :=
  (Tr.node (1116071428571428571428571431) (Tr.node (0) (Tr.node (445632798573975044563279857)
    (Tr.node (-202922077922077922077922077) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (277777777777777777777777777) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-420521446593776282590412111) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `219298245614035087719298245`. -/
def branch4589 : Tr ℤ :=
  (Tr.node (219298245614035087719298245) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4590 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-621118012422360248447204968) (Tr.node
    (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-379650721336370539104024297) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-683060109289617486338797814) (Tr.node (-243664717348927875243664717) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) (Tr.node (0) branch4589
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1341540404040404040404040404`. -/
def branch4591 : Tr ℤ :=
  (Tr.node (1341540404040404040404040404) (Tr.node (686813186813186813186813187) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-338524035206499661475964793) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (487012987012987012987012987) .nil .nil) (Tr.node (0) (Tr.node (-409500409500409500409500409)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4592 : Tr ℤ :=
  (Tr.node (0) (Tr.node (810185185185185185185185185) (Tr.node (520833333333333333333333333) .nil
    .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (0) (Tr.node (-311526479750778816199376947) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4528 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `202757502027575020275750202`. -/
def branch4593 : Tr ℤ :=
  (Tr.node (202757502027575020275750202) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4594 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-878033205619412515964240104) (Tr.node (-400641025641025641025641025)
    (Tr.node (-278241513633834168057874234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (339673913043478260869565217) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-725338491295938104448742746) (Tr.node (-223214285714285714285714285) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4593 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4595 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2653596690745187665178072211) (Tr.node (-3162066407337788916736285162)
    (Tr.node (-1237959571292904626237959572) branch4378 branch4246) (Tr.node (0) branch4579
    branch4581)) (Tr.node (0) (Tr.node (0) branch4380 branch4583) (Tr.node (0) branch4381
    branch4585))) (Tr.node (0) (Tr.node (-2057833636781005202057833638) (Tr.node
    (1647117180205415499533146595) branch4125 branch4587) (Tr.node (0) branch4588 branch4590))
    (Tr.node (0) (Tr.node (-1193351736829997699562916958) branch4591 branch4592) (Tr.node (0)
    branch4249 branch4594))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4596 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-850340136054421768707482993) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (468750000000000000000000000) (Tr.node (-205592105263157894736842105) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-413564929693961952026468155) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-168010752688172043010752688`. -/
def branch4597 : Tr ℤ :=
  (Tr.node (-168010752688172043010752688) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4598 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (566893424036281179138321995) (Tr.node
    (-270416441319632233639805300) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (657894736842105263157894736) .nil .nil) (Tr.node (0) (Tr.node (-462534690101757631822386679)
    .nil .nil) (Tr.node (0) branch4597 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-233972859148338792700046794`. -/
def branch4599 : Tr ℤ :=
  (Tr.node (-233972859148338792700046794) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4600 : Tr ℤ :=
  (Tr.node (0) (Tr.node (771604938271604938271604939) (Tr.node (437062937062937062937062937)
    (Tr.node (-265816055289739500265816055) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-623960066555740432612312812) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch4599 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `200803212851405622489959839`. -/
def branch4601 : Tr ℤ :=
  (Tr.node (200803212851405622489959839) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4602 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-819830246913580246913580248) (Tr.node (524109014675052410901467505)
    (Tr.node (-179597701149425287356321839) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-383141762452107279693486590) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (657894736842105263157894737) (Tr.node (-320307495195387572069186418) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4601 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1109467455621301775147928995`. -/
def branch4603 : Tr ℤ :=
  (Tr.node (-1109467455621301775147928995) (Tr.node (733568075117370892018779343) (Tr.node
    (-533617929562433297758804695) (Tr.node (191131498470948012232415902) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-550660792951541850220264317) (Tr.node (256147540983606557377049180) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-239348970799425562470081378`. -/
def branch4604 : Tr ℤ :=
  (Tr.node (-239348970799425562470081378) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4605 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604940) (Tr.node (0) (Tr.node
    (227066303360581289736603088) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (357142857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (237642585551330798479087452) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-469483568075117370892018779) .nil .nil) (Tr.node (0) branch4604
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-235737859500235737859500235`. -/
def branch4606 : Tr ℤ :=
  (Tr.node (-235737859500235737859500235) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4607 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (307503075030750307503075030) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (558035714285714285714285715) (Tr.node (-310752019888129272840273461) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch4606
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3612226021667655289347038585`. -/
def branch4608 : Tr ℤ :=
  (Tr.node (-3612226021667655289347038585) (Tr.node (0) (Tr.node (-1579240498908088935789766817)
    (Tr.node (-1197035287944378853469762564) branch4385 branch4251) (Tr.node (0) branch4596
    branch4598)) (Tr.node (0) (Tr.node (1693121693121693121693121695) branch4387 branch4600)
    (Tr.node (0) branch4388 branch4602))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1554232804232804232804232806) branch4390 branch4254) (Tr.node (0) branch4603 branch4605))
    (Tr.node (0) (Tr.node (1968143738977072310405643743) branch4392 branch4607) (Tr.node (0)
    branch4257 branch4139))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `208333333333333333333333333`. -/
def branch4609 : Tr ℤ :=
  (Tr.node (208333333333333333333333333) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4610 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (578703703703703703703703703)
    .nil .nil) (Tr.node (0) (Tr.node (-376222723852520692249811888) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (625000000000000000000000000) (Tr.node (-315457413249211356466876971) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (248015873015873015873015873) .nil .nil) (Tr.node (0) branch4609
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-242130750605326876513317191`. -/
def branch4611 : Tr ℤ :=
  (Tr.node (-242130750605326876513317191) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4612 : Tr ℤ :=
  (Tr.node (0) (Tr.node (946969696969696969696969698) (Tr.node (477099236641221374045801526)
    (Tr.node (-276395798783858485351022664) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-385505011565150346954510408) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (616776315789473684210526316) .nil .nil) (Tr.node (0) (Tr.node (-480307396733909702209414024)
    .nil .nil) (Tr.node (0) branch4611 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-233100233100233100233100233`. -/
def branch4613 : Tr ℤ :=
  (Tr.node (-233100233100233100233100233) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4614 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555555) (Tr.node (-446428571428571428571428571)
    (Tr.node (198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-363108206245461147421931735) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-615763546798029556650246306) (Tr.node (254841997961264016309887869) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4613 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1281415343915343915343915345`. -/
def branch4615 : Tr ℤ :=
  (Tr.node (1281415343915343915343915345) (Tr.node (0) (Tr.node (403225806451612903225806451)
    (Tr.node (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (462962962962962962962962963) .nil .nil) (Tr.node (0) (Tr.node (400641025641025641025641025)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-168918918918918918918918918`. -/
def branch4616 : Tr ℤ :=
  (Tr.node (-168918918918918918918918918) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4617 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-792964244521337946943483276) (Tr.node (-624219725343320848938826466)
    (Tr.node (264550264550264550264550264) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node (0)
    (Tr.node (-318674314850223072020395156) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-473036896877956480605487228) .nil .nil) (Tr.node (0) branch4616 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch4618 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-744047619047619047619047619) (Tr.node
    (487329434697855750487329434) .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-531914893617021276595744681) (Tr.node
    (-289184499710815500289184499) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (307881773399014778325123152) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4619 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4397189040576650820238917625) (Tr.node (-1544426155059882234962793505)
    (Tr.node (0) branch4394 branch4259) (Tr.node (0) branch4395 branch4610)) (Tr.node (0)
    (Tr.node (1899388227513227513227513230) branch4396 branch4261) (Tr.node (0) branch4397
    branch4612))) (Tr.node (0) (Tr.node (3134919006503208944796785369) (Tr.node
    (-1396559482899689085256095567) branch4398 branch4614) (Tr.node (0) branch4615 branch4617))
    (Tr.node (0) (Tr.node (1941851551226551226551226555) branch4618 branch4265) (Tr.node (0)
    branch4266 branch4402))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `3207098929955723371345581911`. -/
def branch4620 : Tr ℤ :=
  (Tr.node (3207098929955723371345581911) (Tr.node (-8123495414741977239364467377) (Tr.node
    (-5821308363633653079889216415) (Tr.node (6048201513313046044632132716) branch4419
    branch4431) (Tr.node (0) branch4447 branch4460)) (Tr.node (0) (Tr.node
    (-4319734309522899714028300492) branch4476 branch4487) (Tr.node (0) branch4499 branch4512)))
    (Tr.node (0) (Tr.node (-6362339572754485594511799151) (Tr.node
    (-4867866950186776036485263231) branch4523 branch4534) (Tr.node (0) branch4549 branch4562))
    (Tr.node (0) (Tr.node (0) branch4578 branch4595) (Tr.node (0) branch4608 branch4619))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `217391304347826086956521739`. -/
def branch4621 : Tr ℤ :=
  (Tr.node (217391304347826086956521739) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4622 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444445) (Tr.node (0) (Tr.node
    (238095238095238095238095238) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (295508274231678486997635933) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-585937500000000000000000000) (Tr.node (225225225225225225225225225) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4621 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `167336010709504685408299866`. -/
def branch4623 : Tr ℤ :=
  (Tr.node (167336010709504685408299866) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-976562500000000000000000002`. -/
def branch4624 : Tr ℤ :=
  (Tr.node (-976562500000000000000000002) (Tr.node (694444444444444444444444444) (Tr.node
    (490196078431372549019607843) (Tr.node (-252016129032258064516129032) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-459558823529411764705882352) (Tr.node (240847784200385356454720616)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0)
    branch4623 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1180555555555555555555555556`. -/
def branch4625 : Tr ℤ :=
  (Tr.node (1180555555555555555555555556) (Tr.node (679347826086956521739130435) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-509510869565217391304347826) .nil .nil) (Tr.node (0) (Tr.node (333333333333333333333333333)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `188536953242835595776772247`. -/
def branch4626 : Tr ℤ :=
  (Tr.node (188536953242835595776772247) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1074735449735449735449735451`. -/
def branch4627 : Tr ℤ :=
  (Tr.node (1074735449735449735449735451) (Tr.node (749400479616306954436450840) (Tr.node
    (-385802469135802469135802469) (Tr.node (192012288786482334869431643) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-294811320754716981132075471) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4626 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4628 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-568181818181818181818181818) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (568181818181818181818181818) (Tr.node (252525252525252525252525252) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (329815303430079155672823218) .nil .nil) (Tr.node (0) branch4497
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-224820143884892086330935251`. -/
def branch4629 : Tr ℤ :=
  (Tr.node (-224820143884892086330935251) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4630 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-675154320987654320987654322) (Tr.node (-365497076023391812865497076)
    (Tr.node (211505922165820642978003384) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-190548780487804878048780487) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-416666666666666666666666666) .nil .nil) (Tr.node (0) branch4629 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1240079365079365079365079365`. -/
def branch4631 : Tr ℤ :=
  (Tr.node (1240079365079365079365079365) (Tr.node (0) (Tr.node (-512295081967213114754098360)
    (Tr.node (-177556818181818181818181818) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (262054507337526205450733752) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (304136253041362530413625304) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1399518140589569160997732426`. -/
def branch4632 : Tr ℤ :=
  (Tr.node (1399518140589569160997732426) (Tr.node (675154320987654320987654322) (Tr.node
    (-548245614035087719298245614) .nil .nil) (Tr.node (0) (Tr.node
    (-241312741312741312741312741) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (-297619047619047619047619047) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3251231856133780652480876353`. -/
def branch4633 : Tr ℤ :=
  (Tr.node (-3251231856133780652480876353) (Tr.node (0) (Tr.node (-1612103174603174603174603176)
    (Tr.node (-1667217813051146384479717814) branch4010 branch4622) (Tr.node (0) branch4624
    branch4407)) (Tr.node (0) (Tr.node (-1194093088624338624338624342) branch4625 branch4409)
    (Tr.node (0) branch4627 branch4412))) (Tr.node (0) (Tr.node (2372392471076681602997392475)
    (Tr.node (-1070011337868480725623582768) branch4272 branch4628) (Tr.node (0) branch4630
    branch4414)) (Tr.node (0) (Tr.node (1881246325690770135214579662) branch4631 branch4416)
    (Tr.node (0) branch4632 branch4418))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-224014336917562724014336917`. -/
def branch4634 : Tr ℤ :=
  (Tr.node (-224014336917562724014336917) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1019021739130434782608695655`. -/
def branch4635 : Tr ℤ :=
  (Tr.node (-1019021739130434782608695655) (Tr.node (708616780045351473922902495) (Tr.node
    (478927203065134099616858237) .nil .nil) (Tr.node (0) (Tr.node (-341530054644808743169398907)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (496031746031746031746031746) (Tr.node
    (274725274725274725274725274) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (217013888888888888888888888) .nil .nil) (Tr.node (0) branch4634 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1356792717086834733893557425`. -/
def branch4636 : Tr ℤ :=
  (Tr.node (1356792717086834733893557425) (Tr.node (762195121951219512195121951) (Tr.node
    (407166123778501628664495114) .nil .nil) (Tr.node (0) (Tr.node (304878048780487804878048780)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-564759036144578313253012048) .nil .nil) (Tr.node
    (0) (Tr.node (-425170068027210884353741496) .nil .nil) (Tr.node (0) branch4478 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-987787356321839080459770115`. -/
def branch4637 : Tr ℤ :=
  (Tr.node (-987787356321839080459770115) (Tr.node (0) (Tr.node (-500000000000000000000000000)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-504032258064516129032258064) (Tr.node (-204248366013071895424836601) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `215146299483648881239242685`. -/
def branch4638 : Tr ℤ :=
  (Tr.node (215146299483648881239242685) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4639 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-810185185185185185185185185) (Tr.node (-372023809523809523809523809)
    (Tr.node (248015873015873015873015873) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-361271676300578034682080924) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-608766233766233766233766234) (Tr.node (228519195612431444241316270) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-330687830687830687830687830) .nil .nil) (Tr.node (0) branch4638
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-147405660377358490566037735`. -/
def branch4640 : Tr ℤ :=
  (Tr.node (-147405660377358490566037735) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1152544351073762838468720824`. -/
def branch4641 : Tr ℤ :=
  (Tr.node (1152544351073762838468720824) (Tr.node (0) (Tr.node (-534188034188034188034188034)
    (Tr.node (-255102040816326530612244897) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-214776632302405498281786941) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-293427230046948356807511737) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-419463087248322147651006711) .nil .nil) (Tr.node (0) branch4640 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-173611111111111111111111111`. -/
def branch4642 : Tr ℤ :=
  (Tr.node (-173611111111111111111111111) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1171875000000000000000000001`. -/
def branch4643 : Tr ℤ :=
  (Tr.node (-1171875000000000000000000001) (Tr.node (-822368421052631578947368421) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (308641975308641975308641975) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-526685393258426966292134832) (Tr.node (-198412698412698412698412698) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-408496732026143790849673202) .nil .nil) (Tr.node (0) branch4642
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `209380234505862646566164154`. -/
def branch4644 : Tr ℤ :=
  (Tr.node (209380234505862646566164154) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1269257703081232492997198882`. -/
def branch4645 : Tr ℤ :=
  (Tr.node (-1269257703081232492997198882) (Tr.node (0) (Tr.node (510204081632653061224489795)
    (Tr.node (-161498708010335917312661498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-411184210526315789473684211) (Tr.node (-299043062200956937799043062) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) (Tr.node (0) branch4644
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4646 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2877047048995261111177087074) (Tr.node (2385521094402673350041771095)
    (Tr.node (-1207010582010582010582010584) branch4277 branch4158) (Tr.node (0) branch4635
    branch4422)) (Tr.node (0) (Tr.node (0) branch4279 branch4424) (Tr.node (0) branch4636
    branch4426))) (Tr.node (0) (Tr.node (-1747246114022429811903496117) (Tr.node (0) branch4637
    branch4639) (Tr.node (0) branch4641 branch4427)) (Tr.node (0) (Tr.node
    (1901455026455026455026455028) branch4643 branch4161) (Tr.node (0) branch4645 branch4430))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4647 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-723379629629629629629629630) (Tr.node (-560538116591928251121076233)
    (Tr.node (195618153364632237871674491) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (310945273631840796019900497) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (558035714285714285714285715) (Tr.node (-301204819277108433734939759) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4458 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4648 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-656906906906906906906906908) (Tr.node (0) (Tr.node
    (243664717348927875243664717) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (283446712018140589569160997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-535714285714285714285714286) .nil .nil) (Tr.node (0) (Tr.node
    (-412541254125412541254125412) .nil .nil) (Tr.node (0) branch4438 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4649 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-725210970464135021097046414) (Tr.node (502008032128514056224899598)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (-313283208020050125313283208) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (420875420875420875420875420) .nil .nil) (Tr.node (0) branch4433 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1041666666666666666666666667`. -/
def branch4650 : Tr ℤ :=
  (Tr.node (-1041666666666666666666666667) (Tr.node (786163522012578616352201257) .nil (Tr.node
    (0) (Tr.node (-333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-390625000000000000000000000) (Tr.node (-284738041002277904328018223) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301204819277108433734939759) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-156641604010025062656641604`. -/
def branch4651 : Tr ℤ :=
  (Tr.node (-156641604010025062656641604) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-972985347985347985347985350`. -/
def branch4652 : Tr ℤ :=
  (Tr.node (-972985347985347985347985350) (Tr.node (-707928802588996763754045308) (Tr.node
    (-541125541125541125541125541) (Tr.node (-198412698412698412698412698) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node (277777777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (369822485207100591715976331) .nil .nil) (Tr.node (0)
    branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1120780590717299578059071730`. -/
def branch4653 : Tr ℤ :=
  (Tr.node (1120780590717299578059071730) (Tr.node (-762195121951219512195121951) (Tr.node (0)
    (Tr.node (205254515599343185550082101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (288018433179723502304147465) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-372023809523809523809523810) (Tr.node (211505922165820642978003384) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `214776632302405498281786941`. -/
def branch4654 : Tr ℤ :=
  (Tr.node (214776632302405498281786941) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4655 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-531914893617021276595744680) (Tr.node
    (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-344352617079889807162534435) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-548245614035087719298245614) (Tr.node (243664717348927875243664717) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (313283208020050125313283208) .nil .nil) (Tr.node (0) branch4654
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2780279775288214284643688315`. -/
def branch4656 : Tr ℤ :=
  (Tr.node (-2780279775288214284643688315) (Tr.node (3167640970641167607333813494) (Tr.node
    (2142400271512113617376775273) (Tr.node (1289682539682539682539682541) branch4287 branch4647)
    (Tr.node (0) branch4648 branch4649)) (Tr.node (0) (Tr.node (1638504864311315924219150029)
    branch4650 branch4436) (Tr.node (0) branch4652 branch4439))) (Tr.node (0) (Tr.node
    (2518721836156046682362471842) (Tr.node (1381373256373256373256373259) branch4653 branch4167)
    (Tr.node (0) branch4655 branch4442)) (Tr.node (0) (Tr.node (-1289029866332497911445279867)
    branch4292 branch4444) (Tr.node (0) branch4293 branch4446))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-231053604436229205175600739`. -/
def branch4657 : Tr ℤ :=
  (Tr.node (-231053604436229205175600739) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4658 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-784050179211469534050179212) (Tr.node (-390625000000000000000000000)
    (Tr.node (-189393939393939393939393939) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-358166189111747851002865329) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (420875420875420875420875420)
    .nil .nil) (Tr.node (0) branch4657 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1041666666666666666666666668`. -/
def branch4659 : Tr ℤ :=
  (Tr.node (-1041666666666666666666666668) (Tr.node (612745098039215686274509805) (Tr.node
    (438596491228070175438596491) (Tr.node (-253549695740365111561866125) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-223214285714285714285714285) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (541125541125541125541125541) (Tr.node (281531531531531531531531531) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4660 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-868055555555555555555555556) (Tr.node (555555555555555555555555555)
    (Tr.node (203252032520325203252032520) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-375375375375375375375375375) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) .nil (Tr.node
    (0) branch4448 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4661 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-578703703703703703703703704) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (316455696202531645569620253) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-517955801104972375690607735) (Tr.node (-178062678062678062678062678) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (353107344632768361581920903) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-227686703096539162112932604`. -/
def branch4662 : Tr ℤ :=
  (Tr.node (-227686703096539162112932604) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1306216931216931216931216932`. -/
def branch4663 : Tr ℤ :=
  (Tr.node (1306216931216931216931216932) (Tr.node (771604938271604938271604938) (Tr.node
    (-545851528384279475982532751) .nil .nil) (Tr.node (0) (Tr.node (291375291375291375291375291)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-568181818181818181818181818) (Tr.node
    (-234962406015037593984962406) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4662 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-226039783001808318264014466`. -/
def branch4664 : Tr ℤ :=
  (Tr.node (-226039783001808318264014466) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1258116883116883116883116884`. -/
def branch4665 : Tr ℤ :=
  (Tr.node (1258116883116883116883116884) (Tr.node (-694444444444444444444444445) (Tr.node (0)
    (Tr.node (-255623721881390593047034764) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-346260387811634349030470914) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (483247422680412371134020618) (Tr.node (-200320512820512820512820512) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4664 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `194704049844236760124610591`. -/
def branch4666 : Tr ℤ :=
  (Tr.node (194704049844236760124610591) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `868055555555555555555555557`. -/
def branch4667 : Tr ℤ :=
  (Tr.node (868055555555555555555555557) (Tr.node (-710227272727272727272727272) (Tr.node
    (496031746031746031746031746) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (440140845070422535211267606) (Tr.node
    (-288683602771362586605080831) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4666
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `171939477303988995873452544`. -/
def branch4668 : Tr ℤ :=
  (Tr.node (171939477303988995873452544) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1097282347282347282347282349`. -/
def branch4669 : Tr ℤ :=
  (Tr.node (-1097282347282347282347282349) (Tr.node (0) (Tr.node (484496124031007751937984496)
    (Tr.node (-259875259875259875259875259) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (265392781316348195329087048) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-231481481481481481481481481) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-432525951557093425605536332) .nil .nil) (Tr.node (0) branch4668 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4670 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3633939103940984149773947534) (Tr.node (-1455324646114119798330324650)
    (Tr.node (-1709242724867724867724867727) branch4295 branch4658) (Tr.node (0) branch4659
    branch4660)) (Tr.node (0) (Tr.node (-1364677815570672713529856388) branch4661 branch3892)
    (Tr.node (0) branch4663 branch4451))) (Tr.node (0) (Tr.node (-1659499863848100029952510620)
    (Tr.node (-1354662698412698412698412700) branch4299 branch4453) (Tr.node (0) branch4665
    branch4301)) (Tr.node (0) (Tr.node (0) branch4667 branch4457) (Tr.node (0) branch4669
    branch4459))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4671 : Tr ℤ :=
  (Tr.node (0) (Tr.node (813802083333333333333333334) (Tr.node (-390625000000000000000000000)
    (Tr.node (246548323471400394477317554) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-372578241430700447093889716) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (616776315789473684210526316) .nil .nil) (Tr.node (0) (Tr.node (425170068027210884353741496)
    .nil .nil) (Tr.node (0) branch4462 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `207296849087893864013266998`. -/
def branch4672 : Tr ℤ :=
  (Tr.node (207296849087893864013266998) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4673 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-704508856682769726247987117) (Tr.node (404530744336569579288025889)
    (Tr.node (224014336917562724014336917) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (515109890109890109890109890) (Tr.node (221238938053097345132743362) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) (Tr.node (0) branch4672
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4674 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-651041666666666666666666666) (Tr.node (-497017892644135188866799204)
    .nil .nil) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (-500000000000000000000000000) (Tr.node (-281848928974069898534385569) .nil .nil)
    .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `192901234567901234567901234`. -/
def branch4675 : Tr ℤ :=
  (Tr.node (192901234567901234567901234) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4676 : Tr ℤ :=
  (Tr.node (0) (Tr.node (736531986531986531986531987) (Tr.node (0) (Tr.node
    (-262881177707676130389064143) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (314070351758793969849246231) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (548245614035087719298245614) (Tr.node (227686703096539162112932604) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-440917107583774250440917107) .nil .nil) (Tr.node (0) branch4675
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `168690958164642375168690958`. -/
def branch4677 : Tr ℤ :=
  (Tr.node (168690958164642375168690958) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1077586206896551724137931036`. -/
def branch4678 : Tr ℤ :=
  (Tr.node (-1077586206896551724137931036) (Tr.node (-678294573643410852713178295) (Tr.node
    (462962962962962962962962962) (Tr.node (-254323499491353001017293997) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (545851528384279475982532751) (Tr.node (270562770562770562770562770)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (347222222222222222222222222) .nil .nil) (Tr.node (0)
    branch4677 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1283212560386473429951690822`. -/
def branch4679 : Tr ℤ :=
  (Tr.node (1283212560386473429951690822) (Tr.node (744047619047619047619047619) (Tr.node
    (-347222222222222222222222222) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-336473755047106325706594885) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-372023809523809523809523810) .nil .nil) (Tr.node (0) (Tr.node
    (-406504065040650406504065040) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1215627095908786049631120055`. -/
def branch4680 : Tr ℤ :=
  (Tr.node (-1215627095908786049631120055) (Tr.node (-771604938271604938271604938) (Tr.node
    (514403292181069958847736625) (Tr.node (193798449612403100775193798) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-351617440225035161744022503) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-573394495412844036697247706) (Tr.node (-224014336917562724014336917) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4589 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4681 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-1939396677996914356313803704) (Tr.node (2158328609221466364323507183)
    (Tr.node (-1149533887629125724363819604) branch4304 branch4178) (Tr.node (0) branch4461
    branch4671)) (Tr.node (0) (Tr.node (1704420194003527336860670195) branch4306 branch4465)
    (Tr.node (0) branch4673 branch4468))) (Tr.node (0) (Tr.node (2294718974112771105252308262)
    (Tr.node (1513567138567138567138567141) branch4674 branch4676) (Tr.node (0) branch4678
    branch4470)) (Tr.node (0) (Tr.node (1671523644179894179894179898) branch4679 branch4472)
    (Tr.node (0) branch4680 branch4475))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `224014336917562724014336917`. -/
def branch4682 : Tr ℤ :=
  (Tr.node (224014336917562724014336917) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4683 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-434027777777777777777777777) (Tr.node
    (-183823529411764705882352941) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-270562770562770562770562770) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-595238095238095238095238095) (Tr.node (-302297460701330108827085852) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (328083989501312335958005249) .nil .nil) (Tr.node (0) branch4682
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4684 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-739247311827956989247311829) (Tr.node (578703703703703703703703703)
    (Tr.node (-270855904658721560130010834) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-244140625000000000000000000) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-595238095238095238095238095) .nil .nil) (Tr.node (0) (Tr.node (385802469135802469135802469)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1176075268817204301075268818`. -/
def branch4685 : Tr ℤ :=
  (Tr.node (1176075268817204301075268818) (Tr.node (796178343949044585987261146) (Tr.node
    (469924812030075187969924812) (Tr.node (-162760416666666666666666666) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (320512820512820512820512820) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-516528925619834710743801653) (Tr.node (-285714285714285714285714285) .nil .nil) .nil)
    .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-141723356009070294784580498`. -/
def branch4686 : Tr ℤ :=
  (Tr.node (-141723356009070294784580498) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1240079365079365079365079365`. -/
def branch4687 : Tr ℤ :=
  (Tr.node (1240079365079365079365079365) (Tr.node (-718390804597701149425287357) (Tr.node
    (452898550724637681159420289) (Tr.node (235404896421845574387947269) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (262054507337526205450733752) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-296559905100830367734282325) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-425894378194207836456558773) .nil .nil) (Tr.node (0) branch4686 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4688 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-771604938271604938271604939) (Tr.node (260416666666666666666666666)
    (Tr.node (228937728937728937728937728) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-331125827814569536423841059) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-505390835579514824797843666) (Tr.node (-192901234567901234567901234) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-914371772805507745266781413`. -/
def branch4689 : Tr ℤ :=
  (Tr.node (-914371772805507745266781413) (Tr.node (738770685579196217494089835) (Tr.node
    (-535331905781584582441113490) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (459558823529411764705882353) (Tr.node (283446712018140589569160997) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-288018433179723502304147465) .nil .nil) (Tr.node (0) branch4435
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1128472222222222222222222223`. -/
def branch4690 : Tr ℤ :=
  (Tr.node (1128472222222222222222222223) (Tr.node (-825991189427312775330396476) (Tr.node
    (-517598343685300207039337474) (Tr.node (239463601532567049808429118) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-210437710437710437710437710) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-473484848484848484848484848) (Tr.node (-288350634371395617070357554) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (357142857142857142857142857) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229147571035747021081576535`. -/
def branch4691 : Tr ℤ :=
  (Tr.node (-229147571035747021081576535) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1537698412698412698412698414`. -/
def branch4692 : Tr ℤ :=
  (Tr.node (1537698412698412698412698414) (Tr.node (694444444444444444444444445) (Tr.node
    (415282392026578073089700996) (Tr.node (-259605399792315680166147455) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-580495356037151702786377709) .nil .nil) (Tr.node (0) (Tr.node (359195402298850574712643678)
    .nil .nil) (Tr.node (0) branch4691 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4693 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2508382043841972720145381405) (Tr.node (-1611861443732788762028528114)
    (Tr.node (1266258818342151675485008821) branch4055 branch4683) (Tr.node (0) branch4477
    branch4684)) (Tr.node (0) (Tr.node (0) branch4685 branch4479) (Tr.node (0) branch4687
    branch4481))) (Tr.node (0) (Tr.node (0) (Tr.node (1519510582010582010582010584) branch4688
    branch4483) (Tr.node (0) branch4689 branch4486)) (Tr.node (0) (Tr.node
    (-1176303854875283446712018144) branch4690 branch4191) (Tr.node (0) branch4692 branch4061))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-230414746543778801843317972`. -/
def branch4694 : Tr ℤ :=
  (Tr.node (-230414746543778801843317972) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4695 : Tr ℤ :=
  (Tr.node (0) (Tr.node (822368421052631578947368421) (Tr.node (420875420875420875420875420)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-356633380884450784593437945) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (515109890109890109890109890) (Tr.node (165343915343915343915343915) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (416666666666666666666666666) .nil .nil) (Tr.node (0) branch4694
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `167785234899328859060402684`. -/
def branch4696 : Tr ℤ :=
  (Tr.node (167785234899328859060402684) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1157407407407407407407407408`. -/
def branch4697 : Tr ℤ :=
  (Tr.node (1157407407407407407407407408) (Tr.node (-659879336349924585218702866) (Tr.node
    (-524109014675052410901467505) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (255623721881390593047034764) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (265392781316348195329087048) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (396825396825396825396825396) .nil .nil) (Tr.node (0) branch4696 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4698 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-737847222222222222222222222) (Tr.node (558035714285714285714285714)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (612745098039215686274509804) (Tr.node
    (-313676286072772898368883312) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-300480769230769230769230769) .nil .nil) (Tr.node (0) branch4488 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1215277777777777777777777777`. -/
def branch4699 : Tr ℤ :=
  (Tr.node (-1215277777777777777777777777) (Tr.node (-791139240506329113924050633) (Tr.node (0)
    (Tr.node (-248756218905472636815920398) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (277777777777777777777777777) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-513698630136986301369863013) (Tr.node (-186011904761904761904761904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (372023809523809523809523809) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-985621521335807050092764380`. -/
def branch4700 : Tr ℤ :=
  (Tr.node (-985621521335807050092764380) (Tr.node (0) (Tr.node (510204081632653061224489795)
    (Tr.node (192604006163328197226502311) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (336021505376344086021505376) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (284090909090909090909090909) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-263713080168776371308016877) .nil .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `225225225225225225225225225`. -/
def branch4701 : Tr ℤ :=
  (Tr.node (225225225225225225225225225) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4702 : Tr ℤ :=
  (Tr.node (0) (Tr.node (860881542699724517906336088) (Tr.node (-572082379862700228832951945)
    (Tr.node (144675925925925925925925925) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (338753387533875338753387533) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-446428571428571428571428572) .nil .nil) (Tr.node (0) .nil (Tr.node (0) branch4701 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `187687687687687687687687687`. -/
def branch4703 : Tr ℤ :=
  (Tr.node (187687687687687687687687687) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1213972431077694235588972431`. -/
def branch4704 : Tr ℤ :=
  (Tr.node (1213972431077694235588972431) (Tr.node (639619883040935672514619883) (Tr.node (0)
    (Tr.node (-254841997961264016309887869) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318877551020408163265306122) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) .nil .nil) (Tr.node (0) (Tr.node (-325520833333333333333333333)
    .nil .nil) (Tr.node (0) branch4703 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `203252032520325203252032520`. -/
def branch4705 : Tr ℤ :=
  (Tr.node (203252032520325203252032520) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `837053571428571428571428573`. -/
def branch4706 : Tr ℤ :=
  (Tr.node (837053571428571428571428573) (Tr.node (-672043010752688172043010752) (Tr.node
    (449640287769784172661870503) .nil .nil) (Tr.node (0) (Tr.node (-337381916329284750337381916)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-525210084033613445378151261) .nil .nil) (Tr.node
    (0) (Tr.node (-284090909090909090909090909) .nil .nil) (Tr.node (0) branch4705 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4707 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-740270727580372250423011844) (Tr.node (-551876379690949227373068432)
    (Tr.node (243664717348927875243664717) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (576036866359447004608294930) (Tr.node (-298685782556750298685782556) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (408496732026143790849673202) .nil .nil) (Tr.node (0) branch4413
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3474976100859934755820966500`. -/
def branch4708 : Tr ℤ :=
  (Tr.node (-3474976100859934755820966500) (Tr.node (3372942998859862492695365523) (Tr.node
    (2386971479624988396918221480) (Tr.node (0) branch4320 branch4695) (Tr.node (0) branch4697
    branch4698)) (Tr.node (0) (Tr.node (-1273699294532627865961199299) branch4699 branch4195)
    (Tr.node (0) branch4700 branch4490))) (Tr.node (0) (Tr.node (-1498700002772684476945128577)
    (Tr.node (-1277983677747828691224917643) branch4325 branch4702) (Tr.node (0) branch4704
    branch4493)) (Tr.node (0) (Tr.node (0) branch4706 branch4496) (Tr.node (0) branch4707
    branch4498))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4709 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-788288288288288288288288289) (Tr.node (541125541125541125541125541)
    (Tr.node (253036437246963562753036437) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (268817204301075268817204301) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-303030303030303030303030303) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0) branch4584
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-224618149146451033243486073`. -/
def branch4710 : Tr ℤ :=
  (Tr.node (-224618149146451033243486073) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1253858024691358024691358026`. -/
def branch4711 : Tr ℤ :=
  (Tr.node (1253858024691358024691358026) (Tr.node (0) (Tr.node (504032258064516129032258064)
    (Tr.node (-175070028011204481792717086) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (277777777777777777777777777) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4710 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1412172011661807580174927115`. -/
def branch4712 : Tr ℤ :=
  (Tr.node (1412172011661807580174927115) (Tr.node (656906906906906906906906908) .nil (Tr.node
    (0) (Tr.node (-350631136044880785413744740) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (-208333333333333333333333333) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-427350427350427350427350427) .nil .nil) (Tr.node (0) branch4478
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-223015165031222123104371097`. -/
def branch4713 : Tr ℤ :=
  (Tr.node (-223015165031222123104371097) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4714 : Tr ℤ :=
  (Tr.node (0) (Tr.node (607638888888888888888888889) (Tr.node (389408099688473520249221183) .nil
    .nil) (Tr.node (0) (Tr.node (296208530805687203791469194) .nil .nil) .nil)) (Tr.node (0)
    (Tr.node (496031746031746031746031746) (Tr.node (216637781629116117850953206) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (341530054644808743169398907) .nil .nil) (Tr.node (0) branch4713
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-175070028011204481792717086`. -/
def branch4715 : Tr ℤ :=
  (Tr.node (-175070028011204481792717086) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1364087301587301587301587301`. -/
def branch4716 : Tr ℤ :=
  (Tr.node (1364087301587301587301587301) (Tr.node (807493540051679586563307494) (Tr.node
    (462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (-354609929078014184397163120)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-584112149532710280373831776) (Tr.node
    (-300120048019207683073229291) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (324675324675324675324675324) .nil .nil) (Tr.node (0) branch4715 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4717 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4175488594438156436130498427) (Tr.node (0) (Tr.node
    (-1051239209133945976051239210) branch3657 branch4709) (Tr.node (0) branch4711 branch4502))
    (Tr.node (0) (Tr.node (-1397962640340689121176926057) branch4330 branch4504) (Tr.node (0)
    branch4712 branch4205))) (Tr.node (0) (Tr.node (-1932187530909192748801257743) (Tr.node
    (-1917989417989417989417989420) branch4332 branch4506) (Tr.node (0) branch4507 branch4508))
    (Tr.node (0) (Tr.node (-1405423280423280423280423284) branch4714 branch4511) (Tr.node (0)
    branch4716 branch4336))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229885057471264367816091954`. -/
def branch4718 : Tr ℤ :=
  (Tr.node (-229885057471264367816091954) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4719 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-558659217877094972067039106) (Tr.node
    (195312500000000000000000000) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (340136054421768707482993197) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-586854460093896713615023474) .nil .nil) (Tr.node (0) (Tr.node
    (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch4718 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1220703125000000000000000001`. -/
def branch4720 : Tr ℤ :=
  (Tr.node (1220703125000000000000000001) (Tr.node (607638888888888888888888889) (Tr.node (0)
    (Tr.node (-192012288786482334869431643) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (319284802043422733077905491) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (443262411347517730496453901) (Tr.node (217013888888888888888888888) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (359195402298850574712643678) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1157407407407407407407407408`. -/
def branch4721 : Tr ℤ :=
  (Tr.node (1157407407407407407407407408) (Tr.node (-694444444444444444444444444) (Tr.node
    (440140845070422535211267605) (Tr.node (-173611111111111111111111111) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (276854928017718715393133997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (469924812030075187969924812) (Tr.node (-284252416145537237066515065) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `169836956521739130434782608`. -/
def branch4722 : Tr ℤ :=
  (Tr.node (169836956521739130434782608) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-954627133872416891284815816`. -/
def branch4723 : Tr ℤ :=
  (Tr.node (-954627133872416891284815816) (Tr.node (-702811244979919678714859438) (Tr.node
    (505050505050505050505050505) (Tr.node (248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-226449275362318840579710144) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-294985250737463126843657817) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-315656565656565656565656565) .nil .nil) (Tr.node (0) branch4722 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `173611111111111111111111111`. -/
def branch4724 : Tr ℤ :=
  (Tr.node (173611111111111111111111111) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4725 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-794732061762034514078110808) (Tr.node (496031746031746031746031746)
    (Tr.node (218722659667541557305336832) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (292397660818713450292397660) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-440528634361233480176211453) .nil .nil) (Tr.node (0) branch4724
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1071428571428571428571428572`. -/
def branch4726 : Tr ℤ :=
  (Tr.node (-1071428571428571428571428572) (Tr.node (-620039682539682539682539683) (Tr.node
    (-396825396825396825396825396) .nil .nil) (Tr.node (0) (Tr.node
    (-343642611683848797250859106) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-545851528384279475982532751) (Tr.node (267094017094017094017094017) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-289351851851851851851851851) .nil .nil) (Tr.node (0) branch4413
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `211327134404057480980557903`. -/
def branch4727 : Tr ℤ :=
  (Tr.node (211327134404057480980557903) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1500496031746031746031746033`. -/
def branch4728 : Tr ℤ :=
  (Tr.node (-1500496031746031746031746033) (Tr.node (-730994152046783625730994152) (Tr.node
    (411184210526315789473684210) (Tr.node (250250250250250250250250250) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (292397660818713450292397660) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-434027777777777777777777778) .nil .nil) (Tr.node (0) (Tr.node
    (-428449014567266495287060839) .nil .nil) (Tr.node (0) branch4727 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3066969437965701311964006905`. -/
def branch4729 : Tr ℤ :=
  (Tr.node (-3066969437965701311964006905) (Tr.node (-1868163972116334045825706668) (Tr.node (0)
    (Tr.node (1295194003527336860670194005) branch4338 branch4719) (Tr.node (0) branch4720
    branch4211)) (Tr.node (0) (Tr.node (0) branch4721 branch4515) (Tr.node (0) branch4723
    branch4518))) (Tr.node (0) (Tr.node (2345025679729627098048150684) (Tr.node
    (1455026455026455026455026456) branch4343 branch4725) (Tr.node (0) branch4726 branch4520))
    (Tr.node (0) (Tr.node (-1451049829214386176411492870) branch4344 branch4522) (Tr.node (0)
    branch4728 branch4216))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `201612903225806451612903225`. -/
def branch4730 : Tr ℤ :=
  (Tr.node (201612903225806451612903225) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4731 : Tr ℤ :=
  (Tr.node (0) (Tr.node (675154320987654320987654322) (Tr.node (0) (Tr.node
    (-261643118785975928833071690) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-357398141529664045746962115) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (546647230320699708454810496) (Tr.node (226449275362318840579710144) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (363901018922852983988355167) .nil .nil) (Tr.node (0) branch4730
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `168010752688172043010752688`. -/
def branch4732 : Tr ℤ :=
  (Tr.node (168010752688172043010752688) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1219969969969969969969969971`. -/
def branch4733 : Tr ℤ :=
  (Tr.node (1219969969969969969969969971) (Tr.node (-664388762338648443432042521) (Tr.node
    (-525762355415352260778128286) (Tr.node (231481481481481481481481481) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (538793103448275862068965517) (Tr.node (254065040650406504065040650)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (390625000000000000000000000) .nil .nil) (Tr.node (0)
    branch4732 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1054067460317460317460317461`. -/
def branch4734 : Tr ℤ :=
  (Tr.node (-1054067460317460317460317461) (Tr.node (-796178343949044585987261147) (Tr.node
    (-315656565656565656565656565) (Tr.node (-249128051818634778276033881) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-515818431911966987620357634) .nil .nil) (Tr.node (0) (Tr.node
    (-403551251008878127522195318) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-227376080036380172805820827`. -/
def branch4735 : Tr ℤ :=
  (Tr.node (-227376080036380172805820827) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1217532467532467532467532469`. -/
def branch4736 : Tr ℤ :=
  (Tr.node (1217532467532467532467532469) (Tr.node (765931372549019607843137255) (Tr.node
    (496031746031746031746031746) (Tr.node (137061403508771929824561403) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-349406009783368273934311670) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (-296384113811499703615886188) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4735 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-192901234567901234567901234`. -/
def branch4737 : Tr ℤ :=
  (Tr.node (-192901234567901234567901234) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4738 : Tr ℤ :=
  (Tr.node (0) (Tr.node (868055555555555555555555555) (Tr.node (-574052812858783008036739380)
    .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-609756097560975609756097561) (Tr.node (292397660818713450292397660) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (332446808510638297872340425) .nil .nil) (Tr.node (0) branch4737
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `218531468531468531468531468`. -/
def branch4739 : Tr ℤ :=
  (Tr.node (218531468531468531468531468) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4740 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-347222222222222222222222222) (Tr.node
    (-255232261357835630423685553) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (-182748538011695906432748538) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-419815281276238455079764903) .nil .nil) (Tr.node (0) branch4739
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-222518914107699154428126390`. -/
def branch4741 : Tr ℤ :=
  (Tr.node (-222518914107699154428126390) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-942211055276381909547738694`. -/
def branch4742 : Tr ℤ :=
  (Tr.node (-942211055276381909547738694) (Tr.node (0) (Tr.node (-517063081695966907962771458)
    (Tr.node (188253012048192771084337349) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-338066260987153482082488167) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-288184438040345821325648414) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-254065040650406504065040650) .nil .nil) (Tr.node (0) branch4741 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4743 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-1582554872028556239082554874) (Tr.node
    (1556299603174603174603174605) branch4090 branch4731) (Tr.node (0) branch4733 branch4091))
    (Tr.node (0) (Tr.node (-1317619959861339171683999273) branch4734 branch4525) (Tr.node (0)
    branch4736 branch4527))) (Tr.node (0) (Tr.node (2852161113537210028438098615) (Tr.node
    (1571160871756109851347946588) branch4350 branch4738) (Tr.node (0) branch4740 branch4529))
    (Tr.node (0) (Tr.node (1780030588624338624338624344) branch4742 branch4531) (Tr.node (0)
    branch4353 branch4533))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `172651933701657458563535911`. -/
def branch4744 : Tr ℤ :=
  (Tr.node (172651933701657458563535911) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4745 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-769569041336851363236587512) (Tr.node (517598343685300207039337474)
    (Tr.node (228102189781021897810218978) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (192901234567901234567901234) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (289351851851851851851851851) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-435919790758500435919790758) .nil .nil) (Tr.node (0) branch4744 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `216450216450216450216450216`. -/
def branch4746 : Tr ℤ :=
  (Tr.node (216450216450216450216450216) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1002673796791443850267379680`. -/
def branch4747 : Tr ℤ :=
  (Tr.node (-1002673796791443850267379680) (Tr.node (-694444444444444444444444444) (Tr.node
    (496031746031746031746031746) (Tr.node (189393939393939393939393939) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (-220458553791887125220458553) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4746 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4748 : Tr ℤ :=
  (Tr.node (0) (Tr.node (670077972709551656920077973) (Tr.node (-416666666666666666666666666)
    (Tr.node (-270124257158292814694759589) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-373412994772218073188946975) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (571646341463414634146341464) (Tr.node (234962406015037593984962406) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (384024577572964669738863287) .nil .nil) (Tr.node (0) branch4536
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `188964474678760393046107331`. -/
def branch4749 : Tr ℤ :=
  (Tr.node (188964474678760393046107331) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1330700549450549450549450551`. -/
def branch4750 : Tr ℤ :=
  (Tr.node (1330700549450549450549450551) (Tr.node (-709651257096512570965125710) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (328947368421052631578947368) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (532670454545454545454545454) .nil .nil) (Tr.node (0) (Tr.node (-424088210347752332485156912)
    .nil .nil) (Tr.node (0) branch4749 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1072303921568627450980392158`. -/
def branch4751 : Tr ℤ :=
  (Tr.node (1072303921568627450980392158) (Tr.node (0) (Tr.node (414593698175787728026533996)
    (Tr.node (-161082474226804123711340206) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (305250305250305250305250305) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-502008032128514056224899598) (Tr.node (-282326369282891022021456804) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (297619047619047619047619047) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4752 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-385802469135802469135802469) (Tr.node
    (-263296471827277514481305950) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-605815831987075928917609047) .nil .nil) (Tr.node (0) (Tr.node
    (-347222222222222222222222222) .nil .nil) (Tr.node (0) branch4530 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1007564484126984126984126986`. -/
def branch4753 : Tr ℤ :=
  (Tr.node (1007564484126984126984126986) (Tr.node (-683060109289617486338797814) (Tr.node
    (-532481363152289669861554845) .nil .nil) (Tr.node (0) (Tr.node (258264462809917355371900826)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (372023809523809523809523809) (Tr.node
    (-292911540714704159343878148) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-418410041841004184100418410) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-228623685413808870598994055`. -/
def branch4754 : Tr ℤ :=
  (Tr.node (-228623685413808870598994055) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1241863651935594381637547106`. -/
def branch4755 : Tr ℤ :=
  (Tr.node (-1241863651935594381637547106) (Tr.node (789141414141414141414141414) .nil (Tr.node
    (0) (Tr.node (-352360817477096546863988724) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-576036866359447004608294931) (Tr.node (280583613916947250280583613) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4754 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5258242428738567724974250934`. -/
def branch4756 : Tr ℤ :=
  (Tr.node (5258242428738567724974250934) (Tr.node (-1930139949880953243248925534) (Tr.node (0)
    (Tr.node (0) branch4355 branch4745) (Tr.node (0) branch4747 branch4748)) (Tr.node (0)
    (Tr.node (-1259702598988313274027559745) branch4357 branch4539) (Tr.node (0) branch4750
    branch4359))) (Tr.node (0) (Tr.node (2687431963747753221437431968) (Tr.node
    (1555610670194003527336860673) branch4751 branch4752) (Tr.node (0) branch4753 branch4543))
    (Tr.node (0) (Tr.node (-1306216931216931216931216933) branch4544 branch4546) (Tr.node (0)
    branch4755 branch4548))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `217959895379250217959895379`. -/
def branch4757 : Tr ℤ :=
  (Tr.node (217959895379250217959895379) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333335`. -/
def branch4758 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333335) (Tr.node (607638888888888888888888889) (Tr.node
    (395569620253164556962025316) (Tr.node (221631205673758865248226950) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-342700479780671692940370116) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-542691751085383502170767004) .nil .nil) (Tr.node (0) (Tr.node
    (-313283208020050125313283208) .nil .nil) (Tr.node (0) branch4757 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `130208333333333333333333333`. -/
def branch4759 : Tr ℤ :=
  (Tr.node (130208333333333333333333333) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1174279235503725299643666991`. -/
def branch4760 : Tr ℤ :=
  (Tr.node (-1174279235503725299643666991) (Tr.node (-651041666666666666666666667) (Tr.node
    (520833333333333333333333333) (Tr.node (-257864878803506962351727694) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (568181818181818181818181818) (Tr.node (247279920870425321463897131)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-426985482493595217762596071) .nil .nil) (Tr.node (0)
    branch4759 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1165021929824561403508771930`. -/
def branch4761 : Tr ℤ :=
  (Tr.node (1165021929824561403508771930) (Tr.node (644329896907216494845360825) (Tr.node (0)
    (Tr.node (226449275362318840579710144) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (315656565656565656565656565) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (442216981132075471698113208) .nil .nil) (Tr.node (0) (Tr.node (384024577572964669738863287)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-226142017186793306196291270`. -/
def branch4762 : Tr ℤ :=
  (Tr.node (-226142017186793306196291270) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4763 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-537056928034371643394199785) (Tr.node
    (191717791411042944785276073) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (288350634371395617070357554) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (520833333333333333333333333) (Tr.node (284090909090909090909090909) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) (Tr.node (0) branch4762
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `124007936507936507936507936`. -/
def branch4764 : Tr ℤ :=
  (Tr.node (124007936507936507936507936) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-961538461538461538461538463`. -/
def branch4765 : Tr ℤ :=
  (Tr.node (-961538461538461538461538463) (Tr.node (771604938271604938271604939) (Tr.node (0)
    (Tr.node (241545893719806763285024154) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (254065040650406504065040650) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-288850375505488157134604274) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-410172272354388843314191960) .nil .nil) (Tr.node (0) branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-229463056447911886186324001`. -/
def branch4766 : Tr ℤ :=
  (Tr.node (-229463056447911886186324001) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4767 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-753660637381567614125753661) (Tr.node (416666666666666666666666666)
    (Tr.node (216450216450216450216450216) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-279017857142857142857142857) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (484496124031007751937984496) (Tr.node (-204248366013071895424836601) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-432900432900432900432900432) .nil .nil) (Tr.node (0) branch4766
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4768 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2513573264639054863642598842) (Tr.node (-1483860423488906461042683956)
    (Tr.node (-1042097998619737750172532784) branch4364 branch4231) (Tr.node (0) branch4758
    branch4552)) (Tr.node (0) (Tr.node (-2278990299823633156966490302) branch3965 branch4554)
    (Tr.node (0) branch4760 branch4556))) (Tr.node (0) (Tr.node (2969368614817291953681314181)
    (Tr.node (-1368346160012826679493346163) branch4761 branch4234) (Tr.node (0) branch4763
    branch4111)) (Tr.node (0) (Tr.node (2057911706349206349206349208) branch4765 branch4559)
    (Tr.node (0) branch4767 branch4561))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4769 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-765529308836395450568678916) (Tr.node (289351851851851851851851851)
    (Tr.node (-260824204486176317162232655) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (551470588235294117647058823) .nil .nil) (Tr.node (0) (Tr.node (-435161009573542210617928633)
    .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `892857142857142857142857144`. -/
def branch4770 : Tr ℤ :=
  (Tr.node (892857142857142857142857144) (Tr.node (569661458333333333333333334) (Tr.node
    (-522466039707419017763845350) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-231481481481481481481481481) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (534188034188034188034188034) (Tr.node (-289855072463768115942028985) .nil .nil) .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4771 : Tr ℤ :=
  (Tr.node (0) (Tr.node (835298742138364779874213837) (Tr.node (-603136308805790108564535585)
    (Tr.node (148809523809523809523809523) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (325520833333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (543478260869565217391304348) (Tr.node (300480769230769230769230769) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4564 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4772 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-786163522012578616352201258) (Tr.node (378787878787878787878787878)
    .nil .nil) (Tr.node (0) (Tr.node (-333111259160559626915389740) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (425170068027210884353741497) (Tr.node (213310580204778156996587030) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (378787878787878787878787878) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-226757369614512471655328798`. -/
def branch4773 : Tr ℤ :=
  (Tr.node (-226757369614512471655328798) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-966787989080982711555959965`. -/
def branch4774 : Tr ℤ :=
  (Tr.node (-966787989080982711555959965) .nil (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (245821042281219272369714847) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (317258883248730964467005076) .nil .nil) (Tr.node (0) branch4773
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4775 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (-570125427594070695553021664) (Tr.node
    (-171703296703296703296703296) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-359971202303815694744420446) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (563063063063063063063063063) (Tr.node (-248015873015873015873015873) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) (Tr.node (0) branch4589
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-225123818099954975236380009`. -/
def branch4776 : Tr ℤ :=
  (Tr.node (-225123818099954975236380009) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1250413359788359788359788362`. -/
def branch4777 : Tr ℤ :=
  (Tr.node (-1250413359788359788359788362) (Tr.node (-679875679875679875679875680) (Tr.node (0)
    (Tr.node (-254452926208651399491094147) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-204248366013071895424836601) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-417710944026733500417710944) .nil .nil) (Tr.node (0) branch4776 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-914634146341463414634146343`. -/
def branch4778 : Tr ℤ :=
  (Tr.node (-914634146341463414634146343) (Tr.node (811688311688311688311688311) (Tr.node
    (427350427350427350427350427) .nil .nil) (Tr.node (0) (Tr.node (-336700336700336700336700336)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-523012552301255230125523013) .nil .nil) .nil))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `171232876712328767123287671`. -/
def branch4779 : Tr ℤ :=
  (Tr.node (171232876712328767123287671) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1224248564674096588990206013`. -/
def branch4780 : Tr ℤ :=
  (Tr.node (-1224248564674096588990206013) (Tr.node (672043010752688172043010753) (Tr.node
    (520833333333333333333333333) (Tr.node (215331610680447889750215331) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (263713080168776371308016877) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (0) (Tr.node (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (402576489533011272141706924) .nil .nil) (Tr.node (0) branch4779 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4781 : Tr ℤ :=
  (Tr.node (0) (Tr.node (3271263778338955608505194050) (Tr.node (0) (Tr.node
    (1482190098261526832955404385) branch4370 branch4769) (Tr.node (0) branch4770 branch4771))
    (Tr.node (0) (Tr.node (1553797688666109718741297689) branch4772 branch4567) (Tr.node (0)
    branch4774 branch4569))) (Tr.node (0) (Tr.node (-1450226998472612507700227005) (Tr.node
    (1424541170634920634920634922) branch4374 branch4775) (Tr.node (0) branch4777 branch4571))
    (Tr.node (0) (Tr.node (0) branch4778 branch4574) (Tr.node (0) branch4780 branch4577))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-224315836698070883804396590`. -/
def branch4782 : Tr ℤ :=
  (Tr.node (-224315836698070883804396590) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4783 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (459558823529411764705882352) (Tr.node
    (-157828282828282828282828282) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (325520833333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (449640287769784172661870504) (Tr.node (-291205591147350029120559114) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-281531531531531531531531531) .nil .nil) (Tr.node (0) branch4782
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4784 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-741639697950377562028047467) (Tr.node (456204379562043795620437956)
    (Tr.node (-217013888888888888888888888) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-283446712018140589569160997) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-663716814159292035398230089) .nil .nil) (Tr.node (0) (Tr.node
    (-464252553389043639740018570) .nil .nil) (Tr.node (0) branch4580 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4785 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-720164609053497942386831276) (Tr.node (-372023809523809523809523809)
    (Tr.node (-257599175682637815558990211) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-349895031490552834149755073) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-567322239031770045385779123) (Tr.node (222419928825622775800711743) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-306372549019607843137254901) .nil .nil) (Tr.node (0) branch4536
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1000727802037845705967976711`. -/
def branch4786 : Tr ℤ :=
  (Tr.node (-1000727802037845705967976711) (Tr.node (-694444444444444444444444444) (Tr.node
    (-501504513540621865596790371) .nil .nil) (Tr.node (0) (Tr.node (289351851851851851851851851)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-506072874493927125506072874) (Tr.node
    (-283286118980169971671388101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1183712121212121212121212122`. -/
def branch4787 : Tr ℤ :=
  (Tr.node (1183712121212121212121212122) (Tr.node (686813186813186813186813187) (Tr.node
    (388198757763975155279503105) (Tr.node (242954324586977648202137998) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-338524035206499661475964793) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (487012987012987012987012987) .nil .nil) (Tr.node (0) (Tr.node (-409500409500409500409500409)
    .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4788 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2092679983995147581804655506) (Tr.node (-3038058470829852408799777226)
    (Tr.node (-1024284357617690951024284359) branch4378 branch4246) (Tr.node (0) branch4783
    branch4784)) (Tr.node (0) (Tr.node (0) branch4380 branch4583) (Tr.node (0) branch4785
    branch4585))) (Tr.node (0) (Tr.node (-1614648516176529758872713034) (Tr.node
    (1647117180205415499533146595) branch4786 branch4587) (Tr.node (0) branch4588 branch4590))
    (Tr.node (0) (Tr.node (-1193351736829997699562916958) branch4787 branch4592) (Tr.node (0)
    branch4249 branch4594))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-230520977408944213923467035`. -/
def branch4789 : Tr ℤ :=
  (Tr.node (-230520977408944213923467035) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4790 : Tr ℤ :=
  (Tr.node (0) (Tr.node (826719576719576719576719577) (Tr.node (-562429696287964004499437570)
    .nil .nil) (Tr.node (0) (Tr.node (-356887937187723054960742326) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (-434027777777777777777777778) (Tr.node (-301750150875075437537718768) .nil
    .nil) .nil) (Tr.node (0) (Tr.node (-284090909090909090909090909) .nil .nil) (Tr.node (0)
    branch4789 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4791 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-661375661375661375661375662) (Tr.node (-325520833333333333333333333)
    (Tr.node (245098039215686274509803921) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (326797385620915032679738562) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (468750000000000000000000000) (Tr.node (-205592105263157894736842105) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-413564929693961952026468155) .nil .nil) (Tr.node (0) branch4642
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1056067588325652841781874041`. -/
def branch4792 : Tr ℤ :=
  (Tr.node (-1056067588325652841781874041) (Tr.node (0) (Tr.node (462962962962962962962962962)
    (Tr.node (-171703296703296703296703296) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (321750321750321750321750321) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (488281250000000000000000000) (Tr.node (237416904083570750237416904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301932367149758454106280193) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1139322916666666666666666667`. -/
def branch4793 : Tr ℤ :=
  (Tr.node (-1139322916666666666666666667) (Tr.node (-766871165644171779141104295) (Tr.node
    (-347222222222222222222222222) (Tr.node (-246913580246913580246913580) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-503355704697986577181208054) .nil .nil) (Tr.node (0) (Tr.node
    (347222222222222222222222222) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4794 : Tr ℤ :=
  (Tr.node (0) (Tr.node (701121794871794871794871795) (Tr.node (476190476190476190476190476)
    (Tr.node (-263574064312071692145492883) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (286368843069873997709049255) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (424448217317487266553480475) .nil .nil) (Tr.node (0) branch4764 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-898140321217244294167371092`. -/
def branch4795 : Tr ℤ :=
  (Tr.node (-898140321217244294167371092) (Tr.node (733568075117370892018779343) (Tr.node
    (-533617929562433297758804695) (Tr.node (191131498470948012232415902) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-345065562456866804692891649) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-550660792951541850220264317) (Tr.node (256147540983606557377049180) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4538 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `166666666666666666666666666`. -/
def branch4796 : Tr ℤ :=
  (Tr.node (166666666666666666666666666) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-932835820895522388059701494`. -/
def branch4797 : Tr ℤ :=
  (Tr.node (-932835820895522388059701494) (Tr.node (744047619047619047619047619) (Tr.node
    (476190476190476190476190476) (Tr.node (208855472013366750208855472) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (0) (Tr.node (274122807017543859649122807) .nil .nil) .nil) (Tr.node
    (0) (Tr.node (390625000000000000000000000) .nil .nil) (Tr.node (0) branch4796 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `215331610680447889750215331`. -/
def branch4798 : Tr ℤ :=
  (Tr.node (215331610680447889750215331) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1674107142857142857142857144`. -/
def branch4799 : Tr ℤ :=
  (Tr.node (-1674107142857142857142857144) (Tr.node (791139240506329113924050633) (Tr.node (0)
    (Tr.node (-208333333333333333333333333) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-352858151023288637967537050) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-577812018489984591679506933) (Tr.node (-186011904761904761904761904) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (393081761006289308176100628) .nil .nil) (Tr.node (0) branch4798
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-3562106473129094102887035316`. -/
def branch4800 : Tr ℤ :=
  (Tr.node (-3562106473129094102887035316) (Tr.node (0) (Tr.node (-1735882102918113998446408421)
    (Tr.node (-1197035287944378853469762564) branch4385 branch4790) (Tr.node (0) branch4791
    branch4598)) (Tr.node (0) (Tr.node (1693121693121693121693121695) branch4792 branch4600)
    (Tr.node (0) branch4388 branch4602))) (Tr.node (0) (Tr.node (0) (Tr.node
    (1684441137566137566137566139) branch4793 branch4794) (Tr.node (0) branch4795 branch4605))
    (Tr.node (0) (Tr.node (1794532627865961199294532632) branch4797 branch4607) (Tr.node (0)
    branch4799 branch4139))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `222222222222222222222222222`. -/
def branch4801 : Tr ℤ :=
  (Tr.node (222222222222222222222222222) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4802 : Tr ℤ :=
  (Tr.node (0) (Tr.node (714869281045751633986928105) (Tr.node (425170068027210884353741496)
    (Tr.node (242954324586977648202137998) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (298685782556750298685782556) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-600000000000000000000000000) (Tr.node (-197784810126582278481012658) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-439753737906772207563764291) .nil .nil) (Tr.node (0) branch4801
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `168463611859838274932614555`. -/
def branch4803 : Tr ℤ :=
  (Tr.node (168463611859838274932614555) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1059322033898305084745762714`. -/
def branch4804 : Tr ℤ :=
  (Tr.node (-1059322033898305084745762714) (Tr.node (718390804597701149425287357) (Tr.node
    (-529100529100529100529100529) (Tr.node (244140625000000000000000000) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) .nil
    (Tr.node (0) .nil (Tr.node (0) branch4803 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1264880952380952380952380953`. -/
def branch4805 : Tr ℤ :=
  (Tr.node (1264880952380952380952380953) (Tr.node (-806451612903225806451612903) (Tr.node (0)
    (Tr.node (-249875062468765617191404297) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (310559006211180124223602484) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (473484848484848484848484849) (Tr.node (214776632302405498281786941) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-308641975308641975308641975) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `189825360668185269552012148`. -/
def branch4806 : Tr ℤ :=
  (Tr.node (189825360668185269552012148) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4807 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (0) (Tr.node (193498452012383900928792569) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-274122807017543859649122807) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (525210084033613445378151261) (Tr.node (-297441998810232004759071980) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) (Tr.node (0) branch4806
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `197784810126582278481012658`. -/
def branch4808 : Tr ℤ :=
  (Tr.node (197784810126582278481012658) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1281415343915343915343915345`. -/
def branch4809 : Tr ℤ :=
  (Tr.node (1281415343915343915343915345) (Tr.node (0) (Tr.node (403225806451612903225806451)
    (Tr.node (-192901234567901234567901234) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (334224598930481283422459893) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (462962962962962962962962963) .nil .nil) (Tr.node (0) (Tr.node (400641025641025641025641025)
    .nil .nil) (Tr.node (0) branch4808 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-223114680946006247211066488`. -/
def branch4810 : Tr ℤ :=
  (Tr.node (-223114680946006247211066488) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1302083333333333333333333334`. -/
def branch4811 : Tr ℤ :=
  (Tr.node (-1302083333333333333333333334) (Tr.node (-620039682539682539682539683) (Tr.node
    (487329434697855750487329434) .nil .nil) (Tr.node (0) (Tr.node (-260416666666666666666666666)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (-531914893617021276595744681) (Tr.node
    (-289184499710815500289184499) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (307881773399014778325123152) .nil .nil) (Tr.node (0) branch4810 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4812 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-713914849428868120456905506) (Tr.node (0) (Tr.node
    (260416666666666666666666666) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-371747211895910780669144981) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-649913344887348353552859618) (Tr.node (-212585034013605442176870748) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (400641025641025641025641025) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `172176308539944903581267217`. -/
def branch4813 : Tr ℤ :=
  (Tr.node (172176308539944903581267217) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1122800541405192567983265659`. -/
def branch4814 : Tr ℤ :=
  (Tr.node (-1122800541405192567983265659) (Tr.node (-757575757575757575757575758) (Tr.node
    (508130081300813008130081300) (Tr.node (248015873015873015873015873) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-504032258064516129032258064) (Tr.node (-300300300300300300300300300)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (360750360750360750360750360) .nil .nil) (Tr.node (0)
    branch4813 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4815 : Tr ℤ :=
  (Tr.node (0) (Tr.node (4369569091081701325289422676) (Tr.node (-1544426155059882234962793505)
    (Tr.node (0) branch4394 branch4802) (Tr.node (0) branch4804 branch4610)) (Tr.node (0)
    (Tr.node (1899388227513227513227513230) branch4805 branch4261) (Tr.node (0) branch4807
    branch4612))) (Tr.node (0) (Tr.node (3083856914999940970940576219) (Tr.node
    (-1181782850597283586974308626) branch4398 branch4614) (Tr.node (0) branch4809 branch4617))
    (Tr.node (0) (Tr.node (1941851551226551226551226555) branch4811 branch4812) (Tr.node (0)
    branch4814 branch4402))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `5631647968497790285698392361`. -/
def branch4816 : Tr ℤ :=
  (Tr.node (5631647968497790285698392361) (Tr.node (-6473228629405250962180008478) (Tr.node
    (-5263639573483194022422288667) (Tr.node (6154494030319848765720568090) branch4633
    branch4646) (Tr.node (0) branch4656 branch4670)) (Tr.node (0) (Tr.node
    (-4279949393344684602730106018) branch4681 branch4693) (Tr.node (0) branch4708 branch4717)))
    (Tr.node (0) (Tr.node (-6166795122913517174585600215) (Tr.node
    (-4835109116574267472683075301) branch4729 branch4743) (Tr.node (0) branch4756 branch4768))
    (Tr.node (0) (Tr.node (0) branch4781 branch4788) (Tr.node (0) branch4800 branch4815))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `204248366013071895424836601`. -/
def branch4817 : Tr ℤ :=
  (Tr.node (204248366013071895424836601) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `985360360360360360360360361`. -/
def branch4818 : Tr ℤ :=
  (Tr.node (985360360360360360360360361) (Tr.node (-651041666666666666666666666) (Tr.node
    (462962962962962962962962962) .nil .nil) (Tr.node (0) (Tr.node (313283208020050125313283208)
    .nil .nil) .nil)) (Tr.node (0) (Tr.node (405844155844155844155844156) (Tr.node
    (-279017857142857142857142857) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (292740046838407494145199063) .nil .nil) (Tr.node (0) branch4817 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1180555555555555555555555556`. -/
def branch4819 : Tr ℤ :=
  (Tr.node (1180555555555555555555555556) (Tr.node (679347826086956521739130435) (Tr.node
    (377643504531722054380664652) (Tr.node (238095238095238095238095238) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (318877551020408163265306122) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-509510869565217391304347826) .nil .nil) (Tr.node (0) (Tr.node (333333333333333333333333333)
    .nil .nil) (Tr.node (0) branch4642 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `205254515599343185550082101`. -/
def branch4820 : Tr ℤ :=
  (Tr.node (205254515599343185550082101) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1074735449735449735449735450`. -/
def branch4821 : Tr ℤ :=
  (Tr.node (1074735449735449735449735450) (Tr.node (0) (Tr.node (-512295081967213114754098360)
    (Tr.node (-177556818181818181818181818) .nil .nil) .nil) .nil) (Tr.node (0) (Tr.node
    (-520833333333333333333333333) (Tr.node (262054507337526205450733752) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (304136253041362530413625304) .nil .nil) (Tr.node (0) branch4820
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4822 : Tr ℤ :=
  (Tr.node (0) (Tr.node (616039426523297491039426524) (Tr.node (-365497076023391812865497076)
    (Tr.node (252525252525252525252525252) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-367647058823529411764705882) .nil .nil) .nil)) (Tr.node (0) .nil (Tr.node (0) (Tr.node
    (-452898550724637681159420289) .nil .nil) (Tr.node (0) branch4415 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-215517241379310344827586206`. -/
def branch4823 : Tr ℤ :=
  (Tr.node (-215517241379310344827586206) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4824 : Tr ℤ :=
  (Tr.node (0) (Tr.node (972985347985347985347985349) (Tr.node (-637755102040816326530612244)
    (Tr.node (-172176308539944903581267217) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-385802469135802469135802469) .nil .nil) (Tr.node (0) branch4823 .nil))) (Tr.node (0)
    (Tr.node (589622641509433962264150943) (Tr.node (308641975308641975308641975) .nil .nil)
    .nil) (Tr.node (0) .nil (Tr.node (0) branch4417 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2837306417537289424410700915`. -/
def branch4825 : Tr ℤ :=
  (Tr.node (-2837306417537289424410700915) (Tr.node (0) (Tr.node (-1406511069340016708437761071)
    (Tr.node (-1667217813051146384479717814) branch4818 branch4622) (Tr.node (0) branch4624
    branch4407)) (Tr.node (0) (Tr.node (-1194093088624338624338624342) branch4819 branch4409)
    (Tr.node (0) branch4627 branch4412))) (Tr.node (0) (Tr.node (2372392471076681602997392475)
    (Tr.node (-1209520266439909297052154196) branch4272 branch4628) (Tr.node (0) branch4630
    branch4414)) (Tr.node (0) (Tr.node (1726925338036449147560258675) branch4821 branch4822)
    (Tr.node (0) branch4632 branch4824))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-217770034843205574912891986`. -/
def branch4826 : Tr ℤ :=
  (Tr.node (-217770034843205574912891986) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4827 : Tr ℤ :=
  (Tr.node (0) (Tr.node (694444444444444444444444444) (Tr.node (368731563421828908554572271)
    (Tr.node (-245098039215686274509803921) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-248015873015873015873015873) .nil .nil) .nil)) (Tr.node (0) (Tr.node (0) (Tr.node
    (-198412698412698412698412698) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-393081761006289308176100628) .nil .nil) (Tr.node (0) branch4826 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-987787356321839080459770115`. -/
def branch4828 : Tr ℤ :=
  (Tr.node (-987787356321839080459770115) (Tr.node (0) (Tr.node (-500000000000000000000000000)
    (Tr.node (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-330687830687830687830687830) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-504032258064516129032258064) (Tr.node (-204248366013071895424836601) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4532 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `206611570247933884297520661`. -/
def branch4829 : Tr ℤ :=
  (Tr.node (206611570247933884297520661) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4830 : Tr ℤ :=
  (Tr.node (0) (Tr.node (894360269360269360269360270) (Tr.node (-462962962962962962962962962)
    .nil .nil) (Tr.node (0) (Tr.node (-297619047619047619047619047) .nil .nil) (Tr.node (0)
    branch4829 .nil))) (Tr.node (0) (Tr.node (-679347826086956521739130435) (Tr.node
    (301932367149758454106280193) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (352112676056338028169014084) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1171875000000000000000000001`. -/
def branch4831 : Tr ℤ :=
  (Tr.node (-1171875000000000000000000001) (Tr.node (-639619883040935672514619883) (Tr.node (0)
    (Tr.node (219298245614035087719298245) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (308641975308641975308641975) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-526685393258426966292134832) (Tr.node (-198412698412698412698412698) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-408496732026143790849673202) .nil .nil) (Tr.node (0) branch4642
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4832 : Tr ℤ :=
  (Tr.node (0) (Tr.node (789141414141414141414141415) (Tr.node (563063063063063063063063063)
    (Tr.node (-268240343347639484978540772) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-257201646090534979423868312) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (641025641025641025641025641) (Tr.node (258799171842650103519668737) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (398089171974522292993630573) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1065009337068160597572362281`. -/
def branch4833 : Tr ℤ :=
  (Tr.node (-1065009337068160597572362281) (Tr.node (0) (Tr.node (510204081632653061224489795)
    (Tr.node (-161498708010335917312661498) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-411184210526315789473684211) (Tr.node (-299043062200956937799043062) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (322997416020671834625322997) .nil .nil) (Tr.node (0) branch4644
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-153186274509803921568627450`. -/
def branch4834 : Tr ℤ :=
  (Tr.node (-153186274509803921568627450) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4835 : Tr ℤ :=
  (Tr.node (0) (Tr.node (795717592592592592592592595) (Tr.node (-434027777777777777777777777)
    (Tr.node (268817204301075268817204301) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4834 .nil))) (Tr.node (0) (Tr.node (-721153846153846153846153846) .nil .nil) (Tr.node
    (0) (Tr.node (-484496124031007751937984496) .nil .nil) (Tr.node (0) branch4429 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4836 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-2664462014981655669000216326) (Tr.node (2228879490392648287385129491)
    (Tr.node (-998677248677248677248677251) branch4827 branch4158) (Tr.node (0) branch4635
    branch4422)) (Tr.node (0) (Tr.node (0) branch4279 branch4424) (Tr.node (0) branch4636
    branch4426))) (Tr.node (0) (Tr.node (-1695162780689096478570162784) (Tr.node (0) branch4828
    branch4639) (Tr.node (0) branch4641 branch4830)) (Tr.node (0) (Tr.node
    (1901455026455026455026455028) branch4831 branch4832) (Tr.node (0) branch4833 branch4835))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `183553597650513950073421439`. -/
def branch4837 : Tr ℤ :=
  (Tr.node (183553597650513950073421439) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1041666666666666666666666667`. -/
def branch4838 : Tr ℤ :=
  (Tr.node (-1041666666666666666666666667) (Tr.node (786163522012578616352201257) .nil (Tr.node
    (0) (Tr.node (-333333333333333333333333333) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-390625000000000000000000000) (Tr.node (-284738041002277904328018223) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (301204819277108433734939759) .nil .nil) (Tr.node (0) branch4837
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1106532356532356532356532358`. -/
def branch4839 : Tr ℤ :=
  (Tr.node (-1106532356532356532356532358) (Tr.node (-707928802588996763754045308) (Tr.node
    (-541125541125541125541125541) (Tr.node (-198412698412698412698412698) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node (277777777777777777777777777)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (369822485207100591715976331) .nil .nil) (Tr.node (0)
    branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-214408233276157804459691252`. -/
def branch4840 : Tr ℤ :=
  (Tr.node (-214408233276157804459691252) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4841 : Tr ℤ :=
  (Tr.node (0) (Tr.node (0) (Tr.node (598086124401913875598086124) (Tr.node
    (205930807248764415156507413) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (318066157760814249363867684) .nil .nil) (Tr.node (0) branch4840 .nil))) (Tr.node (0)
    (Tr.node (637755102040816326530612245) (Tr.node (308641975308641975308641975) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (356125356125356125356125356) .nil .nil) (Tr.node (0) branch4438
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-218914185639229422066549912`. -/
def branch4842 : Tr ℤ :=
  (Tr.node (-218914185639229422066549912) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1120780590717299578059071730`. -/
def branch4843 : Tr ℤ :=
  (Tr.node (1120780590717299578059071730) (Tr.node (-762195121951219512195121951) (Tr.node (0)
    (Tr.node (205254515599343185550082101) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (288018433179723502304147465) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-372023809523809523809523810) (Tr.node (211505922165820642978003384) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (362318840579710144927536231) .nil .nil) (Tr.node (0) branch4842
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-132696390658174097664543524`. -/
def branch4844 : Tr ℤ :=
  (Tr.node (-132696390658174097664543524) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4845 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-763888888888888888888888890) (Tr.node (461254612546125461254612546)
    (Tr.node (-272331154684095860566448801) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (-377643504531722054380664652) .nil .nil) (Tr.node (0) branch4844 .nil))) (Tr.node (0)
    (Tr.node (612745098039215686274509804) .nil .nil) (Tr.node (0) (Tr.node
    (-336021505376344086021505376) .nil .nil) (Tr.node (0) branch4441 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `1005116959064327485380116959`. -/
def branch4846 : Tr ℤ :=
  (Tr.node (1005116959064327485380116959) (Tr.node (-634057971014492753623188407) (Tr.node
    (490196078431372549019607843) (Tr.node (231910946196660482374768089) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-236742424242424242424242424) .nil .nil) .nil)) (Tr.node (0) .nil
    (Tr.node (0) (Tr.node (338753387533875338753387533) .nil .nil) (Tr.node (0) branch4492
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4847 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-702711640211640211640211641) (Tr.node (516528925619834710743801652)
    .nil .nil) (Tr.node (0) (Tr.node (-368731563421828908554572271) .nil .nil) .nil)) (Tr.node
    (0) (Tr.node (0) (Tr.node (283446712018140589569160997) .nil .nil) .nil) (Tr.node (0)
    (Tr.node (340599455040871934604904632) .nil .nil) (Tr.node (0) branch4443 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `197472353870458135860979462`. -/
def branch4848 : Tr ℤ :=
  (Tr.node (197472353870458135860979462) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4849 : Tr ℤ :=
  (Tr.node (0) (Tr.node (964506172839506172839506173) (Tr.node (-480769230769230769230769231)
    (Tr.node (-277161862527716186252771618) .nil .nil) .nil) (Tr.node (0) .nil (Tr.node (0)
    branch4848 .nil))) (Tr.node (0) (Tr.node (714285714285714285714285714) (Tr.node
    (268817204301075268817204301) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (454545454545454545454545454) .nil .nil) (Tr.node (0) branch4445 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-2688306117138085546279655833`. -/
def branch4850 : Tr ℤ :=
  (Tr.node (-2688306117138085546279655833) (Tr.node (3002297055297252263418469579) (Tr.node
    (2266408208020050125313283209) (Tr.node (1289682539682539682539682541) branch4287 branch4647)
    (Tr.node (0) branch4648 branch4649)) (Tr.node (0) (Tr.node (1638504864311315924219150029)
    branch4838 branch4436) (Tr.node (0) branch4839 branch4841))) (Tr.node (0) (Tr.node
    (2364400848501725694708150855) (Tr.node (1499744468494468494468494471) branch4843 branch4167)
    (Tr.node (0) branch4655 branch4845)) (Tr.node (0) (Tr.node (-1083437761069340016708437762)
    branch4846 branch4847) (Tr.node (0) branch4293 branch4849))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-218150087260034904013961605`. -/
def branch4851 : Tr ℤ :=
  (Tr.node (-218150087260034904013961605) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-939207650273224043715846995`. -/
def branch4852 : Tr ℤ :=
  (Tr.node (-939207650273224043715846995) (Tr.node (0) (Tr.node (0) (Tr.node
    (-173611111111111111111111111) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (299760191846522781774580335) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-496031746031746031746031746) (Tr.node (-280898876404494382022471910) .nil .nil) .nil)
    (Tr.node (0) .nil (Tr.node (0) branch4851 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-843253968253968253968253970`. -/
def branch4853 : Tr ℤ :=
  (Tr.node (-843253968253968253968253970) (Tr.node (612745098039215686274509805) (Tr.node
    (438596491228070175438596491) (Tr.node (-253549695740365111561866125) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (-223214285714285714285714285) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (541125541125541125541125541) (Tr.node (281531531531531531531531531) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (396825396825396825396825396) .nil .nil) .nil)))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-221238938053097345132743362`. -/
def branch4854 : Tr ℤ :=
  (Tr.node (-221238938053097345132743362) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4855 : Tr ℤ :=
  (Tr.node (0) (Tr.node (-578703703703703703703703704) (Tr.node (382262996941896024464831804)
    (Tr.node (-249500998003992015968063872) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (316455696202531645569620253) .nil .nil) .nil)) (Tr.node (0) (Tr.node
    (-517955801104972375690607735) (Tr.node (-178062678062678062678062678) .nil .nil) .nil)
    (Tr.node (0) (Tr.node (353107344632768361581920903) .nil .nil) (Tr.node (0) branch4854
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `161290322580645161290322580`. -/
def branch4856 : Tr ℤ :=
  (Tr.node (161290322580645161290322580) .nil .nil)

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `0`. -/
def branch4857 : Tr ℤ :=
  (Tr.node (0) (Tr.node (763888888888888888888888890) (Tr.node (0) (Tr.node
    (-275938189845474613686534216) .nil .nil) .nil) (Tr.node (0) (Tr.node
    (365497076023391812865497076) .nil .nil) (Tr.node (0) branch4856 .nil))) (Tr.node (0)
    (Tr.node (-704887218045112781954887218) (Tr.node (-224014336917562724014336917) .nil .nil)
    .nil) (Tr.node (0) (Tr.node (-478927203065134099616858237) .nil .nil) (Tr.node (0) branch4450
    .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-1116071428571428571428571429`. -/
def branch4858 : Tr ℤ :=
  (Tr.node (-1116071428571428571428571429) (Tr.node (-774793388429752066115702479) (Tr.node
    (457875457875457875457875457) (Tr.node (216262975778546712802768166) .nil .nil) .nil) .nil)
    (Tr.node (0) (Tr.node (-462962962962962962962962962) (Tr.node (-283446712018140589569160997)
    .nil .nil) .nil) (Tr.node (0) (Tr.node (-399361022364217252396166134) .nil .nil) (Tr.node (0)
    branch4651 .nil))))

/-- Shared subtree of a scaled quadratic-form checkpoint.
Its root entry is `-213675213675213675213675213`. -/
def branch4859 : Tr ℤ :=
  (Tr.node (-213675213675213675213675213) .nil .nil)

end TernaryGoldbach.MinorArcs.SmallG2
