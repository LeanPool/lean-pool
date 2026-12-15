/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 432–443

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_432_0 : bothSeg evalE (oGrid.idx 432) (oGrid.dm 432) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 432) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  868102181705038662563929743866346123956884079555126913093328788429753597266⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_432_400 : bothSeg evalE (oGrid.idx 432) (oGrid.dm 432) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 432) oGrid.kl oGrid.kr 400 400 ⟨false,
  868102181705038662563929743866346123956884079555126913093328788429753597266⟩ ⟨false, 0⟩ ⟨false,
  1375351907454193383320855260468197201701325721389184123238687674881987895948⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_432_800 : bothSeg evalE (oGrid.idx 432) (oGrid.dm 432) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 432) oGrid.kl oGrid.kr 400 800 ⟨false,
  1375351907454193383320855260468197201701325721389184123238687674881987895948⟩ ⟨false, 0⟩ ⟨false,
  1509211482518015351494559125008975256848977203519554350523757573414414689278⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_432_1200 : bothSeg evalE (oGrid.idx 432) (oGrid.dm 432) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 432) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1509211482518015351494559125008975256848977203519554350523757573414414689278⟩ ⟨false, 0⟩ ⟨false,
  1436438307696079178219832572154720743302705654217184533707048120025209346714⟩ ⟨false,
  73937311780337540606319445450518466358975779135145916543058129990424499886⟩ = true := by
  decide +kernel

theorem b_432_1600 : bothSeg evalE (oGrid.idx 432) (oGrid.dm 432) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 432) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1436438307696079178219832572154720743302705654217184533707048120025209346714⟩ ⟨false,
  73937311780337540606319445450518466358975779135145916543058129990424499886⟩ ⟨false,
  1327847907387584058536078110657979862101726417247309606259347508227654175554⟩ ⟨false,
  182527712088832660290073906947259347559955016105020843990758741787979671046⟩ = true := by
  decide +kernel

theorem b_432_2000 : bothSeg evalE (oGrid.idx 432) (oGrid.dm 432) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 432) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1327847907387584058536078110657979862101726417247309606259347508227654175554⟩ ⟨false,
  182527712088832660290073906947259347559955016105020843990758741787979671046⟩ ⟨false,
  1329598001723416047899943240270500487166194507172491237078681702319380760950⟩ ⟨false,
  189202014523623029299028959840615236270522846361160806486071453660895800464⟩ = true := by
  decide +kernel

theorem b_432_2400 : bothLoop evalE (oGrid.idx 432) (oGrid.dm 432) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 432) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1329598001723416047899943240270500487166194507172491237078681702319380760950⟩ ⟨false,
  189202014523623029299028959840615236270522846361160806486071453660895800464⟩ = true := by
  decide +kernel

theorem o_row_432 : oGrid.row evalE 432 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_432_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_432_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_432_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_432_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_432_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_432_2000).1
    (bothLoop_sound b_432_2400).1))))))

theorem n_row_432 : nGrid.row evalE 432 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_432_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_432_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_432_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_432_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_432_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_432_2000).2 (bothLoop_sound b_432_2400).2))))))

theorem b_433_0 : bothSeg evalE (oGrid.idx 433) (oGrid.dm 433) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 433) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  863553147225317347242578773048936389068671433603239484937643240982331442940⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_433_400 : bothSeg evalE (oGrid.idx 433) (oGrid.dm 433) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 433) oGrid.kl oGrid.kr 400 400 ⟨false,
  863553147225317347242578773048936389068671433603239484937643240982331442940⟩ ⟨false, 0⟩ ⟨false,
  1367872259311625313344659096859007271260990532909835580725128860472563495464⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_433_800 : bothSeg evalE (oGrid.idx 433) (oGrid.dm 433) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 433) oGrid.kl oGrid.kr 400 800 ⟨false,
  1367872259311625313344659096859007271260990532909835580725128860472563495464⟩ ⟨false, 0⟩ ⟨false,
  1500538193249015529409278375703048381242729132305984149474372561705931424386⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_433_1200 : bothSeg evalE (oGrid.idx 433) (oGrid.dm 433) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 433) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1500538193249015529409278375703048381242729132305984149474372561705931424386⟩ ⟨false, 0⟩ ⟨false,
  1427260851732296844950726809533910837692243580781089767560420366607790668882⟩ ⟨false,
  74395986321781591388229021573558210017562371199059783961494427445616035988⟩ = true := by
  decide +kernel

theorem b_433_1600 : bothSeg evalE (oGrid.idx 433) (oGrid.dm 433) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 433) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1427260851732296844950726809533910837692243580781089767560420366607790668882⟩ ⟨false,
  74395986321781591388229021573558210017562371199059783961494427445616035988⟩ ⟨false,
  1319230129064433121533788470970118479237954724076220098847245732375365468582⟩ ⟨false,
  182426708989645314805167360137350568471851227903929452674669061678041236288⟩ = true := by
  decide +kernel

theorem b_433_2000 : bothSeg evalE (oGrid.idx 433) (oGrid.dm 433) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 433) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1319230129064433121533788470970118479237954724076220098847245732375365468582⟩ ⟨false,
  182426708989645314805167360137350568471851227903929452674669061678041236288⟩ ⟨false,
  1321022680587314361753192691321499679118722218587671409114964138961151218710⟩ ⟨false,
  189076452823526883759301344737831143520862536321197906973926837768716849436⟩ = true := by
  decide +kernel

theorem b_433_2400 : bothLoop evalE (oGrid.idx 433) (oGrid.dm 433) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 433) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1321022680587314361753192691321499679118722218587671409114964138961151218710⟩ ⟨false,
  189076452823526883759301344737831143520862536321197906973926837768716849436⟩ = true := by
  decide +kernel

theorem o_row_433 : oGrid.row evalE 433 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_433_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_433_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_433_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_433_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_433_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_433_2000).1
    (bothLoop_sound b_433_2400).1))))))

theorem n_row_433 : nGrid.row evalE 433 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_433_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_433_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_433_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_433_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_433_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_433_2000).2 (bothLoop_sound b_433_2400).2))))))

theorem b_434_0 : bothSeg evalE (oGrid.idx 434) (oGrid.dm 434) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 434) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  859020536485273149100425134636030253839022386856860783767475974496331755312⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_434_400 : bothSeg evalE (oGrid.idx 434) (oGrid.dm 434) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 434) oGrid.kl oGrid.kr 400 400 ⟨false,
  859020536485273149100425134636030253839022386856860783767475974496331755312⟩ ⟨false, 0⟩ ⟨false,
  1360419555730617735533935526776268073188905762282448688548514452383349098058⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_434_800 : bothSeg evalE (oGrid.idx 434) (oGrid.dm 434) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 434) oGrid.kl oGrid.kr 400 800 ⟨false,
  1360419555730617735533935526776268073188905762282448688548514452383349098058⟩ ⟨false, 0⟩ ⟨false,
  1491896525561003518989688246656628365591523231390690232187533583280977533582⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_434_1200 : bothSeg evalE (oGrid.idx 434) (oGrid.dm 434) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 434) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1491896525561003518989688246656628365591523231390690232187533583280977533582⟩ ⟨false, 0⟩ ⟨false,
  1418119300200628714483137877875600431618180004470335805649750231740961850356⟩ ⟨false,
  74852453155560611407606123693924568113371184228811465890833046940073633446⟩ = true := by
  decide +kernel

theorem b_434_1600 : bothSeg evalE (oGrid.idx 434) (oGrid.dm 434) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 434) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1418119300200628714483137877875600431618180004470335805649750231740961850356⟩ ⟨false,
  74852453155560611407606123693924568113371184228811465890833046940073633446⟩ ⟨false,
  1310646514294973623551861043548371550509465167395949390852230076503931192596⟩ ⟨false,
  182325239061215702338882958021153449222086021303197880688353202177104291206⟩ = true := by
  decide +kernel

theorem b_434_2000 : bothSeg evalE (oGrid.idx 434) (oGrid.dm 434) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 434) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1310646514294973623551861043548371550509465167395949390852230076503931192596⟩ ⟨false,
  182325239061215702338882958021153449222086021303197880688353202177104291206⟩ ⟨false,
  1312482970031411983912157102920785806894999878978075355714820846483601590140⟩ ⟨false,
  188948612154919082085375918069900409019441641503565736312388306488061727902⟩ = true := by
  decide +kernel

theorem b_434_2400 : bothLoop evalE (oGrid.idx 434) (oGrid.dm 434) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 434) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1312482970031411983912157102920785806894999878978075355714820846483601590140⟩ ⟨false,
  188948612154919082085375918069900409019441641503565736312388306488061727902⟩ = true := by
  decide +kernel

theorem o_row_434 : oGrid.row evalE 434 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_434_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_434_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_434_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_434_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_434_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_434_2000).1
    (bothLoop_sound b_434_2400).1))))))

theorem n_row_434 : nGrid.row evalE 434 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_434_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_434_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_434_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_434_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_434_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_434_2000).2 (bothLoop_sound b_434_2400).2))))))

theorem b_435_0 : bothSeg evalE (oGrid.idx 435) (oGrid.dm 435) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 435) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  854504307216316879573326951544913374322800289863118599518119575848176504486⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_435_400 : bothSeg evalE (oGrid.idx 435) (oGrid.dm 435) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 435) oGrid.kl oGrid.kr 400 400 ⟨false,
  854504307216316879573326951544913374322800289863118599518119575848176504486⟩ ⟨false, 0⟩ ⟨false,
  1352993761821363589633842956198685240965354705308390806370145545058163407726⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_435_800 : bothSeg evalE (oGrid.idx 435) (oGrid.dm 435) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 435) oGrid.kl oGrid.kr 400 800 ⟨false,
  1352993761821363589633842956198685240965354705308390806370145545058163407726⟩ ⟨false, 0⟩ ⟨false,
  1483286340562102335886278017931783563120026325074736081736117609629622113752⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_435_1200 : bothSeg evalE (oGrid.idx 435) (oGrid.dm 435) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 435) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1483286340562102335886278017931783563120026325074736081736117609629622113752⟩ ⟨false, 0⟩ ⟨false,
  1409013364694934733891084389403728517928304379554573282357658633659379202796⟩ ⟨false,
  75306666002947338869151320588831386150456353103184257317111317968365832428⟩ = true := by
  decide +kernel

theorem b_435_1600 : bothSeg evalE (oGrid.idx 435) (oGrid.dm 435) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 435) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1409013364694934733891084389403728517928304379554573282357658633659379202796⟩ ⟨false,
  75306666002947338869151320588831386150456353103184257317111317968365832428⟩ ⟨false,
  1302096606064284750979638622827177753363411906881085568631769704766641157832⟩ ⟨false,
  182223424633597321780597087165382150715348825776671971043000246861103877392⟩ = true := by
  decide +kernel

theorem b_435_2000 : bothSeg evalE (oGrid.idx 435) (oGrid.dm 435) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 435) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1302096606064284750979638622827177753363411906881085568631769704766641157832⟩ ⟨false,
  182223424633597321780597087165382150715348825776671971043000246861103877392⟩ ⟨false,
  1303978426807929879118469490956045978182392566363751328004087462066051254020⟩ ⟨false,
  188819689103042044214734619347085309222738544007334545532897688299116939686⟩ = true := by
  decide +kernel

theorem b_435_2400 : bothLoop evalE (oGrid.idx 435) (oGrid.dm 435) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 435) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1303978426807929879118469490956045978182392566363751328004087462066051254020⟩ ⟨false,
  188819689103042044214734619347085309222738544007334545532897688299116939686⟩ = true := by
  decide +kernel

theorem o_row_435 : oGrid.row evalE 435 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_435_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_435_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_435_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_435_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_435_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_435_2000).1
    (bothLoop_sound b_435_2400).1))))))

theorem n_row_435 : nGrid.row evalE 435 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_435_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_435_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_435_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_435_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_435_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_435_2000).2 (bothLoop_sound b_435_2400).2))))))

theorem b_436_0 : bothSeg evalE (oGrid.idx 436) (oGrid.dm 436) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 436) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  850004415439311275333656060896680543084561360766138609872061309555273967358⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_436_400 : bothSeg evalE (oGrid.idx 436) (oGrid.dm 436) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 436) oGrid.kl oGrid.kr 400 400 ⟨false,
  850004415439311275333656060896680543084561360766138609872061309555273967358⟩ ⟨false, 0⟩ ⟨false,
  1345594779131234220314278373145421524452048081722871346979761353697982818854⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_436_800 : bothSeg evalE (oGrid.idx 436) (oGrid.dm 436) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 436) oGrid.kl oGrid.kr 400 800 ⟨false,
  1345594779131234220314278373145421524452048081722871346979761353697982818854⟩ ⟨false, 0⟩ ⟨false,
  1474707404505251929377796043923420591565147819194712500656602441363075940082⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_436_1200 : bothSeg evalE (oGrid.idx 436) (oGrid.dm 436) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 436) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1474707404505251929377796043923420591565147819194712500656602441363075940082⟩ ⟨false, 0⟩ ⟨false,
  1399943031488636301624365170048130387980541699473092803141844481936737764692⟩ ⟨false,
  75759011378333681200464453403721592971895987138102708376375146901115598330⟩ = true := by
  decide +kernel

theorem b_436_1600 : bothSeg evalE (oGrid.idx 436) (oGrid.dm 436) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 436) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1399943031488636301624365170048130387980541699473092803141844481936737764692⟩ ⟨false,
  75759011378333681200464453403721592971895987138102708376375146901115598330⟩ ⟨false,
  1293580551801711806034005100555529625378859950003522082821996855946040027998⟩ ⟨false,
  182121491065258176790824522896322355573577736607673428696222772891813335024⟩ = true := by
  decide +kernel

theorem b_436_2000 : bothSeg evalE (oGrid.idx 436) (oGrid.dm 436) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 436) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1293580551801711806034005100555529625378859950003522082821996855946040027998⟩ ⟨false,
  182121491065258176790824522896322355573577736607673428696222772891813335024⟩ ⟨false,
  1295509232897897993039389728298527209132356289485764233068051844449534176462⟩ ⟨false,
  188689033129894253569080667481210904776245781406708123546808691917950995916⟩ = true := by
  decide +kernel

theorem b_436_2400 : bothLoop evalE (oGrid.idx 436) (oGrid.dm 436) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 436) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1295509232897897993039389728298527209132356289485764233068051844449534176462⟩ ⟨false,
  188689033129894253569080667481210904776245781406708123546808691917950995916⟩ = true := by
  decide +kernel

theorem o_row_436 : oGrid.row evalE 436 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_436_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_436_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_436_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_436_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_436_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_436_2000).1
    (bothLoop_sound b_436_2400).1))))))

theorem n_row_436 : nGrid.row evalE 436 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_436_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_436_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_436_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_436_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_436_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_436_2000).2 (bothLoop_sound b_436_2400).2))))))

theorem b_437_0 : bothSeg evalE (oGrid.idx 437) (oGrid.dm 437) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 437) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  845520819252590899794110574726070504382081249894013929866909553312136359492⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_437_400 : bothSeg evalE (oGrid.idx 437) (oGrid.dm 437) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 437) oGrid.kl oGrid.kr 400 400 ⟨false,
  845520819252590899794110574726070504382081249894013929866909553312136359492⟩ ⟨false, 0⟩ ⟨false,
  1338222555656600610600983184297165836023338800691021241055495359206718034468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_437_800 : bothSeg evalE (oGrid.idx 437) (oGrid.dm 437) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 437) oGrid.kl oGrid.kr 400 800 ⟨false,
  1338222555656600610600983184297165836023338800691021241055495359206718034468⟩ ⟨false, 0⟩ ⟨false,
  1466159707499397691973819268325451312329928725249181897378552088462481778528⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_437_1200 : bothSeg evalE (oGrid.idx 437) (oGrid.dm 437) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 437) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1466159707499397691973819268325451312329928725249181897378552088462481778528⟩ ⟨false, 0⟩ ⟨false,
  1390908387524613814508594558751081939674736142770616650988324753771511273692⟩ ⟨false,
  76209109191050666307009652551687592259005465105326528445009169861539078560⟩ = true := by
  decide +kernel

theorem b_437_1600 : bothSeg evalE (oGrid.idx 437) (oGrid.dm 437) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 437) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1390908387524613814508594558751081939674736142770616650988324753771511273692⟩ ⟨false,
  76209109191050666307009652551687592259005465105326528445009169861539078560⟩ ⟨false,
  1285098430862448982802007403780608320736914239630040847662889351663936454440⟩ ⟨false,
  182019065853215498013596807522161211196827368245902331770444571969113897812⟩ = true := by
  decide +kernel

theorem b_437_2000 : bothSeg evalE (oGrid.idx 437) (oGrid.dm 437) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 437) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1285098430862448982802007403780608320736914239630040847662889351663936454440⟩ ⟨false,
  182019065853215498013596807522161211196827368245902331770444571969113897812⟩ ⟨false,
  1287075477616914343894832042187490335989411200358295649960769107175351742166⟩ ⟨false,
  188555959919541007998435922774160184741393303268602524337117511567283850734⟩ = true := by
  decide +kernel

theorem b_437_2400 : bothLoop evalE (oGrid.idx 437) (oGrid.dm 437) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 437) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1287075477616914343894832042187490335989411200358295649960769107175351742166⟩ ⟨false,
  188555959919541007998435922774160184741393303268602524337117511567283850734⟩ = true := by
  decide +kernel

theorem o_row_437 : oGrid.row evalE 437 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_437_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_437_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_437_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_437_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_437_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_437_2000).1
    (bothLoop_sound b_437_2400).1))))))

theorem n_row_437 : nGrid.row evalE 437 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_437_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_437_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_437_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_437_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_437_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_437_2000).2 (bothLoop_sound b_437_2400).2))))))

theorem b_438_0 : bothSeg evalE (oGrid.idx 438) (oGrid.dm 438) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 438) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  841053474649797867400310703510216588351508303095128597631064171890812368862⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_438_400 : bothSeg evalE (oGrid.idx 438) (oGrid.dm 438) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 438) oGrid.kl oGrid.kr 400 400 ⟨false,
  841053474649797867400310703510216588351508303095128597631064171890812368862⟩ ⟨false, 0⟩ ⟨false,
  1330877017845099687679418969868078514424719038781696416968749803793929019308⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_438_800 : bothSeg evalE (oGrid.idx 438) (oGrid.dm 438) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 438) oGrid.kl oGrid.kr 400 800 ⟨false,
  1330877017845099687679418969868078514424719038781696416968749803793929019308⟩ ⟨false, 0⟩ ⟨false,
  1457643101676147397807846707189181788792397544159502019546846301739795488714⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_438_1200 : bothSeg evalE (oGrid.idx 438) (oGrid.dm 438) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 438) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1457643101676147397807846707189181788792397544159502019546846301739795488714⟩ ⟨false, 0⟩ ⟨false,
  1381909087425924820351151226557774166148015973429889795251312988859797743136⟩ ⟨false,
  76657072491013004614062298759987090523002256278691797682569164107259600432⟩ = true := by
  decide +kernel

theorem b_438_1600 : bothSeg evalE (oGrid.idx 438) (oGrid.dm 438) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 438) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1381909087425924820351151226557774166148015973429889795251312988859797743136⟩ ⟨false,
  76657072491013004614062298759987090523002256278691797682569164107259600432⟩ ⟨false,
  1276649904542155221606001363709993844952507278299043216047187008515118007572⟩ ⟨false,
  181916255374782603359212161607767411718510951409538376886695144451939335996⟩ = true := by
  decide +kernel

theorem b_438_2000 : bothSeg evalE (oGrid.idx 438) (oGrid.dm 438) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 438) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1276649904542155221606001363709993844952507278299043216047187008515118007572⟩ ⟨false,
  181916255374782603359212161607767411718510951409538376886695144451939335996⟩ ⟨false,
  1278676830707464695438827748884042901671892913832167903872294870957528577390⟩ ⟨false,
  188421318631330429870202317672585759428902921211800903496248328171931758182⟩ = true := by
  decide +kernel

theorem b_438_2400 : bothLoop evalE (oGrid.idx 438) (oGrid.dm 438) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 438) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1278676830707464695438827748884042901671892913832167903872294870957528577390⟩ ⟨false,
  188421318631330429870202317672585759428902921211800903496248328171931758182⟩ = true := by
  decide +kernel

theorem o_row_438 : oGrid.row evalE 438 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_438_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_438_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_438_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_438_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_438_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_438_2000).1
    (bothLoop_sound b_438_2400).1))))))

theorem n_row_438 : nGrid.row evalE 438 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_438_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_438_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_438_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_438_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_438_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_438_2000).2 (bothLoop_sound b_438_2400).2))))))

theorem b_439_0 : bothSeg evalE (oGrid.idx 439) (oGrid.dm 439) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 439) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  836602339909909496132508430486333289483641456735405228060646155833291046002⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_439_400 : bothSeg evalE (oGrid.idx 439) (oGrid.dm 439) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 439) oGrid.kl oGrid.kr 400 400 ⟨false,
  836602339909909496132508430486333289483641456735405228060646155833291046002⟩ ⟨false, 0⟩ ⟨false,
  1323558130102573129751989926220062345452702106542352356543369516441840508444⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_439_800 : bothSeg evalE (oGrid.idx 439) (oGrid.dm 439) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 439) oGrid.kl oGrid.kr 400 800 ⟨false,
  1323558130102573129751989926220062345452702106542352356543369516441840508444⟩ ⟨false, 0⟩ ⟨false,
  1449157397066897951165990326726886414246260686038609443333575276439053650772⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_439_1200 : bothSeg evalE (oGrid.idx 439) (oGrid.dm 439) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 439) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1449157397066897951165990326726886414246260686038609443333575276439053650772⟩ ⟨false, 0⟩ ⟨false,
  1372945130024509105894801858817348523407569011497098496131990100653460077572⟩ ⟨false,
  77102488739737295678296362690974452347715773768359085588576990220362044316⟩ = true := by
  decide +kernel

theorem b_439_1600 : bothSeg evalE (oGrid.idx 439) (oGrid.dm 439) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 439) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1372945130024509105894801858817348523407569011497098496131990100653460077572⟩ ⟨false,
  77102488739737295678296362690974452347715773768359085588576990220362044316⟩ ⟨false,
  1268234970423919641273470618349455463467674391968934642476319666076639517460⟩ ⟨false,
  181812648340326760299627603158867512287610393296522939244247424797182604428⟩ = true := by
  decide +kernel

theorem b_439_2000 : bothSeg evalE (oGrid.idx 439) (oGrid.dm 439) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 439) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1268234970423919641273470618349455463467674391968934642476319666076639517460⟩ ⟨false,
  181812648340326760299627603158867512287610393296522939244247424797182604428⟩ ⟨false,
  1270313330915798192721452643993636555661219663149827161484802287885078106692⟩ ⟨false,
  188284797948021523294239771203820441019248830330877290359105418679916571848⟩ = true := by
  decide +kernel

theorem b_439_2400 : bothLoop evalE (oGrid.idx 439) (oGrid.dm 439) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 439) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1270313330915798192721452643993636555661219663149827161484802287885078106692⟩ ⟨false,
  188284797948021523294239771203820441019248830330877290359105418679916571848⟩ = true := by
  decide +kernel

theorem o_row_439 : oGrid.row evalE 439 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_439_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_439_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_439_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_439_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_439_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_439_2000).1
    (bothLoop_sound b_439_2400).1))))))

theorem n_row_439 : nGrid.row evalE 439 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_439_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_439_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_439_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_439_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_439_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_439_2000).2 (bothLoop_sound b_439_2400).2))))))

theorem b_440_0 : bothSeg evalE (oGrid.idx 440) (oGrid.dm 440) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 440) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  832167369835229111360779578430819610986700992715500421402001912033056636594⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_440_400 : bothSeg evalE (oGrid.idx 440) (oGrid.dm 440) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 440) oGrid.kl oGrid.kr 400 400 ⟨false,
  832167369835229111360779578430819610986700992715500421402001912033056636594⟩ ⟨false, 0⟩ ⟨false,
  1316265781488182291926344381421775322778490957595037461068642629720072296244⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_440_800 : bothSeg evalE (oGrid.idx 440) (oGrid.dm 440) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 440) oGrid.kl oGrid.kr 400 800 ⟨false,
  1316265781488182291926344381421775322778490957595037461068642629720072296244⟩ ⟨false, 0⟩ ⟨false,
  1440702495428653572950457509343649495288766242739747403384048023594916338478⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_440_1200 : bothSeg evalE (oGrid.idx 440) (oGrid.dm 440) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 440) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1440702495428653572950457509343649495288766242739747403384048023594916338478⟩ ⟨false, 0⟩ ⟨false,
  1364016410449860092471718703565837649333801816164116015748874332694471152358⟩ ⟨false,
  77546419864017199334791374565933518829627649793327963261242536128603160834⟩ = true := by
  decide +kernel

theorem b_440_1600 : bothSeg evalE (oGrid.idx 440) (oGrid.dm 440) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 440) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1364016410449860092471718703565837649333801816164116015748874332694471152358⟩ ⟨false,
  77546419864017199334791374565933518829627649793327963261242536128603160834⟩ ⟨false,
  1259853555136390325831811770396506246918279760422905083699517228183538990114⟩ ⟨false,
  181709275177486965974698307735264921245149705534538895310599640639535323078⟩ = true := by
  decide +kernel

theorem b_440_2000 : bothSeg evalE (oGrid.idx 440) (oGrid.dm 440) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 440) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1259853555136390325831811770396506246918279760422905083699517228183538990114⟩ ⟨false,
  181709275177486965974698307735264921245149705534538895310599640639535323078⟩ ⟨false,
  1261984902764920122586445272889209649838429968247729680480790330887900093768⟩ ⟨false,
  188146551230804211982112959652500577866414923992196696502792307969429654444⟩ = true := by
  decide +kernel

theorem b_440_2400 : bothLoop evalE (oGrid.idx 440) (oGrid.dm 440) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 440) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1261984902764920122586445272889209649838429968247729680480790330887900093768⟩ ⟨false,
  188146551230804211982112959652500577866414923992196696502792307969429654444⟩ = true := by
  decide +kernel

theorem o_row_440 : oGrid.row evalE 440 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_440_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_440_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_440_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_440_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_440_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_440_2000).1
    (bothLoop_sound b_440_2400).1))))))

theorem n_row_440 : nGrid.row evalE 440 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_440_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_440_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_440_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_440_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_440_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_440_2000).2 (bothLoop_sound b_440_2400).2))))))

theorem b_441_0 : bothSeg evalE (oGrid.idx 441) (oGrid.dm 441) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 441) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  827748520098012174298812773222116573654932150151696034760461908167286225356⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_441_400 : bothSeg evalE (oGrid.idx 441) (oGrid.dm 441) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 441) oGrid.kl oGrid.kr 400 400 ⟨false,
  827748520098012174298812773222116573654932150151696034760461908167286225356⟩ ⟨false, 0⟩ ⟨false,
  1308999921476403998155236313736944287114999562905189394943081836706450230704⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_441_800 : bothSeg evalE (oGrid.idx 441) (oGrid.dm 441) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 441) oGrid.kl oGrid.kr 400 800 ⟨false,
  1308999921476403998155236313736944287114999562905189394943081836706450230704⟩ ⟨false, 0⟩ ⟨false,
  1432278270080201399291250821511899805188290278395847381749795309864985012300⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_441_1200 : bothSeg evalE (oGrid.idx 441) (oGrid.dm 441) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 441) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1432278270080201399291250821511899805188290278395847381749795309864985012300⟩ ⟨false, 0⟩ ⟨false,
  1355123054227678576832702274672938127779547981748730562653449201830641741850⟩ ⟨false,
  77988259357895083281676526272495582792900153727870343898099327309287220410⟩ = true := by
  decide +kernel

theorem b_441_1600 : bothSeg evalE (oGrid.idx 441) (oGrid.dm 441) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 441) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1355123054227678576832702274672938127779547981748730562653449201830641741850⟩ ⟨false,
  77988259357895083281676526272495582792900153727870343898099327309287220410⟩ ⟨false,
  1251505781964784834881602419905387239694467249936692473985967360173865999582⟩ ⟨false,
  181605531620788825232776381040046470877980885539908432565581168966062962678⟩ = true := by
  decide +kernel

theorem b_441_2000 : bothSeg evalE (oGrid.idx 441) (oGrid.dm 441) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 441) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1251505781964784834881602419905387239694467249936692473985967360173865999582⟩ ⟨false,
  181605531620788825232776381040046470877980885539908432565581168966062962678⟩ ⟨false,
  1253691722987720627794511900666276537520796709839087810227032634223071908098⟩ ⟨false,
  188006158748388557752601754046789009170046244554482508511541094592087001628⟩ = true := by
  decide +kernel

theorem b_441_2400 : bothLoop evalE (oGrid.idx 441) (oGrid.dm 441) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 441) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1253691722987720627794511900666276537520796709839087810227032634223071908098⟩ ⟨false,
  188006158748388557752601754046789009170046244554482508511541094592087001628⟩ = true := by
  decide +kernel

theorem o_row_441 : oGrid.row evalE 441 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_441_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_441_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_441_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_441_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_441_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_441_2000).1
    (bothLoop_sound b_441_2400).1))))))

theorem n_row_441 : nGrid.row evalE 441 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_441_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_441_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_441_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_441_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_441_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_441_2000).2 (bothLoop_sound b_441_2400).2))))))

theorem b_442_0 : bothSeg evalE (oGrid.idx 442) (oGrid.dm 442) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 442) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  823345748617943765731193614863614216978829009688083063786216717476996999416⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_442_400 : bothSeg evalE (oGrid.idx 442) (oGrid.dm 442) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 442) oGrid.kl oGrid.kr 400 400 ⟨false,
  823345748617943765731193614863614216978829009688083063786216717476996999416⟩ ⟨false, 0⟩ ⟨false,
  1301760484629573384821881167988765665165204422188371281208764008323011332112⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_442_800 : bothSeg evalE (oGrid.idx 442) (oGrid.dm 442) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 442) oGrid.kl oGrid.kr 400 800 ⟨false,
  1301760484629573384821881167988765665165204422188371281208764008323011332112⟩ ⟨false, 0⟩ ⟨false,
  1423884509789258974770766485697771120862575785714386051368388591177085007398⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_442_1200 : bothSeg evalE (oGrid.idx 442) (oGrid.dm 442) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 442) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1423884509789258974770766485697771120862575785714386051368388591177085007398⟩ ⟨false, 0⟩ ⟨false,
  1346264554663469525987199915399369678918409096945172382091899173502255117300⟩ ⟨false,
  78427534557166929808417117131327922577321563603642761395324980054195933598⟩ = true := by
  decide +kernel

theorem b_442_1600 : bothSeg evalE (oGrid.idx 442) (oGrid.dm 442) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 442) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1346264554663469525987199915399369678918409096945172382091899173502255117300⟩ ⟨false,
  78427534557166929808417117131327922577321563603642761395324980054195933598⟩ ⟨false,
  1243191132709953090102415753351018001124956111031676641252214181971087596742⟩ ⟨false,
  181500956510683365693201279179679600370774549517138502235009971585363454156⟩ = true := by
  decide +kernel

theorem b_442_2000 : bothSeg evalE (oGrid.idx 442) (oGrid.dm 442) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 442) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1243191132709953090102415753351018001124956111031676641252214181971087596742⟩ ⟨false,
  181500956510683365693201279179679600370774549517138502235009971585363454156⟩ ⟨false,
  1245433245662903071446766051700961457092330315630924518766386216567423411552⟩ ⟨false,
  187864156890516519988678181202035595504601122239593029953188550144196907702⟩ = true := by
  decide +kernel

theorem b_442_2400 : bothLoop evalE (oGrid.idx 442) (oGrid.dm 442) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 442) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1245433245662903071446766051700961457092330315630924518766386216567423411552⟩ ⟨false,
  187864156890516519988678181202035595504601122239593029953188550144196907702⟩ = true := by
  decide +kernel

theorem o_row_442 : oGrid.row evalE 442 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_442_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_442_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_442_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_442_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_442_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_442_2000).1
    (bothLoop_sound b_442_2400).1))))))

theorem n_row_442 : nGrid.row evalE 442 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_442_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_442_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_442_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_442_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_442_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_442_2000).2 (bothLoop_sound b_442_2400).2))))))

theorem b_443_0 : bothSeg evalE (oGrid.idx 443) (oGrid.dm 443) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 443) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  818959014507248145474139735742316112981850555023958043500882835362800023742⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_443_400 : bothSeg evalE (oGrid.idx 443) (oGrid.dm 443) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 443) oGrid.kl oGrid.kr 400 400 ⟨false,
  818959014507248145474139735742316112981850555023958043500882835362800023742⟩ ⟨false, 0⟩ ⟨false,
  1294547424551814699878037706645557072053751125232092700852942040339144055654⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_443_800 : bothSeg evalE (oGrid.idx 443) (oGrid.dm 443) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 443) oGrid.kl oGrid.kr 400 800 ⟨false,
  1294547424551814699878037706645557072053751125232092700852942040339144055654⟩ ⟨false, 0⟩ ⟨false,
  1415521098871461204102860762192194045839583362923145286385090616944602289516⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_443_1200 : bothSeg evalE (oGrid.idx 443) (oGrid.dm 443) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 443) oGrid.kl oGrid.kr 400 1200 ⟨false,
  1415521098871461204102860762192194045839583362923145286385090616944602289516⟩ ⟨false, 0⟩ ⟨false,
  1337441135767878573954850364168724105683856993292794608062536648639251564182⟩ ⟨false,
  78865179885756068257962952857928345611073985178793408702752345949652556420⟩ = true := by
  decide +kernel

theorem b_443_1600 : bothSeg evalE (oGrid.idx 443) (oGrid.dm 443) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 443) oGrid.kl oGrid.kr 400 1600 ⟨false,
  1337441135767878573954850364168724105683856993292794608062536648639251564182⟩ ⟨false,
  78865179885756068257962952857928345611073985178793408702752345949652556420⟩ ⟨false,
  1234909866763440536145004801086241503413555731586162328399358772140384965170⟩ ⟨false,
  181396448890194106067808515940410947881375246885425688365930222448519155432⟩ = true := by
  decide +kernel

theorem b_443_2000 : bothSeg evalE (oGrid.idx 443) (oGrid.dm 443) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 443) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1234909866763440536145004801086241503413555731586162328399358772140384965170⟩ ⟨false,
  181396448890194106067808515940410947881375246885425688365930222448519155432⟩ ⟨false,
  1237209758611818096871422975990300868257748575686974440350050729261366132666⟩ ⟨false,
  187720246016389085388388420243752177803607269939300258091322629260475515270⟩ = true := by
  decide +kernel

theorem b_443_2400 : bothLoop evalE (oGrid.idx 443) (oGrid.dm 443) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 443) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1237209758611818096871422975990300868257748575686974440350050729261366132666⟩ ⟨false,
  187720246016389085388388420243752177803607269939300258091322629260475515270⟩ = true := by
  decide +kernel

theorem o_row_443 : oGrid.row evalE 443 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_443_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_443_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_443_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_443_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_443_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_443_2000).1
    (bothLoop_sound b_443_2400).1))))))

theorem n_row_443 : nGrid.row evalE 443 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_443_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_443_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_443_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_443_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_443_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_443_2000).2 (bothLoop_sound b_443_2400).2))))))

end SandierSerfaty.CertData.Box
