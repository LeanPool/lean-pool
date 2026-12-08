/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 360–371

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_360_0 : bothSeg evalE (oGrid.idx 360) (oGrid.dm 360) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 360) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1241756988020517785629999441790837719646720962780979924657354776298649406368⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_360_400 : bothSeg evalE (oGrid.idx 360) (oGrid.dm 360) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 360) oGrid.kl oGrid.kr 400 400 ⟨false,
  1241756988020517785629999441790837719646720962780979924657354776298649406368⟩ ⟨false, 0⟩ ⟨false,
  1989274860550815686113196670143379485180177278148531537225465327921940460972⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_360_800 : bothSeg evalE (oGrid.idx 360) (oGrid.dm 360) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 360) oGrid.kl oGrid.kr 400 800 ⟨false,
  1989274860550815686113196670143379485180177278148531537225465327921940460972⟩ ⟨false, 0⟩ ⟨false,
  2221938456366044877241841865415360812938889993247516352777817155296527884758⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_360_1200 : bothSeg evalE (oGrid.idx 360) (oGrid.dm 360) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 360) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2221938456366044877241841865415360812938889993247516352777817155296527884758⟩ ⟨false, 0⟩ ⟨false,
  2191625327500324573712051606928598263793458386812648124260314360889581207272⟩ ⟨false,
  40214359224652784008628523277211181917533423018979587251852414535211906530⟩ = true := by
  decide +kernel

theorem b_360_1600 : bothSeg evalE (oGrid.idx 360) (oGrid.dm 360) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 360) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2191625327500324573712051606928598263793458386812648124260314360889581207272⟩ ⟨false,
  40214359224652784008628523277211181917533423018979587251852414535211906530⟩ ⟨false,
  2043152505734079989772123521396265829030908165901212071877461420953805591806⟩ ⟨false,
  188687180990897367948556608809543616680083643930415639634705354470987521996⟩ = true := by
  decide +kernel

theorem b_360_2000 : bothSeg evalE (oGrid.idx 360) (oGrid.dm 360) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 360) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2043152505734079989772123521396265829030908165901212071877461420953805591806⟩ ⟨false,
  188687180990897367948556608809543616680083643930415639634705354470987521996⟩ ⟨false,
  2042645797161972143613016927255429158142440538278226494749081608052057489960⟩ ⟨false,
  196438328932246781073574900138913010041140048441267909890099940965915795674⟩ = true := by
  decide +kernel

theorem b_360_2400 : bothLoop evalE (oGrid.idx 360) (oGrid.dm 360) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 360) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2042645797161972143613016927255429158142440538278226494749081608052057489960⟩ ⟨false,
  196438328932246781073574900138913010041140048441267909890099940965915795674⟩ = true := by
  decide +kernel

theorem o_row_360 : oGrid.row evalE 360 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_360_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_360_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_360_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_360_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_360_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_360_2000).1
    (bothLoop_sound b_360_2400).1))))))

theorem n_row_360 : nGrid.row evalE 360 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_360_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_360_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_360_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_360_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_360_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_360_2000).2 (bothLoop_sound b_360_2400).2))))))

theorem b_361_0 : bothSeg evalE (oGrid.idx 361) (oGrid.dm 361) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 361) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1235903636773326286875903968684178826336571170803395630229858952987204688170⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_361_400 : bothSeg evalE (oGrid.idx 361) (oGrid.dm 361) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 361) oGrid.kl oGrid.kr 400 400 ⟨false,
  1235903636773326286875903968684178826336571170803395630229858952987204688170⟩ ⟨false, 0⟩ ⟨false,
  1979667954702586627033047180022365936577951522788682102401895551933344276584⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_361_800 : bothSeg evalE (oGrid.idx 361) (oGrid.dm 361) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 361) oGrid.kl oGrid.kr 400 800 ⟨false,
  1979667954702586627033047180022365936577951522788682102401895551933344276584⟩ ⟨false, 0⟩ ⟨false,
  2210778392295789291854830895079419863122811133246241834898117080271397613394⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_361_1200 : bothSeg evalE (oGrid.idx 361) (oGrid.dm 361) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 361) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2210778392295789291854830895079419863122811133246241834898117080271397613394⟩ ⟨false, 0⟩ ⟨false,
  2179913393051677534100611868359237923860386404069904139286554279403358685556⟩ ⟨false,
  40568407101425325913283190481321168237373667707824030118457601755416684572⟩ = true := by
  decide +kernel

theorem b_361_1600 : bothSeg evalE (oGrid.idx 361) (oGrid.dm 361) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 361) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2179913393051677534100611868359237923860386404069904139286554279403358685556⟩ ⟨false,
  40568407101425325913283190481321168237373667707824030118457601755416684572⟩ ⟨false,
  2031863503013261956613480685256339348262710746254451011123613709568458585138⟩ ⟨false,
  188618297139840903400414373584219743835049325523277158281398171590316784990⟩ = true := by
  decide +kernel

theorem b_361_2000 : bothSeg evalE (oGrid.idx 361) (oGrid.dm 361) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 361) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2031863503013261956613480685256339348262710746254451011123613709568458585138⟩ ⟨false,
  188618297139840903400414373584219743835049325523277158281398171590316784990⟩ ⟨false,
  2031423395839350765376884750362837597467791468185951045905510829317850436046⟩ ⟨false,
  196317873553004142099348656866798160555608262812059768569686618323839328358⟩ = true := by
  decide +kernel

theorem b_361_2400 : bothLoop evalE (oGrid.idx 361) (oGrid.dm 361) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 361) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2031423395839350765376884750362837597467791468185951045905510829317850436046⟩ ⟨false,
  196317873553004142099348656866798160555608262812059768569686618323839328358⟩ = true := by
  decide +kernel

theorem o_row_361 : oGrid.row evalE 361 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_361_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_361_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_361_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_361_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_361_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_361_2000).1
    (bothLoop_sound b_361_2400).1))))))

theorem n_row_361 : nGrid.row evalE 361 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_361_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_361_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_361_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_361_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_361_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_361_2000).2 (bothLoop_sound b_361_2400).2))))))

theorem b_362_0 : bothSeg evalE (oGrid.idx 362) (oGrid.dm 362) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 362) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1230070141321517214084154366315731656817321337389613217592095655752506797254⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_362_400 : bothSeg evalE (oGrid.idx 362) (oGrid.dm 362) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 362) oGrid.kl oGrid.kr 400 400 ⟨false,
  1230070141321517214084154366315731656817321337389613217592095655752506797254⟩ ⟨false, 0⟩ ⟨false,
  1970093224162526039745085239723701088911457522120494429036563895091682440264⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_362_800 : bothSeg evalE (oGrid.idx 362) (oGrid.dm 362) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 362) oGrid.kl oGrid.kr 400 800 ⟨false,
  1970093224162526039745085239723701088911457522120494429036563895091682440264⟩ ⟨false, 0⟩ ⟨false,
  2199655784543132208349051106770349037326590644598574052954226264437472048300⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_362_1200 : bothSeg evalE (oGrid.idx 362) (oGrid.dm 362) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 362) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2199655784543132208349051106770349037326590644598574052954226264437472048300⟩ ⟨false, 0⟩ ⟨false,
  2168234451852824756034919982496876568197677457239577642475345117176933753690⟩ ⟨false,
  40929281970598419443533480241827023507012072595534185221797459230808429784⟩ = true := by
  decide +kernel

theorem b_362_1600 : bothSeg evalE (oGrid.idx 362) (oGrid.dm 362) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 362) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2168234451852824756034919982496876568197677457239577642475345117176933753690⟩ ⟨false,
  40929281970598419443533480241827023507012072595534185221797459230808429784⟩ ⟨false,
  2020614672083135477655113756414840341226569125991617561689006189377500647102⟩ ⟨false,
  188549061740287697823339706323863250478120403843494266008136387030241536372⟩ = true := by
  decide +kernel

theorem b_362_2000 : bothSeg evalE (oGrid.idx 362) (oGrid.dm 362) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 362) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2020614672083135477655113756414840341226569125991617561689006189377500647102⟩ ⟨false,
  188549061740287697823339706323863250478120403843494266008136387030241536372⟩ ⟨false,
  2020238999824232162982348720017809974906213490487589137645179419331011510174⟩ ⟨false,
  196199219705996974448316078824058842338002294513526226867434036804491543632⟩ = true := by
  decide +kernel

theorem b_362_2400 : bothLoop evalE (oGrid.idx 362) (oGrid.dm 362) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 362) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2020238999824232162982348720017809974906213490487589137645179419331011510174⟩ ⟨false,
  196199219705996974448316078824058842338002294513526226867434036804491543632⟩ = true := by
  decide +kernel

theorem o_row_362 : oGrid.row evalE 362 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_362_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_362_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_362_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_362_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_362_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_362_2000).1
    (bothLoop_sound b_362_2400).1))))))

theorem n_row_362 : nGrid.row evalE 362 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_362_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_362_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_362_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_362_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_362_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_362_2000).2 (bothLoop_sound b_362_2400).2))))))

theorem b_363_0 : bothSeg evalE (oGrid.idx 363) (oGrid.dm 363) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 363) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1224256452053686612308237554790969216526655149063901794825534334722674060952⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_363_400 : bothSeg evalE (oGrid.idx 363) (oGrid.dm 363) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 363) oGrid.kl oGrid.kr 400 400 ⟨false,
  1224256452053686612308237554790969216526655149063901794825534334722674060952⟩ ⟨false, 0⟩ ⟨false,
  1960550605027435711140784302923119075296224660764431665861903359666884128788⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_363_800 : bothSeg evalE (oGrid.idx 363) (oGrid.dm 363) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 363) oGrid.kl oGrid.kr 400 800 ⟨false,
  1960550605027435711140784302923119075296224660764431665861903359666884128788⟩ ⟨false, 0⟩ ⟨false,
  2188570613477332822644982255901103060424807200975656138835076884510816726212⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_363_1200 : bothSeg evalE (oGrid.idx 363) (oGrid.dm 363) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 363) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2188570613477332822644982255901103060424807200975656138835076884510816726212⟩ ⟨false, 0⟩ ⟨false,
  2156588434582286174973534511004244221957191121680856132236507245872555769466⟩ ⟨false,
  41296799637924504138324102387928513587374897802023219678039472972528923588⟩ = true := by
  decide +kernel

theorem b_363_1600 : bothSeg evalE (oGrid.idx 363) (oGrid.dm 363) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 363) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2156588434582286174973534511004244221957191121680856132236507245872555769466⟩ ⟨false,
  41296799637924504138324102387928513587374897802023219678039472972528923588⟩ ⟨false,
  2009405962745382923547046372235045534446015861451605416033922928759974869194⟩ ⟨false,
  188479271474827755564812241157127201098550158031273935880623790085109823860⟩ = true := by
  decide +kernel

theorem b_363_2000 : bothSeg evalE (oGrid.idx 363) (oGrid.dm 363) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 363) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2009405962745382923547046372235045534446015861451605416033922928759974869194⟩ ⟨false,
  188479271474827755564812241157127201098550158031273935880623790085109823860⟩ ⟨false,
  2009092616180364599023719707345691665127823009556045078305840490994876633622⟩ ⟨false,
  196082167715541739268817530438535704278427411570958548141506893305321151678⟩ = true := by
  decide +kernel

theorem b_363_2400 : bothLoop evalE (oGrid.idx 363) (oGrid.dm 363) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 363) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2009092616180364599023719707345691665127823009556045078305840490994876633622⟩ ⟨false,
  196082167715541739268817530438535704278427411570958548141506893305321151678⟩ = true := by
  decide +kernel

theorem o_row_363 : oGrid.row evalE 363 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_363_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_363_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_363_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_363_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_363_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_363_2000).1
    (bothLoop_sound b_363_2400).1))))))

theorem n_row_363 : nGrid.row evalE 363 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_363_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_363_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_363_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_363_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_363_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_363_2000).2 (bothLoop_sound b_363_2400).2))))))

theorem b_364_0 : bothSeg evalE (oGrid.idx 364) (oGrid.dm 364) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 364) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1218462519118570742745348570571078926414983821129978625653934093141159443782⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_364_400 : bothSeg evalE (oGrid.idx 364) (oGrid.dm 364) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 364) oGrid.kl oGrid.kr 400 400 ⟨false,
  1218462519118570742745348570571078926414983821129978625653934093141159443782⟩ ⟨false, 0⟩ ⟨false,
  1951040007178054120849453327542992200417659157899596297854536244337551542318⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_364_800 : bothSeg evalE (oGrid.idx 364) (oGrid.dm 364) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 364) oGrid.kl oGrid.kr 400 800 ⟨false,
  1951040007178054120849453327542992200417659157899596297854536244337551542318⟩ ⟨false, 0⟩ ⟨false,
  2177522683248799762375600166684158450196112395467800463004248303693514358528⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_364_1200 : bothSeg evalE (oGrid.idx 364) (oGrid.dm 364) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 364) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2177522683248799762375600166684158450196112395467800463004248303693514358528⟩ ⟨false, 0⟩ ⟨false,
  2144975428547680706902920075523294405949992374649885081083147224310053719490⟩ ⟨false,
  41670558287502171615095945693694082473964459920283039805830105452450713576⟩ = true := by
  decide +kernel

theorem b_364_1600 : bothSeg evalE (oGrid.idx 364) (oGrid.dm 364) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 364) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2144975428547680706902920075523294405949992374649885081083147224310053719490⟩ ⟨false,
  41670558287502171615095945693694082473964459920283039805830105452450713576⟩ ⟨false,
  1998237216925582466645469759226177967068555337076568960485181460715703552482⟩ ⟨false,
  188408769909600411872546261990810521355401497493599160403795869046800880584⟩ = true := by
  decide +kernel

theorem b_364_2000 : bothSeg evalE (oGrid.idx 364) (oGrid.dm 364) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 364) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1998237216925582466645469759226177967068555337076568960485181460715703552482⟩ ⟨false,
  188408769909600411872546261990810521355401497493599160403795869046800880584⟩ ⟨false,
  1997984113942094651915949365297386743175054866129066046095263246535218753628⟩ ⟨false,
  195966885400692935523150945442987120574058001819371959290893726387317999468⟩ = true := by
  decide +kernel

theorem b_364_2400 : bothLoop evalE (oGrid.idx 364) (oGrid.dm 364) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 364) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1997984113942094651915949365297386743175054866129066046095263246535218753628⟩ ⟨false,
  195966885400692935523150945442987120574058001819371959290893726387317999468⟩ = true := by
  decide +kernel

theorem o_row_364 : oGrid.row evalE 364 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_364_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_364_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_364_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_364_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_364_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_364_2000).1
    (bothLoop_sound b_364_2400).1))))))

theorem n_row_364 : nGrid.row evalE 364 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_364_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_364_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_364_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_364_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_364_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_364_2000).2 (bothLoop_sound b_364_2400).2))))))

theorem b_365_0 : bothSeg evalE (oGrid.idx 365) (oGrid.dm 365) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 365) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1212688290140903809877087359333843537528285042216805821391849245072202455400⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_365_400 : bothSeg evalE (oGrid.idx 365) (oGrid.dm 365) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 365) oGrid.kl oGrid.kr 400 400 ⟨false,
  1212688290140903809877087359333843537528285042216805821391849245072202455400⟩ ⟨false, 0⟩ ⟨false,
  1941561370876170350887197485760357795559202010174444884457234772723730362080⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_365_800 : bothSeg evalE (oGrid.idx 365) (oGrid.dm 365) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 365) oGrid.kl oGrid.kr 400 800 ⟨false,
  1941561370876170350887197485760357795559202010174444884457234772723730362080⟩ ⟨false, 0⟩ ⟨false,
  2166511955958607139914447620531483683968731139712713153386366355772316633586⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_365_1200 : bothSeg evalE (oGrid.idx 365) (oGrid.dm 365) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 365) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2166511955958607139914447620531483683968731139712713153386366355772316633586⟩ ⟨false, 0⟩ ⟨false,
  2133395446610542389962912135295895215120141138296876243375251574752958227598⟩ ⟨false,
  42050891172589770918592482085928961723585038253623897606062363032164737158⟩ = true := by
  decide +kernel

theorem b_365_1600 : bothSeg evalE (oGrid.idx 365) (oGrid.dm 365) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 365) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2133395446610542389962912135295895215120141138296876243375251574752958227598⟩ ⟨false,
  42050891172589770918592482085928961723585038253623897606062363032164737158⟩ ⟨false,
  1987108434572032320980552855158910531354027845159566612784293604734159633050⟩ ⟨false,
  188337903211099839900951762222913645489698331390933528197020333050963331706⟩ = true := by
  decide +kernel

theorem b_365_2000 : bothSeg evalE (oGrid.idx 365) (oGrid.dm 365) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 365) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1987108434572032320980552855158910531354027845159566612784293604734159633050⟩ ⟨false,
  188337903211099839900951762222913645489698331390933528197020333050963331706⟩ ⟨false,
  1986913529317332355172966705383294710895159411972921078612507279700862019140⟩ ⟨false,
  195853064965613742820935792158027235148100672099456058672891778039499402496⟩ = true := by
  decide +kernel

theorem b_365_2400 : bothLoop evalE (oGrid.idx 365) (oGrid.dm 365) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 365) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1986913529317332355172966705383294710895159411972921078612507279700862019140⟩ ⟨false,
  195853064965613742820935792158027235148100672099456058672891778039499402496⟩ = true := by
  decide +kernel

theorem o_row_365 : oGrid.row evalE 365 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_365_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_365_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_365_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_365_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_365_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_365_2000).1
    (bothLoop_sound b_365_2400).1))))))

theorem n_row_365 : nGrid.row evalE 365 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_365_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_365_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_365_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_365_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_365_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_365_2000).2 (bothLoop_sound b_365_2400).2))))))

theorem b_366_0 : bothSeg evalE (oGrid.idx 366) (oGrid.dm 366) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 366) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1206933709556589373211440441882138262091065896018940495758989789064700305106⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_366_400 : bothSeg evalE (oGrid.idx 366) (oGrid.dm 366) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 366) oGrid.kl oGrid.kr 400 400 ⟨false,
  1206933709556589373211440441882138262091065896018940495758989789064700305106⟩ ⟨false, 0⟩ ⟨false,
  1932114600090445168520460499812800642596175186177872817828658173664480060826⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_366_800 : bothSeg evalE (oGrid.idx 366) (oGrid.dm 366) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 366) oGrid.kl oGrid.kr 400 800 ⟨false,
  1932114600090445168520460499812800642596175186177872817828658173664480060826⟩ ⟨false, 0⟩ ⟨false,
  2155538387883647588866917024189001660910191062660067331327686297188664809028⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_366_1200 : bothSeg evalE (oGrid.idx 366) (oGrid.dm 366) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 366) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2155538387883647588866917024189001660910191062660067331327686297188664809028⟩ ⟨false, 0⟩ ⟨false,
  2121848658599473887445755819408781978935422353601295391702044217520818294880⟩ ⟨false,
  42437231381762647224914268443373875197216446141377006305812965512541878824⟩ = true := by
  decide +kernel

theorem b_366_1600 : bothSeg evalE (oGrid.idx 366) (oGrid.dm 366) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 366) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2121848658599473887445755819408781978935422353601295391702044217520818294880⟩ ⟨false,
  42437231381762647224914268443373875197216446141377006305812965512541878824⟩ ⟨false,
  1976019608062051997422803716708667007947657550140361688268337692345399546490⟩ ⟨false,
  188266281919184537247866371143488846184981249602310709739519490687960627214⟩ = true := by
  decide +kernel

theorem b_366_2000 : bothSeg evalE (oGrid.idx 366) (oGrid.dm 366) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 366) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1976019608062051997422803716708667007947657550140361688268337692345399546490⟩ ⟨false,
  188266281919184537247866371143488846184981249602310709739519490687960627214⟩ ⟨false,
  1975880892225268686845402850411170468942447305864171842788235951418878252978⟩ ⟨false,
  195740050614593431319566008103285205485778054422175879944540172737690765172⟩ = true := by
  decide +kernel

theorem b_366_2400 : bothLoop evalE (oGrid.idx 366) (oGrid.dm 366) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 366) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1975880892225268686845402850411170468942447305864171842788235951418878252978⟩ ⟨false,
  195740050614593431319566008103285205485778054422175879944540172737690765172⟩ = true := by
  decide +kernel

theorem o_row_366 : oGrid.row evalE 366 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_366_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_366_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_366_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_366_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_366_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_366_2000).1
    (bothLoop_sound b_366_2400).1))))))

theorem n_row_366 : nGrid.row evalE 366 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_366_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_366_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_366_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_366_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_366_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_366_2000).2 (bothLoop_sound b_366_2400).2))))))

theorem b_367_0 : bothSeg evalE (oGrid.idx 367) (oGrid.dm 367) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 367) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1201198726438461595261467451135097591768019935840105927456990586406394764912⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_367_400 : bothSeg evalE (oGrid.idx 367) (oGrid.dm 367) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 367) oGrid.kl oGrid.kr 400 400 ⟨false,
  1201198726438461595261467451135097591768019935840105927456990586406394764912⟩ ⟨false, 0⟩ ⟨false,
  1922699625841903423926856215941587705491011398579070341506105276177940238346⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_367_800 : bothSeg evalE (oGrid.idx 367) (oGrid.dm 367) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 367) oGrid.kl oGrid.kr 400 800 ⟨false,
  1922699625841903423926856215941587705491011398579070341506105276177940238346⟩ ⟨false, 0⟩ ⟨false,
  2144601843658157144424634905229222911602542479893436381695323214614027104984⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_367_1200 : bothSeg evalE (oGrid.idx 367) (oGrid.dm 367) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 367) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2144601843658157144424634905229222911602542479893436381695323214614027104984⟩ ⟨false, 0⟩ ⟨false,
  2110334899155198467300939290103254174077261782760349688977477458784762406368⟩ ⟨false,
  42829814520460947094785235081752784709617110080036404952609297675469116030⟩ = true := by
  decide +kernel

theorem b_367_1600 : bothSeg evalE (oGrid.idx 367) (oGrid.dm 367) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 367) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2110334899155198467300939290103254174077261782760349688977477458784762406368⟩ ⟨false,
  42829814520460947094785235081752784709617110080036404952609297675469116030⟩ ⟨false,
  1964970421795498709746441958150876804976471987250227133587202083852181305280⟩ ⟨false,
  188194291880160704649282567034130153810406905590158960342884672608050217118⟩ = true := by
  decide +kernel

theorem b_367_2000 : bothSeg evalE (oGrid.idx 367) (oGrid.dm 367) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 367) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1964970421795498709746441958150876804976471987250227133587202083852181305280⟩ ⟨false,
  188194291880160704649282567034130153810406905590158960342884672608050217118⟩ ⟨false,
  1964885939119156779682171135467310938523869595750722319050019045199272426348⟩ ⟨false,
  195629260616856822901067571469900245633746828893741780851523357419268582170⟩ = true := by
  decide +kernel

theorem b_367_2400 : bothLoop evalE (oGrid.idx 367) (oGrid.dm 367) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 367) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1964885939119156779682171135467310938523869595750722319050019045199272426348⟩ ⟨false,
  195629260616856822901067571469900245633746828893741780851523357419268582170⟩ = true := by
  decide +kernel

theorem o_row_367 : oGrid.row evalE 367 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_367_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_367_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_367_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_367_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_367_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_367_2000).1
    (bothLoop_sound b_367_2400).1))))))

theorem n_row_367 : nGrid.row evalE 367 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_367_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_367_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_367_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_367_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_367_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_367_2000).2 (bothLoop_sound b_367_2400).2))))))

theorem b_368_0 : bothSeg evalE (oGrid.idx 368) (oGrid.dm 368) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 368) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1195483289002925585539256446863562443809954665150528771872854507877301007954⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_368_400 : bothSeg evalE (oGrid.idx 368) (oGrid.dm 368) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 368) oGrid.kl oGrid.kr 400 400 ⟨false,
  1195483289002925585539256446863562443809954665150528771872854507877301007954⟩ ⟨false, 0⟩ ⟨false,
  1913316357208896734041398909961491400055845489832474622136006795850120082282⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_368_800 : bothSeg evalE (oGrid.idx 368) (oGrid.dm 368) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 368) oGrid.kl oGrid.kr 400 800 ⟨false,
  1913316357208896734041398909961491400055845489832474622136006795850120082282⟩ ⟨false, 0⟩ ⟨false,
  2133702212121457329875792253421339423465949836917954000400352841910573293268⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_368_1200 : bothSeg evalE (oGrid.idx 368) (oGrid.dm 368) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 368) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2133702212121457329875792253421339423465949836917954000400352841910573293268⟩ ⟨false, 0⟩ ⟨false,
  2098854344177803016120554597929696311841775326054976416940763457706048783426⟩ ⟨false,
  43228438080644828643579120165011901011693951994699950848390251059047591022⟩ = true := by
  decide +kernel

theorem b_368_1600 : bothSeg evalE (oGrid.idx 368) (oGrid.dm 368) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 368) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2098854344177803016120554597929696311841775326054976416940763457706048783426⟩ ⟨false,
  43228438080644828643579120165011901011693951994699950848390251059047591022⟩ ⟨false,
  1953960970470420148982163917094889010125051706918716144241445526045974108882⟩ ⟨false,
  188121811788027695781969800999819202728417571130960223547708182719122265566⟩ = true := by
  decide +kernel

theorem b_368_2000 : bothSeg evalE (oGrid.idx 368) (oGrid.dm 368) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 368) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1953960970470420148982163917094889010125051706918716144241445526045974108882⟩ ⟨false,
  188121811788027695781969800999819202728417571130960223547708182719122265566⟩ ⟨false,
  1953928803185193236821534857075663809424648457037432666386989792541577379506⟩ ⟨false,
  195519924213083135285667480218165202018293582606213986690873930221224810198⟩ = true := by
  decide +kernel

theorem b_368_2400 : bothLoop evalE (oGrid.idx 368) (oGrid.dm 368) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 368) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1953928803185193236821534857075663809424648457037432666386989792541577379506⟩ ⟨false,
  195519924213083135285667480218165202018293582606213986690873930221224810198⟩ = true := by
  decide +kernel

theorem o_row_368 : oGrid.row evalE 368 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_368_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_368_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_368_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_368_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_368_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_368_2000).1
    (bothLoop_sound b_368_2400).1))))))

theorem n_row_368 : nGrid.row evalE 368 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_368_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_368_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_368_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_368_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_368_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_368_2000).2 (bothLoop_sound b_368_2400).2))))))

theorem b_369_0 : bothSeg evalE (oGrid.idx 369) (oGrid.dm 369) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 369) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1189787351086102117094307046463058957172145086777694471333678853457324981720⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_369_400 : bothSeg evalE (oGrid.idx 369) (oGrid.dm 369) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 369) oGrid.kl oGrid.kr 400 400 ⟨false,
  1189787351086102117094307046463058957172145086777694471333678853457324981720⟩ ⟨false, 0⟩ ⟨false,
  1903964746663157921531886391112091696915333540539426419781495193282341787840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_369_800 : bothSeg evalE (oGrid.idx 369) (oGrid.dm 369) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 369) oGrid.kl oGrid.kr 400 800 ⟨false,
  1903964746663157921531886391112091696915333540539426419781495193282341787840⟩ ⟨false, 0⟩ ⟨false,
  2122839504447194254836810446315151478020845231761726524784727184739347826576⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_369_1200 : bothSeg evalE (oGrid.idx 369) (oGrid.dm 369) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 369) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2122839504447194254836810446315151478020845231761726524784727184739347826576⟩ ⟨false, 0⟩ ⟨false,
  2087406952990532132321100298871413306983845895640860785645756532935671561460⟩ ⟨false,
  43633178183947196133990046374407556268066536903067427260903829051690297934⟩ = true := by
  decide +kernel

theorem b_369_1600 : bothSeg evalE (oGrid.idx 369) (oGrid.dm 369) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 369) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2087406952990532132321100298871413306983845895640860785645756532935671561460⟩ ⟨false,
  43633178183947196133990046374407556268066536903067427260903829051690297934⟩ ⟨false,
  1942991020980620194387191091767926274538778569619190319509020014708215278030⟩ ⟨false,
  188049110193859134067899253477894588713133862924737893397640347279146581364⟩ = true := by
  decide +kernel

theorem b_369_2000 : bothSeg evalE (oGrid.idx 369) (oGrid.dm 369) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 369) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1942991020980620194387191091767926274538778569619190319509020014708215278030⟩ ⟨false,
  188049110193859134067899253477894588713133862924737893397640347279146581364⟩ ⟨false,
  1943009271442623704137798556038122533945703782626811308340557612748706946226⟩ ⟨false,
  195411854680282324876670260753218891183566338288765816156151075447611612454⟩ = true := by
  decide +kernel

theorem b_369_2400 : bothLoop evalE (oGrid.idx 369) (oGrid.dm 369) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 369) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1943009271442623704137798556038122533945703782626811308340557612748706946226⟩ ⟨false,
  195411854680282324876670260753218891183566338288765816156151075447611612454⟩ = true := by
  decide +kernel

theorem o_row_369 : oGrid.row evalE 369 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_369_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_369_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_369_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_369_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_369_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_369_2000).1
    (bothLoop_sound b_369_2400).1))))))

theorem n_row_369 : nGrid.row evalE 369 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_369_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_369_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_369_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_369_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_369_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_369_2000).2 (bothLoop_sound b_369_2400).2))))))

theorem b_370_0 : bothSeg evalE (oGrid.idx 370) (oGrid.dm 370) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 370) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1184110860231934255317445014880123765535707751851764546313753341603690393624⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_370_400 : bothSeg evalE (oGrid.idx 370) (oGrid.dm 370) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 370) oGrid.kl oGrid.kr 400 400 ⟨false,
  1184110860231934255317445014880123765535707751851764546313753341603690393624⟩ ⟨false, 0⟩ ⟨false,
  1894644691623556021082314335023463775639471037857922509419906411429475958488⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_370_800 : bothSeg evalE (oGrid.idx 370) (oGrid.dm 370) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 370) oGrid.kl oGrid.kr 400 800 ⟨false,
  1894644691623556021082314335023463775639471037857922509419906411429475958488⟩ ⟨false, 0⟩ ⟨false,
  2112013589220239968983752216109943939156126731315164443029407639200952515820⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_370_1200 : bothSeg evalE (oGrid.idx 370) (oGrid.dm 370) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 370) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2112013589220239968983752216109943939156126731315164443029407639200952515820⟩ ⟨false, 0⟩ ⟨false,
  2075992618056514532763024781486109415540551682051267584688283323274530888976⟩ ⟨false,
  44043589801945774287990001916073824001723036671820900835168733492404990940⟩ = true := by
  decide +kernel

theorem b_370_1600 : bothSeg evalE (oGrid.idx 370) (oGrid.dm 370) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 370) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2075992618056514532763024781486109415540551682051267584688283323274530888976⟩ ⟨false,
  44043589801945774287990001916073824001723036671820900835168733492404990940⟩ ⟨false,
  1932060517223024238122111596329998207831708488818655690248724287170471728848⟩ ⟨false,
  187975690635436068928903187072185031710566229904432795274727769596464151068⟩ = true := by
  decide +kernel

theorem b_370_2000 : bothSeg evalE (oGrid.idx 370) (oGrid.dm 370) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 370) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1932060517223024238122111596329998207831708488818655690248724287170471728848⟩ ⟨false,
  187975690635436068928903187072185031710566229904432795274727769596464151068⟩ ⟨false,
  1932127357216982586560523132969447330815060221294717219019660874549298539700⟩ ⟨false,
  195305614383069495322962232122695246694365249109355283485605975369517147288⟩ = true := by
  decide +kernel

theorem b_370_2400 : bothLoop evalE (oGrid.idx 370) (oGrid.dm 370) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 370) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1932127357216982586560523132969447330815060221294717219019660874549298539700⟩ ⟨false,
  195305614383069495322962232122695246694365249109355283485605975369517147288⟩ = true := by
  decide +kernel

theorem o_row_370 : oGrid.row evalE 370 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_370_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_370_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_370_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_370_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_370_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_370_2000).1
    (bothLoop_sound b_370_2400).1))))))

theorem n_row_370 : nGrid.row evalE 370 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_370_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_370_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_370_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_370_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_370_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_370_2000).2 (bothLoop_sound b_370_2400).2))))))

theorem b_371_0 : bothSeg evalE (oGrid.idx 371) (oGrid.dm 371) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 371) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1178453765138974707134935764069905739587127968932271288045929337314321446678⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_371_400 : bothSeg evalE (oGrid.idx 371) (oGrid.dm 371) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 371) oGrid.kl oGrid.kr 400 400 ⟨false,
  1178453765138974707134935764069905739587127968932271288045929337314321446678⟩ ⟨false, 0⟩ ⟨false,
  1885356133800492707049471738904574207208808759419316006570796984107877761992⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_371_800 : bothSeg evalE (oGrid.idx 371) (oGrid.dm 371) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 371) oGrid.kl oGrid.kr 400 800 ⟨false,
  1885356133800492707049471738904574207208808759419316006570796984107877761992⟩ ⟨false, 0⟩ ⟨false,
  2101224291154232998302823501610383715011112856854895609957543374715106597502⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_371_1200 : bothSeg evalE (oGrid.idx 371) (oGrid.dm 371) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 371) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2101224291154232998302823501610383715011112856854895609957543374715106597502⟩ ⟨false, 0⟩ ⟨false,
  2064611740300539628396782240682526879376762066431109763038551985000470421244⟩ ⟨false,
  44459197274123837481608981833636994472298291666056246571725947016565914376⟩ = true := by
  decide +kernel

theorem b_371_1600 : bothSeg evalE (oGrid.idx 371) (oGrid.dm 371) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 371) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2064611740300539628396782240682526879376762066431109763038551985000470421244⟩ ⟨false,
  44459197274123837481608981833636994472298291666056246571725947016565914376⟩ ⟨false,
  1921169538912093881807332335933977811375393743407196355373999063889477386036⟩ ⟨false,
  187901398662569584071058886582186062473666614689969654236278868127558949584⟩ = true := by
  decide +kernel

theorem b_371_2000 : bothSeg evalE (oGrid.idx 371) (oGrid.dm 371) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 371) oGrid.kl oGrid.kr 400 2000 ⟨false,
  1921169538912093881807332335933977811375393743407196355373999063889477386036⟩ ⟨false,
  187901398662569584071058886582186062473666614689969654236278868127558949584⟩ ⟨false,
  1921283191932904403379276364481887399896268798688163789148124346457130973608⟩ ⟨false,
  195199823760905195739249464099887578461214424681139582802885926988324299072⟩ = true := by
  decide +kernel

theorem b_371_2400 : bothLoop evalE (oGrid.idx 371) (oGrid.dm 371) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 371) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  1921283191932904403379276364481887399896268798688163789148124346457130973608⟩ ⟨false,
  195199823760905195739249464099887578461214424681139582802885926988324299072⟩ = true := by
  decide +kernel

theorem o_row_371 : oGrid.row evalE 371 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_371_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_371_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_371_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_371_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_371_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_371_2000).1
    (bothLoop_sound b_371_2400).1))))))

theorem n_row_371 : nGrid.row evalE 371 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_371_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_371_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_371_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_371_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_371_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_371_2000).2 (bothLoop_sound b_371_2400).2))))))

end SandierSerfaty.CertData.Box
