/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 252–263

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_252_0 : bothSeg evalE (oGrid.idx 252) (oGrid.dm 252) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 252) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2002843177922191863070474714652293934991062439740006349658508962911081859516⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_252_400 : bothSeg evalE (oGrid.idx 252) (oGrid.dm 252) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 252) oGrid.kl oGrid.kr 400 400 ⟨false,
  2002843177922191863070474714652293934991062439740006349658508962911081859516⟩ ⟨false, 0⟩ ⟨false,
  3234068685042042411380045775415121231019802066691307110857624269300441577774⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_252_800 : bothSeg evalE (oGrid.idx 252) (oGrid.dm 252) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 252) oGrid.kl oGrid.kr 400 800 ⟨false,
  3234068685042042411380045775415121231019802066691307110857624269300441577774⟩ ⟨false, 0⟩ ⟨false,
  3667118351037368256599769542256005229132796890912053289051291960354956276850⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_252_1200 : bothSeg evalE (oGrid.idx 252) (oGrid.dm 252) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 252) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3667118351037368256599769542256005229132796890912053289051291960354956276850⟩ ⟨false, 0⟩ ⟨false,
  3677084254624625984758472664546935094952179441046109909576871920624028191898⟩ ⟨false,
  34706636093783342530305279506749294511558075788675165719295793920948805676⟩ = true := by
  decide +kernel

theorem b_252_1600 : bothSeg evalE (oGrid.idx 252) (oGrid.dm 252) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 252) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3677084254624625984758472664546935094952179441046109909576871920624028191898⟩ ⟨false,
  34706636093783342530305279506749294511558075788675165719295793920948805676⟩ ⟨false,
  3519536717828093825680499761448538894216457182625271860007154245549035557398⟩ ⟨false,
  192639961151398020551291636731879859762925473653928797780863897507082013008⟩ = true := by
  decide +kernel

theorem b_252_2000 : bothSeg evalE (oGrid.idx 252) (oGrid.dm 252) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 252) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3519536717828093825680499761448538894216457182625271860007154245549035557398⟩ ⟨false,
  192639961151398020551291636731879859762925473653928797780863897507082013008⟩ ⟨false,
  3499405392218016166872306595749268644450257221966469128551492145244765028542⟩ ⟨false,
  214875563529955254718751287690201740778959658600194443061002361178860885088⟩ = true := by
  decide +kernel

theorem b_252_2400 : bothLoop evalE (oGrid.idx 252) (oGrid.dm 252) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 252) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3499405392218016166872306595749268644450257221966469128551492145244765028542⟩ ⟨false,
  214875563529955254718751287690201740778959658600194443061002361178860885088⟩ = true := by
  decide +kernel

theorem o_row_252 : oGrid.row evalE 252 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_252_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_252_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_252_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_252_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_252_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_252_2000).1
    (bothLoop_sound b_252_2400).1))))))

theorem n_row_252 : nGrid.row evalE 252 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_252_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_252_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_252_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_252_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_252_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_252_2000).2 (bothLoop_sound b_252_2400).2))))))

theorem b_253_0 : bothSeg evalE (oGrid.idx 253) (oGrid.dm 253) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 253) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1994508910831639464097075521758482527820634292710929311862278242915458406940⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_253_400 : bothSeg evalE (oGrid.idx 253) (oGrid.dm 253) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 253) oGrid.kl oGrid.kr 400 400 ⟨false,
  1994508910831639464097075521758482527820634292710929311862278242915458406940⟩ ⟨false, 0⟩ ⟨false,
  3220490609047331958466221618551023167974083712521701010512966450559485721858⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_253_800 : bothSeg evalE (oGrid.idx 253) (oGrid.dm 253) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 253) oGrid.kl oGrid.kr 400 800 ⟨false,
  3220490609047331958466221618551023167974083712521701010512966450559485721858⟩ ⟨false, 0⟩ ⟨false,
  3651375208148998629397529002734836788202911554858525418190808878661623299962⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_253_1200 : bothSeg evalE (oGrid.idx 253) (oGrid.dm 253) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 253) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3651375208148998629397529002734836788202911554858525418190808878661623299962⟩ ⟨false, 0⟩ ⟨false,
  3660874117418635624400310933429182504258335612181612648819327226468125751614⟩ ⟨false,
  34716894029745002180720910007320815472480358697828981798779907112956243170⟩ = true := by
  decide +kernel

theorem b_253_1600 : bothSeg evalE (oGrid.idx 253) (oGrid.dm 253) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 253) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3660874117418635624400310933429182504258335612181612648819327226468125751614⟩ ⟨false,
  34716894029745002180720910007320815472480358697828981798779907112956243170⟩ ⟨false,
  3503338007848733874468272712078138193078228019461619250669376252913524746778⟩ ⟨false,
  192639878464046507867623587384044746320017292751019178514982157533776802380⟩ = true := by
  decide +kernel

theorem b_253_2000 : bothSeg evalE (oGrid.idx 253) (oGrid.dm 253) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 253) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3503338007848733874468272712078138193078228019461619250669376252913524746778⟩ ⟨false,
  192639878464046507867623587384044746320017292751019178514982157533776802380⟩ ⟨false,
  3483452317789586088688364624156858533168054605724640096684495620023121344044⟩ ⟨false,
  214686855674179455190264224280172317335074708110513207200483224403655339626⟩ = true := by
  decide +kernel

theorem b_253_2400 : bothLoop evalE (oGrid.idx 253) (oGrid.dm 253) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 253) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3483452317789586088688364624156858533168054605724640096684495620023121344044⟩ ⟨false,
  214686855674179455190264224280172317335074708110513207200483224403655339626⟩ = true := by
  decide +kernel

theorem o_row_253 : oGrid.row evalE 253 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_253_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_253_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_253_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_253_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_253_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_253_2000).1
    (bothLoop_sound b_253_2400).1))))))

theorem n_row_253 : nGrid.row evalE 253 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_253_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_253_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_253_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_253_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_253_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_253_2000).2 (bothLoop_sound b_253_2400).2))))))

theorem b_254_0 : bothSeg evalE (oGrid.idx 254) (oGrid.dm 254) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 254) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1986200988061145349017697647515200249170308301592391336970572567222086204356⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_254_400 : bothSeg evalE (oGrid.idx 254) (oGrid.dm 254) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 254) oGrid.kl oGrid.kr 400 400 ⟨false,
  1986200988061145349017697647515200249170308301592391336970572567222086204356⟩ ⟨false, 0⟩ ⟨false,
  3206954182635768867287313234661907341741991018194327483017167167646261347880⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_254_800 : bothSeg evalE (oGrid.idx 254) (oGrid.dm 254) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 254) oGrid.kl oGrid.kr 400 800 ⟨false,
  3206954182635768867287313234661907341741991018194327483017167167646261347880⟩ ⟨false, 0⟩ ⟨false,
  3635679733840769380649869897346994236724366456154520373429922266663868800976⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_254_1200 : bothSeg evalE (oGrid.idx 254) (oGrid.dm 254) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 254) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3635679733840769380649869897346994236724366456154520373429922266663868800976⟩ ⟨false, 0⟩ ⟨false,
  3644719740641291525975833671762371826959297988673780134996498612218279327170⟩ ⟨false,
  34721591070633399798491139085234148900323431626884333569199668229877262192⟩ = true := by
  decide +kernel

theorem b_254_1600 : bothSeg evalE (oGrid.idx 254) (oGrid.dm 254) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 254) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3644719740641291525975833671762371826959297988673780134996498612218279327170⟩ ⟨false,
  34721591070633399798491139085234148900323431626884333569199668229877262192⟩ ⟨false,
  3487190400337294719402188456671351023605827019777312208948149879782226054066⟩ ⟨false,
  192638859560488771189837886766771956414805076275072804277958405895185050412⟩ = true := by
  decide +kernel

theorem b_254_2000 : bothSeg evalE (oGrid.idx 254) (oGrid.dm 254) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 254) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3487190400337294719402188456671351023605827019777312208948149879782226054066⟩ ⟨false,
  192638859560488771189837886766771956414805076275072804277958405895185050412⟩ ⟨false,
  3467550325382548180427041564656704380044675065423938527693062911767126502994⟩ ⟨false,
  214498212320061244267563206074614792997464787466722243442178229753971318764⟩ = true := by
  decide +kernel

theorem b_254_2400 : bothLoop evalE (oGrid.idx 254) (oGrid.dm 254) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 254) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3467550325382548180427041564656704380044675065423938527693062911767126502994⟩ ⟨false,
  214498212320061244267563206074614792997464787466722243442178229753971318764⟩ = true := by
  decide +kernel

theorem o_row_254 : oGrid.row evalE 254 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_254_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_254_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_254_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_254_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_254_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_254_2000).1
    (bothLoop_sound b_254_2400).1))))))

theorem n_row_254 : nGrid.row evalE 254 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_254_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_254_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_254_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_254_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_254_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_254_2000).2 (bothLoop_sound b_254_2400).2))))))

theorem b_255_0 : bothSeg evalE (oGrid.idx 255) (oGrid.dm 255) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 255) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1977919329705685866887076759611651547870101382418312679008805216226988638864⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_255_400 : bothSeg evalE (oGrid.idx 255) (oGrid.dm 255) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 255) oGrid.kl oGrid.kr 400 400 ⟨false,
  1977919329705685866887076759611651547870101382418312679008805216226988638864⟩ ⟨false, 0⟩ ⟨false,
  3193459283764309293249532066879713801519903298955565985080206167056792649188⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_255_800 : bothSeg evalE (oGrid.idx 255) (oGrid.dm 255) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 255) oGrid.kl oGrid.kr 400 800 ⟨false,
  3193459283764309293249532066879713801519903298955565985080206167056792649188⟩ ⟨false, 0⟩ ⟨false,
  3620031761656307701209128561858652782108577351358217298409312846236309519120⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_255_1200 : bothSeg evalE (oGrid.idx 255) (oGrid.dm 255) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 255) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3620031761656307701209128561858652782108577351358217298409312846236309519120⟩ ⟨false, 0⟩ ⟨false,
  3628620751020065403829801693962757840620291402093217836567762103526501598718⟩ ⟨false,
  34720902074559993175058200505557260760666341504701501323696517351942170510⟩ = true := by
  decide +kernel

theorem b_255_1600 : bothSeg evalE (oGrid.idx 255) (oGrid.dm 255) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 255) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3628620751020065403829801693962757840620291402093217836567762103526501598718⟩ ⟨false,
  34720902074559993175058200505557260760666341504701501323696517351942170510⟩ ⟨false,
  3471093549107653845905293184350676976361408581366642410162322032760516290008⟩ ⟨false,
  192637074911870635858335099240952864717009334053205460751303962526266422060⟩ = true := by
  decide +kernel

theorem b_255_2000 : bothSeg evalE (oGrid.idx 255) (oGrid.dm 255) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 255) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3471093549107653845905293184350676976361408581366642410162322032760516290008⟩ ⟨false,
  192637074911870635858335099240952864717009334053205460751303962526266422060⟩ ⟨false,
  3451699071209786937469003620966477992366487479709468810711410464024839718118⟩ ⟨false,
  214309809109100791458056503913652987307204978017140523841944584004635668544⟩ = true := by
  decide +kernel

theorem b_255_2400 : bothLoop evalE (oGrid.idx 255) (oGrid.dm 255) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 255) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3451699071209786937469003620966477992366487479709468810711410464024839718118⟩ ⟨false,
  214309809109100791458056503913652987307204978017140523841944584004635668544⟩ = true := by
  decide +kernel

theorem o_row_255 : oGrid.row evalE 255 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_255_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_255_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_255_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_255_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_255_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_255_2000).1
    (bothLoop_sound b_255_2400).1))))))

theorem n_row_255 : nGrid.row evalE 255 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_255_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_255_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_255_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_255_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_255_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_255_2000).2 (bothLoop_sound b_255_2400).2))))))

theorem b_256_0 : bothSeg evalE (oGrid.idx 256) (oGrid.dm 256) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 256) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1969663851081441823111113160674182090718016160725701195301741977242033888098⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_256_400 : bothSeg evalE (oGrid.idx 256) (oGrid.dm 256) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 256) oGrid.kl oGrid.kr 400 400 ⟨false,
  1969663851081441823111113160674182090718016160725701195301741977242033888098⟩ ⟨false, 0⟩ ⟨false,
  3180005816834709866965402196642770456230083569031825866883208591667274521392⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_256_800 : bothSeg evalE (oGrid.idx 256) (oGrid.dm 256) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 256) oGrid.kl oGrid.kr 400 800 ⟨false,
  3180005816834709866965402196642770456230083569031825866883208591667274521392⟩ ⟨false, 0⟩ ⟨false,
  3604431223215774082240369639359423100885016743624391751506719407168611160950⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_256_1200 : bothSeg evalE (oGrid.idx 256) (oGrid.dm 256) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 256) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3604431223215774082240369639359423100885016743624391751506719407168611160950⟩ ⟨false, 0⟩ ⟨false,
  3612576997552544771110612797294264801604004565098553826290086899476607592988⟩ ⟨false,
  34714937758242225196080433269119836019663765525513494113926341646530424570⟩ = true := by
  decide +kernel

theorem b_256_1600 : bothSeg evalE (oGrid.idx 256) (oGrid.dm 256) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 256) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3612576997552544771110612797294264801604004565098553826290086899476607592988⟩ ⟨false,
  34714937758242225196080433269119836019663765525513494113926341646530424570⟩ ⟨false,
  3455047393344666622342889604582123794388408536336556162874390365238271064876⟩ ⟨false,
  192634569659743408885426127826230543349959591650824727596138356707399690996⟩ = true := by
  decide +kernel

theorem b_256_2000 : bothSeg evalE (oGrid.idx 256) (oGrid.dm 256) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 256) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3455047393344666622342889604582123794388408536336556162874390365238271064876⟩ ⟨false,
  192634569659743408885426127826230543349959591650824727596138356707399690996⟩ ⟨false,
  3435898430892235242093112686876739690615230246872627963310444446065080605460⟩ ⟨false,
  214121491869747821374268357307189723880232119771220640868405396113201831470⟩ = true := by
  decide +kernel

theorem b_256_2400 : bothLoop evalE (oGrid.idx 256) (oGrid.dm 256) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 256) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3435898430892235242093112686876739690615230246872627963310444446065080605460⟩ ⟨false,
  214121491869747821374268357307189723880232119771220640868405396113201831470⟩ = true := by
  decide +kernel

theorem o_row_256 : oGrid.row evalE 256 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_256_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_256_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_256_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_256_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_256_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_256_2000).1
    (bothLoop_sound b_256_2400).1))))))

theorem n_row_256 : nGrid.row evalE 256 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_256_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_256_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_256_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_256_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_256_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_256_2000).2 (bothLoop_sound b_256_2400).2))))))

theorem b_257_0 : bothSeg evalE (oGrid.idx 257) (oGrid.dm 257) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 257) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1961434487128066101849574927277175840798075917551167748952903290622461842844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_257_400 : bothSeg evalE (oGrid.idx 257) (oGrid.dm 257) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 257) oGrid.kl oGrid.kr 400 400 ⟨false,
  1961434487128066101849574927277175840798075917551167748952903290622461842844⟩ ⟨false, 0⟩ ⟨false,
  3166593677453794041995784393555914652589022217992267524328197696465485984514⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_257_800 : bothSeg evalE (oGrid.idx 257) (oGrid.dm 257) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 257) oGrid.kl oGrid.kr 400 800 ⟨false,
  3166593677453794041995784393555914652589022217992267524328197696465485984514⟩ ⟨false, 0⟩ ⟨false,
  3588878001079647991088924311953607597240927037457962191367217878462807292054⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_257_1200 : bothSeg evalE (oGrid.idx 257) (oGrid.dm 257) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 257) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3588878001079647991088924311953607597240927037457962191367217878462807292054⟩ ⟨false, 0⟩ ⟨false,
  3596588219438308589620902365556107226723313443243291899455905525793662566162⟩ ⟨false,
  34703757279908126259615584750442392929823555760931520388988357392974314228⟩ = true := by
  decide +kernel

theorem b_257_1600 : bothSeg evalE (oGrid.idx 257) (oGrid.dm 257) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 257) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3596588219438308589620902365556107226723313443243291899455905525793662566162⟩ ⟨false,
  34703757279908126259615584750442392929823555760931520388988357392974314228⟩ ⟨false,
  3439052002814049665501486999038698996888282576755659311755781951340133882756⟩ ⟨false,
  192631050934465306054364137591971038451511897029961334718449776040633060276⟩ = true := by
  decide +kernel

theorem b_257_2000 : bothSeg evalE (oGrid.idx 257) (oGrid.dm 257) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 257) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3439052002814049665501486999038698996888282576755659311755781951340133882756⟩ ⟨false,
  192631050934465306054364137591971038451511897029961334718449776040633060276⟩ ⟨false,
  3420148461772809587054054824367976200333089436669992449487545225154644902306⟩ ⟨false,
  213933655654532716629080993086523812634205231199961428104920904974706021390⟩ = true := by
  decide +kernel

theorem b_257_2400 : bothLoop evalE (oGrid.idx 257) (oGrid.dm 257) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 257) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3420148461772809587054054824367976200333089436669992449487545225154644902306⟩ ⟨false,
  213933655654532716629080993086523812634205231199961428104920904974706021390⟩ = true := by
  decide +kernel

theorem o_row_257 : oGrid.row evalE 257 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_257_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_257_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_257_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_257_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_257_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_257_2000).1
    (bothLoop_sound b_257_2400).1))))))

theorem n_row_257 : nGrid.row evalE 257 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_257_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_257_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_257_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_257_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_257_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_257_2000).2 (bothLoop_sound b_257_2400).2))))))

theorem b_258_0 : bothSeg evalE (oGrid.idx 258) (oGrid.dm 258) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 258) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1953231176582001653216768634634597722916287676549059012852822586487869858372⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_258_400 : bothSeg evalE (oGrid.idx 258) (oGrid.dm 258) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 258) oGrid.kl oGrid.kr 400 400 ⟨false,
  1953231176582001653216768634634597722916287676549059012852822586487869858372⟩ ⟨false, 0⟩ ⟨false,
  3153222781655985482504675685792146439166800465063987317085521493331646814192⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_258_800 : bothSeg evalE (oGrid.idx 258) (oGrid.dm 258) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 258) oGrid.kl oGrid.kr 400 800 ⟨false,
  3153222781655985482504675685792146439166800465063987317085521493331646814192⟩ ⟨false, 0⟩ ⟨false,
  3573372007513177785334541391733061808460570357054753437866283068318225165438⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_258_1200 : bothSeg evalE (oGrid.idx 258) (oGrid.dm 258) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 258) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3573372007513177785334541391733061808460570357054753437866283068318225165438⟩ ⟨false, 0⟩ ⟨false,
  3580654179442771399584006460113877048130593623440187867743426130955416446594⟩ ⟨false,
  34687518118013947362030800185385766266080165432091614122977772654594961728⟩ = true := by
  decide +kernel

theorem b_258_1600 : bothSeg evalE (oGrid.idx 258) (oGrid.dm 258) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 258) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3580654179442771399584006460113877048130593623440187867743426130955416446594⟩ ⟨false,
  34687518118013947362030800185385766266080165432091614122977772654594961728⟩ ⟨false,
  3423107017099641479917931161091496184696021325580373074068685990373405687256⟩ ⟨false,
  192626770728747549248014905565986892130846917262197066675959178912090203020⟩ = true := by
  decide +kernel

theorem b_258_2000 : bothSeg evalE (oGrid.idx 258) (oGrid.dm 258) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 258) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3423107017099641479917931161091496184696021325580373074068685990373405687256⟩ ⟨false,
  192626770728747549248014905565986892130846917262197066675959178912090203020⟩ ⟨false,
  3404448789563268886239132339945621407022819010827887171920872377581115907942⟩ ⟨false,
  213745945629289183914362239038058304174581965073569819117504550832554423538⟩ = true := by
  decide +kernel

theorem b_258_2400 : bothLoop evalE (oGrid.idx 258) (oGrid.dm 258) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 258) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3404448789563268886239132339945621407022819010827887171920872377581115907942⟩ ⟨false,
  213745945629289183914362239038058304174581965073569819117504550832554423538⟩ = true := by
  decide +kernel

theorem o_row_258 : oGrid.row evalE 258 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_258_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_258_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_258_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_258_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_258_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_258_2000).1
    (bothLoop_sound b_258_2400).1))))))

theorem n_row_258 : nGrid.row evalE 258 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_258_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_258_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_258_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_258_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_258_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_258_2000).2 (bothLoop_sound b_258_2400).2))))))

theorem b_259_0 : bothSeg evalE (oGrid.idx 259) (oGrid.dm 259) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 259) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1945053860939303875136448503333380151783215796990690038381130769137981143392⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_259_400 : bothSeg evalE (oGrid.idx 259) (oGrid.dm 259) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 259) oGrid.kl oGrid.kr 400 400 ⟨false,
  1945053860939303875136448503333380151783215796990690038381130769137981143392⟩ ⟨false, 0⟩ ⟨false,
  3139893035186513946816237368384315847362276906320818969541460703583451477658⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_259_800 : bothSeg evalE (oGrid.idx 259) (oGrid.dm 259) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 259) oGrid.kl oGrid.kr 400 800 ⟨false,
  3139893035186513946816237368384315847362276906320818969541460703583451477658⟩ ⟨false, 0⟩ ⟨false,
  3557913119543403615736467531552591935236423242861910266119926761954343059766⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_259_1200 : bothSeg evalE (oGrid.idx 259) (oGrid.dm 259) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 259) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3557913119543403615736467531552591935236423242861910266119926761954343059766⟩ ⟨false, 0⟩ ⟨false,
  3564774559722442552819570353015595483117639484255255877674370325239862485220⟩ ⟨false,
  34666471136710516877666334135057759508528563741871764132749079678769106118⟩ = true := by
  decide +kernel

theorem b_259_1600 : bothSeg evalE (oGrid.idx 259) (oGrid.dm 259) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 259) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3564774559722442552819570353015595483117639484255255877674370325239862485220⟩ ⟨false,
  34666471136710516877666334135057759508528563741871764132749079678769106118⟩ ⟨false,
  3407212446280104043022844228489044354920150744193526935574954471982561978646⟩ ⟨false,
  192621679973901245623676984218305003636967340600301170180468606478718529954⟩ = true := by
  decide +kernel

theorem b_259_2000 : bothSeg evalE (oGrid.idx 259) (oGrid.dm 259) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 259) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3407212446280104043022844228489044354920150744193526935574954471982561978646⟩ ⟨false,
  192621679973901245623676984218305003636967340600301170180468606478718529954⟩ ⟨false,
  3388799401305046254920517159305382929582904470591655482626549774534888189338⟩ ⟨false,
  213558074456291710758813291003187546420966281030007294500348002625108597444⟩ = true := by
  decide +kernel

theorem b_259_2400 : bothLoop evalE (oGrid.idx 259) (oGrid.dm 259) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 259) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3388799401305046254920517159305382929582904470591655482626549774534888189338⟩ ⟨false,
  213558074456291710758813291003187546420966281030007294500348002625108597444⟩ = true := by
  decide +kernel

theorem o_row_259 : oGrid.row evalE 259 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_259_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_259_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_259_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_259_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_259_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_259_2000).1
    (bothLoop_sound b_259_2400).1))))))

theorem n_row_259 : nGrid.row evalE 259 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_259_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_259_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_259_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_259_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_259_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_259_2000).2 (bothLoop_sound b_259_2400).2))))))

theorem b_260_0 : bothSeg evalE (oGrid.idx 260) (oGrid.dm 260) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 260) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1936902444020009731634019419487983568101881236085287027049409392121652811968⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_260_400 : bothSeg evalE (oGrid.idx 260) (oGrid.dm 260) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 260) oGrid.kl oGrid.kr 400 400 ⟨false,
  1936902444020009731634019419487983568101881236085287027049409392121652811968⟩ ⟨false, 0⟩ ⟨false,
  3126604304493580528515604106270233774895196722486320956462581470240106571090⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_260_800 : bothSeg evalE (oGrid.idx 260) (oGrid.dm 260) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 260) oGrid.kl oGrid.kr 400 800 ⟨false,
  3126604304493580528515604106270233774895196722486320956462581470240106571090⟩ ⟨false, 0⟩ ⟨false,
  3542501239516005212087917082282362529543883250588917164959818898437917630484⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_260_1200 : bothSeg evalE (oGrid.idx 260) (oGrid.dm 260) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 260) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3542501239516005212087917082282362529543883250588917164959818898437917630484⟩ ⟨false, 0⟩ ⟨false,
  3548948955285971949706882854653726717356072488826213989083858567024380196126⟩ ⟨false,
  34640914859150225527129838418056838681750917279615678106751804142855334122⟩ = true := by
  decide +kernel

theorem b_260_1600 : bothSeg evalE (oGrid.idx 260) (oGrid.dm 260) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 260) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3548948955285971949706882854653726717356072488826213989083858567024380196126⟩ ⟨false,
  34640914859150225527129838418056838681750917279615678106751804142855334122⟩ ⟨false,
  3391367985559503848342525052954755062434083162873999479309364092894063792288⟩ ⟨false,
  192616095860352774887816928221281876794553449245922468911275302136247640838⟩ = true := by
  decide +kernel

theorem b_260_2000 : bothSeg evalE (oGrid.idx 260) (oGrid.dm 260) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 260) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3391367985559503848342525052954755062434083162873999479309364092894063792288⟩ ⟨false,
  192616095860352774887816928221281876794553449245922468911275302136247640838⟩ ⟨false,
  3373199960875313267759081911718358892916977699690449339203250419004434933636⟩ ⟨false,
  213371108684415266926232889600243405002445677912322100834040827006337085432⟩ = true := by
  decide +kernel

theorem b_260_2400 : bothLoop evalE (oGrid.idx 260) (oGrid.dm 260) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 260) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3373199960875313267759081911718358892916977699690449339203250419004434933636⟩ ⟨false,
  213371108684415266926232889600243405002445677912322100834040827006337085432⟩ = true := by
  decide +kernel

theorem o_row_260 : oGrid.row evalE 260 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_260_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_260_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_260_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_260_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_260_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_260_2000).1
    (bothLoop_sound b_260_2400).1))))))

theorem n_row_260 : nGrid.row evalE 260 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_260_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_260_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_260_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_260_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_260_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_260_2000).2 (bothLoop_sound b_260_2400).2))))))

theorem b_261_0 : bothSeg evalE (oGrid.idx 261) (oGrid.dm 261) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 261) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1928776893212084061987310791053808069576001049727931516600861460583427557504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_261_400 : bothSeg evalE (oGrid.idx 261) (oGrid.dm 261) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 261) oGrid.kl oGrid.kr 400 400 ⟨false,
  1928776893212084061987310791053808069576001049727931516600861460583427557504⟩ ⟨false, 0⟩ ⟨false,
  3113356548829196641945365682551180396669435467857924999130306404099531627666⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_261_800 : bothSeg evalE (oGrid.idx 261) (oGrid.dm 261) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 261) oGrid.kl oGrid.kr 400 800 ⟨false,
  3113356548829196641945365682551180396669435467857924999130306404099531627666⟩ ⟨false, 0⟩ ⟨false,
  3527136301783830508337565747345540880227909392743284359080791930834673294354⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_261_1200 : bothSeg evalE (oGrid.idx 261) (oGrid.dm 261) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 261) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3527136301783830508337565747345540880227909392743284359080791930834673294354⟩ ⟨false, 0⟩ ⟨false,
  3533177340310026002440372053292655424425823215523081535072148075519160187804⟩ ⟨false,
  34610802068049586355598230401215701993447922687591310166787166905122262398⟩ = true := by
  decide +kernel

theorem b_261_1600 : bothSeg evalE (oGrid.idx 261) (oGrid.dm 261) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 261) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3533177340310026002440372053292655424425823215523081535072148075519160187804⟩ ⟨false,
  34610802068049586355598230401215701993447922687591310166787166905122262398⟩ ⟨false,
  3375573649584404089667276556285785618728107900059724515256472587161794653024⟩ ⟨false,
  192609869807334469152530660003841678121308318097545774009946411697053253742⟩ = true := by
  decide +kernel

theorem b_261_2000 : bothSeg evalE (oGrid.idx 261) (oGrid.dm 261) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 261) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3375573649584404089667276556285785618728107900059724515256472587161794653024⟩ ⟨false,
  192609869807334469152530660003841678121308318097545774009946411697053253742⟩ ⟨false,
  3357650422144575389788875345256737541911073947419521771183365385183773145648⟩ ⟨false,
  213184572974098845431665013904855229134171889910192356586079795776277276854⟩ = true := by
  decide +kernel

theorem b_261_2400 : bothLoop evalE (oGrid.idx 261) (oGrid.dm 261) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 261) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3357650422144575389788875345256737541911073947419521771183365385183773145648⟩ ⟨false,
  213184572974098845431665013904855229134171889910192356586079795776277276854⟩ = true := by
  decide +kernel

theorem o_row_261 : oGrid.row evalE 261 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_261_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_261_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_261_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_261_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_261_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_261_2000).1
    (bothLoop_sound b_261_2400).1))))))

theorem n_row_261 : nGrid.row evalE 261 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_261_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_261_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_261_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_261_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_261_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_261_2000).2 (bothLoop_sound b_261_2400).2))))))

theorem b_262_0 : bothSeg evalE (oGrid.idx 262) (oGrid.dm 262) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 262) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1920677134396467639248970562395908195735212831158253855445196064820579492802⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_262_400 : bothSeg evalE (oGrid.idx 262) (oGrid.dm 262) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 262) oGrid.kl oGrid.kr 400 400 ⟨false,
  1920677134396467639248970562395908195735212831158253855445196064820579492802⟩ ⟨false, 0⟩ ⟨false,
  3100149658871816865661766166542502053188198695327723079340881173161936144014⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_262_800 : bothSeg evalE (oGrid.idx 262) (oGrid.dm 262) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 262) oGrid.kl oGrid.kr 400 800 ⟨false,
  3100149658871816865661766166542502053188198695327723079340881173161936144014⟩ ⟨false, 0⟩ ⟨false,
  3511818163073408586774198734348205834630339157256885319994804993164784539762⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_262_1200 : bothSeg evalE (oGrid.idx 262) (oGrid.dm 262) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 262) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3511818163073408586774198734348205834630339157256885319994804993164784539762⟩ ⟨false, 0⟩ ⟨false,
  3517459351031458327598756218708206220259735968954078355249625383513602889774⟩ ⟨false,
  34576482740931409104193987219603731046185807789197920379418021025597664158⟩ = true := by
  decide +kernel

theorem b_262_1600 : bothSeg evalE (oGrid.idx 262) (oGrid.dm 262) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 262) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3517459351031458327598756218708206220259735968954078355249625383513602889774⟩ ⟨false,
  34576482740931409104193987219603731046185807789197920379418021025597664158⟩ ⟨false,
  3359829475301464780204242568894472375155314839525232055855043575293622878118⟩ ⟨false,
  192602890512718214525646264139271066945981852717538671696596910592926675808⟩ = true := by
  decide +kernel

theorem b_262_2000 : bothSeg evalE (oGrid.idx 262) (oGrid.dm 262) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 262) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3359829475301464780204242568894472375155314839525232055855043575293622878118⟩ ⟨false,
  192602890512718214525646264139271066945981852717538671696596910592926675808⟩ ⟨false,
  3342150826160327079598881017457822979520610028715969348249917633151395146268⟩ ⟨false,
  212997868922570258084732888258142403990023436359993930517564530007315786846⟩ = true := by
  decide +kernel

theorem b_262_2400 : bothLoop evalE (oGrid.idx 262) (oGrid.dm 262) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 262) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3342150826160327079598881017457822979520610028715969348249917633151395146268⟩ ⟨false,
  212997868922570258084732888258142403990023436359993930517564530007315786846⟩ = true := by
  decide +kernel

theorem o_row_262 : oGrid.row evalE 262 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_262_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_262_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_262_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_262_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_262_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_262_2000).1
    (bothLoop_sound b_262_2400).1))))))

theorem n_row_262 : nGrid.row evalE 262 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_262_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_262_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_262_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_262_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_262_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_262_2000).2 (bothLoop_sound b_262_2400).2))))))

theorem b_263_0 : bothSeg evalE (oGrid.idx 263) (oGrid.dm 263) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 263) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1912603085638503652747550617684009622774745854899616284917781740276744388266⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_263_400 : bothSeg evalE (oGrid.idx 263) (oGrid.dm 263) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 263) oGrid.kl oGrid.kr 400 400 ⟨false,
  1912603085638503652747550617684009622774745854899616284917781740276744388266⟩ ⟨false, 0⟩ ⟨false,
  3086983524299715536148752995755630346957168008632923563034330346004769841354⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_263_800 : bothSeg evalE (oGrid.idx 263) (oGrid.dm 263) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 263) oGrid.kl oGrid.kr 400 800 ⟨false,
  3086983524299715536148752995755630346957168008632923563034330346004769841354⟩ ⟨false, 0⟩ ⟨false,
  3496546748529335753246401329962457790042855144126410320993644997153603290452⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_263_1200 : bothSeg evalE (oGrid.idx 263) (oGrid.dm 263) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 263) oGrid.kl oGrid.kr 400 1200 ⟨false,
  3496546748529335753246401329962457790042855144126410320993644997153603290452⟩ ⟨false, 0⟩ ⟨false,
  3501794824765551852682486529886434573852355356707859928276600449921486426518⟩ ⟨false,
  34537877255806266677853964439221170944682315295198122875449009552128775808⟩ = true := by
  decide +kernel

theorem b_263_1600 : bothSeg evalE (oGrid.idx 263) (oGrid.dm 263) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 263) oGrid.kl oGrid.kr 400 1600 ⟨false,
  3501794824765551852682486529886434573852355356707859928276600449921486426518⟩ ⟨false,
  34537877255806266677853964439221170944682315295198122875449009552128775808⟩ ⟨false,
  3344135284375160840407004472718198157771215624888769090280281968693265159788⟩ ⟨false,
  192595146558068893460511342632643835310730351954907374732420296216799201976⟩ = true := by
  decide +kernel

theorem b_263_2000 : bothSeg evalE (oGrid.idx 263) (oGrid.dm 263) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 263) oGrid.kl oGrid.kr 400 2000 ⟨false,
  3344135284375160840407004472718198157771215624888769090280281968693265159788⟩ ⟨false,
  192595146558068893460511342632643835310730351954907374732420296216799201976⟩ ⟨false,
  3326700948194746919485849251551427822830860627872350358367793746126679671634⟩ ⟨false,
  212811613608945677617642534750559448208029182524764834562888698293297875210⟩ = true := by
  decide +kernel

theorem b_263_2400 : bothLoop evalE (oGrid.idx 263) (oGrid.dm 263) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 263) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  3326700948194746919485849251551427822830860627872350358367793746126679671634⟩ ⟨false,
  212811613608945677617642534750559448208029182524764834562888698293297875210⟩ = true := by
  decide +kernel

theorem o_row_263 : oGrid.row evalE 263 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_263_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_263_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_263_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_263_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_263_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_263_2000).1
    (bothLoop_sound b_263_2400).1))))))

theorem n_row_263 : nGrid.row evalE 263 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_263_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_263_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_263_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_263_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_263_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_263_2000).2 (bothLoop_sound b_263_2400).2))))))

end SandierSerfaty.CertData.Box
