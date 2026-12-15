/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1488–1499

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1488_0 : bothSeg evalE (oGrid.idx 1488) (oGrid.dm 1488) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1488) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  54831725022711848875117189110306620188726807651453305237564873121953553048⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1488_400 : bothSeg evalE (oGrid.idx 1488) (oGrid.dm 1488) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1488) oGrid.kl oGrid.kr 400 400 ⟨false,
  54831725022711848875117189110306620188726807651453305237564873121953553048⟩ ⟨false, 0⟩ ⟨false,
  126006892842591207150692764572770105663939700746479378546039615248626722822⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1488_800 : bothSeg evalE (oGrid.idx 1488) (oGrid.dm 1488) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1488) oGrid.kl oGrid.kr 400 800 ⟨false,
  126006892842591207150692764572770105663939700746479378546039615248626722822⟩ ⟨false, 0⟩ ⟨false,
  187776342425672825221288222834083539269753044087780108032581948976032070584⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1488_1200 : bothSeg evalE (oGrid.idx 1488) (oGrid.dm 1488) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1488) oGrid.kl oGrid.kr 400 1200 ⟨false,
  187776342425672825221288222834083539269753044087780108032581948976032070584⟩ ⟨false, 0⟩ ⟨false,
  292581426153173481681531851840565844384466482072801099508711092373019124240⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1488_1600 : bothSeg evalE (oGrid.idx 1488) (oGrid.dm 1488) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1488) oGrid.kl oGrid.kr 400 1600 ⟨false,
  292581426153173481681531851840565844384466482072801099508711092373019124240⟩ ⟨false, 0⟩ ⟨false,
  448704837519553324449010835423737162235314387551958960282808772111475670878⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1488_2000 : bothSeg evalE (oGrid.idx 1488) (oGrid.dm 1488) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1488) oGrid.kl oGrid.kr 400 2000 ⟨false,
  448704837519553324449010835423737162235314387551958960282808772111475670878⟩ ⟨false, 0⟩ ⟨false,
  654300745154977393750638769674090711253194219420340421739122385199170468584⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1488_2400 : bothLoop evalE (oGrid.idx 1488) (oGrid.dm 1488) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1488) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  654300745154977393750638769674090711253194219420340421739122385199170468584⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1488 : oGrid.row evalE 1488 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1488_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1488_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1488_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1488_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1488_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1488_2000).1
    (bothLoop_sound b_1488_2400).1))))))

theorem n_row_1488 : nGrid.row evalE 1488 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1488_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1488_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1488_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1488_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1488_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1488_2000).2 (bothLoop_sound b_1488_2400).2))))))

theorem b_1489_0 : bothSeg evalE (oGrid.idx 1489) (oGrid.dm 1489) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1489) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  55341391228432451327397702422067268156689388441652582466417450337959514472⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1489_400 : bothSeg evalE (oGrid.idx 1489) (oGrid.dm 1489) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1489) oGrid.kl oGrid.kr 400 400 ⟨false,
  55341391228432451327397702422067268156689388441652582466417450337959514472⟩ ⟨false, 0⟩ ⟨false,
  126611653339025644183118873330249949597034683187441295183547013487081471046⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1489_800 : bothSeg evalE (oGrid.idx 1489) (oGrid.dm 1489) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1489) oGrid.kl oGrid.kr 400 800 ⟨false,
  126611653339025644183118873330249949597034683187441295183547013487081471046⟩ ⟨false, 0⟩ ⟨false,
  188518817483711345656392428290590326738170221195823619519873273345641529720⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1489_1200 : bothSeg evalE (oGrid.idx 1489) (oGrid.dm 1489) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1489) oGrid.kl oGrid.kr 400 1200 ⟨false,
  188518817483711345656392428290590326738170221195823619519873273345641529720⟩ ⟨false, 0⟩ ⟨false,
  293630784231172971707460639400777945565165626217363444572727274536370357530⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1489_1600 : bothSeg evalE (oGrid.idx 1489) (oGrid.dm 1489) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1489) oGrid.kl oGrid.kr 400 1600 ⟨false,
  293630784231172971707460639400777945565165626217363444572727274536370357530⟩ ⟨false, 0⟩ ⟨false,
  450022198573951750922929148517176250484409253009666787206539888034685960992⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1489_2000 : bothSeg evalE (oGrid.idx 1489) (oGrid.dm 1489) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1489) oGrid.kl oGrid.kr 400 2000 ⟨false,
  450022198573951750922929148517176250484409253009666787206539888034685960992⟩ ⟨false, 0⟩ ⟨false,
  655855259509943132893869922800922749427880425360601884094494554165080346796⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1489_2400 : bothLoop evalE (oGrid.idx 1489) (oGrid.dm 1489) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1489) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  655855259509943132893869922800922749427880425360601884094494554165080346796⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1489 : oGrid.row evalE 1489 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1489_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1489_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1489_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1489_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1489_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1489_2000).1
    (bothLoop_sound b_1489_2400).1))))))

theorem n_row_1489 : nGrid.row evalE 1489 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1489_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1489_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1489_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1489_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1489_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1489_2000).2 (bothLoop_sound b_1489_2400).2))))))

theorem b_1490_0 : bothSeg evalE (oGrid.idx 1490) (oGrid.dm 1490) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1490) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  55851978255425515622617048758494620008815610415935872392605558577028520652⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1490_400 : bothSeg evalE (oGrid.idx 1490) (oGrid.dm 1490) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1490) oGrid.kl oGrid.kr 400 400 ⟨false,
  55851978255425515622617048758494620008815610415935872392605558577028520652⟩ ⟨false, 0⟩ ⟨false,
  127206724868296698891391151218555620970047675945388516921247140187640470918⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1490_800 : bothSeg evalE (oGrid.idx 1490) (oGrid.dm 1490) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1490) oGrid.kl oGrid.kr 400 800 ⟨false,
  127206724868296698891391151218555620970047675945388516921247140187640470918⟩ ⟨false, 0⟩ ⟨false,
  189257183392241943714627662544813717607537677102736459411958784285091360830⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1490_1200 : bothSeg evalE (oGrid.idx 1490) (oGrid.dm 1490) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1490) oGrid.kl oGrid.kr 400 1200 ⟨false,
  189257183392241943714627662544813717607537677102736459411958784285091360830⟩ ⟨false, 0⟩ ⟨false,
  294676013276513289278908190046099906183349315123152119032011737473864755660⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1490_1600 : bothSeg evalE (oGrid.idx 1490) (oGrid.dm 1490) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1490) oGrid.kl oGrid.kr 400 1600 ⟨false,
  294676013276513289278908190046099906183349315123152119032011737473864755660⟩ ⟨false, 0⟩ ⟨false,
  451335444420528752224163808149405927543381396181934884719853244245337786954⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1490_2000 : bothSeg evalE (oGrid.idx 1490) (oGrid.dm 1490) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1490) oGrid.kl oGrid.kr 400 2000 ⟨false,
  451335444420528752224163808149405927543381396181934884719853244245337786954⟩ ⟨false, 0⟩ ⟨false,
  657405690844724556123332553531446847048532037924865555295618365154142249556⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1490_2400 : bothLoop evalE (oGrid.idx 1490) (oGrid.dm 1490) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1490) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  657405690844724556123332553531446847048532037924865555295618365154142249556⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1490 : oGrid.row evalE 1490 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1490_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1490_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1490_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1490_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1490_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1490_2000).1
    (bothLoop_sound b_1490_2400).1))))))

theorem n_row_1490 : nGrid.row evalE 1490 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1490_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1490_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1490_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1490_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1490_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1490_2000).2 (bothLoop_sound b_1490_2400).2))))))

theorem b_1491_0 : bothSeg evalE (oGrid.idx 1491) (oGrid.dm 1491) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1491) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  56363336509424727183769189218950241107482980551488183418766586445225455524⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1491_400 : bothSeg evalE (oGrid.idx 1491) (oGrid.dm 1491) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1491) oGrid.kl oGrid.kr 400 400 ⟨false,
  56363336509424727183769189218950241107482980551488183418766586445225455524⟩ ⟨false, 0⟩ ⟨false,
  127791985377375244550490228621048934154085598539570943651889437408768152074⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1491_800 : bothSeg evalE (oGrid.idx 1491) (oGrid.dm 1491) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1491) oGrid.kl oGrid.kr 400 800 ⟨false,
  127791985377375244550490228621048934154085598539570943651889437408768152074⟩ ⟨false, 0⟩ ⟨false,
  189991301120394892530913919498916231455556645430261459344387344499935269332⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1491_1200 : bothSeg evalE (oGrid.idx 1491) (oGrid.dm 1491) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1491) oGrid.kl oGrid.kr 400 1200 ⟨false,
  189991301120394892530913919498916231455556645430261459344387344499935269332⟩ ⟨false, 0⟩ ⟨false,
  295716974226047929098090370342539237308426096781561159067345397262797990584⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1491_1600 : bothSeg evalE (oGrid.idx 1491) (oGrid.dm 1491) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1491) oGrid.kl oGrid.kr 400 1600 ⟨false,
  295716974226047929098090370342539237308426096781561159067345397262797990584⟩ ⟨false, 0⟩ ⟨false,
  452644435937085072810781716958694002028679279591651287287863778233074498452⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1491_2000 : bothSeg evalE (oGrid.idx 1491) (oGrid.dm 1491) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1491) oGrid.kl oGrid.kr 400 2000 ⟨false,
  452644435937085072810781716958694002028679279591651287287863778233074498452⟩ ⟨false, 0⟩ ⟨false,
  658951899976105012374177056508045953088293735298151427189454044480091631510⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1491_2400 : bothLoop evalE (oGrid.idx 1491) (oGrid.dm 1491) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1491) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  658951899976105012374177056508045953088293735298151427189454044480091631510⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1491 : oGrid.row evalE 1491 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1491_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1491_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1491_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1491_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1491_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1491_2000).1
    (bothLoop_sound b_1491_2400).1))))))

theorem n_row_1491 : nGrid.row evalE 1491 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1491_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1491_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1491_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1491_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1491_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1491_2000).2 (bothLoop_sound b_1491_2400).2))))))

theorem b_1492_0 : bothSeg evalE (oGrid.idx 1492) (oGrid.dm 1492) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1492) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  56875299608009080124101972636656285755901426766772098238402074213555554390⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1492_400 : bothSeg evalE (oGrid.idx 1492) (oGrid.dm 1492) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1492) oGrid.kl oGrid.kr 400 400 ⟨false,
  56875299608009080124101972636656285755901426766772098238402074213555554390⟩ ⟨false, 0⟩ ⟨false,
  128367287700040513525208665580368630504840445967975528344375002996566969414⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1492_800 : bothSeg evalE (oGrid.idx 1492) (oGrid.dm 1492) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1492) oGrid.kl oGrid.kr 400 800 ⟨false,
  128367287700040513525208665580368630504840445967975528344375002996566969414⟩ ⟨false, 0⟩ ⟨false,
  190721003754307035995951433309458106278263156432281397752619576343582574148⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1492_1200 : bothSeg evalE (oGrid.idx 1492) (oGrid.dm 1492) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1492) oGrid.kl oGrid.kr 400 1200 ⟨false,
  190721003754307035995951433309458106278263156432281397752619576343582574148⟩ ⟨false, 0⟩ ⟨false,
  296753500133742162625888579428871483132494983765690974933030634501888306454⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1492_1600 : bothSeg evalE (oGrid.idx 1492) (oGrid.dm 1492) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1492) oGrid.kl oGrid.kr 400 1600 ⟨false,
  296753500133742162625888579428871483132494983765690974933030634501888306454⟩ ⟨false, 0⟩ ⟨false,
  453949006118642875877524941757467364117586614130346576402780311372704705540⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1492_2000 : bothSeg evalE (oGrid.idx 1492) (oGrid.dm 1492) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1492) oGrid.kl oGrid.kr 400 2000 ⟨false,
  453949006118642875877524941757467364117586614130346576402780311372704705540⟩ ⟨false, 0⟩ ⟨false,
  660493719838169323748454253386992133398930279713857148000279175415822242830⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1492_2400 : bothLoop evalE (oGrid.idx 1492) (oGrid.dm 1492) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1492) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  660493719838169323748454253386992133398930279713857148000279175415822242830⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1492 : oGrid.row evalE 1492 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1492_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1492_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1492_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1492_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1492_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1492_2000).1
    (bothLoop_sound b_1492_2400).1))))))

theorem n_row_1492 : nGrid.row evalE 1492 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1492_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1492_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1492_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1492_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1492_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1492_2000).2 (bothLoop_sound b_1492_2400).2))))))

theorem b_1493_0 : bothSeg evalE (oGrid.idx 1493) (oGrid.dm 1493) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1493) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  57387695320244783400318386279506046246669911392700530649118715638994004160⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1493_400 : bothSeg evalE (oGrid.idx 1493) (oGrid.dm 1493) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1493) oGrid.kl oGrid.kr 400 400 ⟨false,
  57387695320244783400318386279506046246669911392700530649118715638994004160⟩ ⟨false, 0⟩ ⟨false,
  128932473619693437177725319291850911554153336635389485515591609350755931436⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1493_800 : bothSeg evalE (oGrid.idx 1493) (oGrid.dm 1493) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1493) oGrid.kl oGrid.kr 400 800 ⟨false,
  128932473619693437177725319291850911554153336635389485515591609350755931436⟩ ⟨false, 0⟩ ⟨false,
  191446105788669423498939424186450872905400602327194926359472900948384999996⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1493_1200 : bothSeg evalE (oGrid.idx 1493) (oGrid.dm 1493) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1493) oGrid.kl oGrid.kr 400 1200 ⟨false,
  191446105788669423498939424186450872905400602327194926359472900948384999996⟩ ⟨false, 0⟩ ⟨false,
  297785405462220428548122388727851599478925923730600144656572765652789253528⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1493_1600 : bothSeg evalE (oGrid.idx 1493) (oGrid.dm 1493) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1493) oGrid.kl oGrid.kr 400 1600 ⟨false,
  297785405462220428548122388727851599478925923730600144656572765652789253528⟩ ⟨false, 0⟩ ⟨false,
  455248969368992959576394424692535154306149431250292867244602832619398817306⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1493_2000 : bothSeg evalE (oGrid.idx 1493) (oGrid.dm 1493) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1493) oGrid.kl oGrid.kr 400 2000 ⟨false,
  455248969368992959576394424692535154306149431250292867244602832619398817306⟩ ⟨false, 0⟩ ⟨false,
  662030964773850922136268458533961087822656007196570372335456239431793343198⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1493_2400 : bothLoop evalE (oGrid.idx 1493) (oGrid.dm 1493) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1493) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  662030964773850922136268458533961087822656007196570372335456239431793343198⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1493 : oGrid.row evalE 1493 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1493_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1493_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1493_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1493_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1493_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1493_2000).1
    (bothLoop_sound b_1493_2400).1))))))

theorem n_row_1493 : nGrid.row evalE 1493 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1493_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1493_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1493_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1493_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1493_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1493_2000).2 (bothLoop_sound b_1493_2400).2))))))

theorem b_1494_0 : bothSeg evalE (oGrid.idx 1494) (oGrid.dm 1494) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1494) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  57900333926696780224396865739252739358472255834344289915223184815346939702⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1494_400 : bothSeg evalE (oGrid.idx 1494) (oGrid.dm 1494) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1494) oGrid.kl oGrid.kr 400 400 ⟨false,
  57900333926696780224396865739252739358472255834344289915223184815346939702⟩ ⟨false, 0⟩ ⟨false,
  129487418469530224456152671001869152425560144965499994192225744177172398480⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1494_800 : bothSeg evalE (oGrid.idx 1494) (oGrid.dm 1494) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1494) oGrid.kl oGrid.kr 400 800 ⟨false,
  129487418469530224456152671001869152425560144965499994192225744177172398480⟩ ⟨false, 0⟩ ⟨false,
  192166448168782073172880508389529198368540303224779988494890530212729458688⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1494_1200 : bothSeg evalE (oGrid.idx 1494) (oGrid.dm 1494) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1494) oGrid.kl oGrid.kr 400 1200 ⟨false,
  192166448168782073172880508389529198368540303224779988494890530212729458688⟩ ⟨false, 0⟩ ⟨false,
  298812531124820852271014418921695417484045042279859352705556010504695685942⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1494_1600 : bothSeg evalE (oGrid.idx 1494) (oGrid.dm 1494) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1494) oGrid.kl oGrid.kr 400 1600 ⟨false,
  298812531124820852271014418921695417484045042279859352705556010504695685942⟩ ⟨false, 0⟩ ⟨false,
  456544166542749102494675412680732117488986926243487733855573340433048629922⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1494_2000 : bothSeg evalE (oGrid.idx 1494) (oGrid.dm 1494) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1494) oGrid.kl oGrid.kr 400 2000 ⟨false,
  456544166542749102494675412680732117488986926243487733855573340433048629922⟩ ⟨false, 0⟩ ⟨false,
  663563475576986115106150678103139483386809553148750986671338167215301354270⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1494_2400 : bothLoop evalE (oGrid.idx 1494) (oGrid.dm 1494) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1494) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  663563475576986115106150678103139483386809553148750986671338167215301354270⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1494 : oGrid.row evalE 1494 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1494_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1494_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1494_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1494_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1494_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1494_2000).1
    (bothLoop_sound b_1494_2400).1))))))

theorem n_row_1494 : nGrid.row evalE 1494 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1494_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1494_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1494_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1494_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1494_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1494_2000).2 (bothLoop_sound b_1494_2400).2))))))

theorem b_1495_0 : bothSeg evalE (oGrid.idx 1495) (oGrid.dm 1495) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1495) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  58413025303843416118257130625948949185660001034109328094232440587793958514⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1495_400 : bothSeg evalE (oGrid.idx 1495) (oGrid.dm 1495) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1495) oGrid.kl oGrid.kr 400 400 ⟨false,
  58413025303843416118257130625948949185660001034109328094232440587793958514⟩ ⟨false, 0⟩ ⟨false,
  130031999646810613112924837526722138021798832744644128202064377435145573700⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1495_800 : bothSeg evalE (oGrid.idx 1495) (oGrid.dm 1495) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1495) oGrid.kl oGrid.kr 400 800 ⟨false,
  130031999646810613112924837526722138021798832744644128202064377435145573700⟩ ⟨false, 0⟩ ⟨false,
  192881876763900140040277460546881009356061888000696096905872907626150696388⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1495_1200 : bothSeg evalE (oGrid.idx 1495) (oGrid.dm 1495) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1495) oGrid.kl oGrid.kr 400 1200 ⟨false,
  192881876763900140040277460546881009356061888000696096905872907626150696388⟩ ⟨false, 0⟩ ⟨false,
  299834722958941170842591576730885400375185435394432560377037604803361132982⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1495_1600 : bothSeg evalE (oGrid.idx 1495) (oGrid.dm 1495) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1495) oGrid.kl oGrid.kr 400 1600 ⟨false,
  299834722958941170842591576730885400375185435394432560377037604803361132982⟩ ⟨false, 0⟩ ⟨false,
  457834443418693814787029516151532927592439300356035173590245646995117518088⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1495_2000 : bothSeg evalE (oGrid.idx 1495) (oGrid.dm 1495) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1495) oGrid.kl oGrid.kr 400 2000 ⟨false,
  457834443418693814787029516151532927592439300356035173590245646995117518088⟩ ⟨false, 0⟩ ⟨false,
  665091097965659757461532922654952909157720580011420149702794176176650068378⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1495_2400 : bothLoop evalE (oGrid.idx 1495) (oGrid.dm 1495) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1495) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  665091097965659757461532922654952909157720580011420149702794176176650068378⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1495 : oGrid.row evalE 1495 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1495_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1495_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1495_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1495_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1495_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1495_2000).1
    (bothLoop_sound b_1495_2400).1))))))

theorem n_row_1495 : nGrid.row evalE 1495 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1495_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1495_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1495_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1495_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1495_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1495_2000).2 (bothLoop_sound b_1495_2400).2))))))

theorem b_1496_0 : bothSeg evalE (oGrid.idx 1496) (oGrid.dm 1496) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1496) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  58925561732670911560674126807392357071623557190294567233371512961697348062⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1496_400 : bothSeg evalE (oGrid.idx 1496) (oGrid.dm 1496) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1496) oGrid.kl oGrid.kr 400 400 ⟨false,
  58925561732670911560674126807392357071623557190294567233371512961697348062⟩ ⟨false, 0⟩ ⟨false,
  130566061078854666152158748626354061596972595588962695730646833540679482422⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1496_800 : bothSeg evalE (oGrid.idx 1496) (oGrid.dm 1496) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1496) oGrid.kl oGrid.kr 400 800 ⟨false,
  130566061078854666152158748626354061596972595588962695730646833540679482422⟩ ⟨false, 0⟩ ⟨false,
  193592187999680654280415684592826184313670301153171330142199971141062134254⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1496_1200 : bothSeg evalE (oGrid.idx 1496) (oGrid.dm 1496) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1496) oGrid.kl oGrid.kr 400 1200 ⟨false,
  193592187999680654280415684592826184313670301153171330142199971141062134254⟩ ⟨false, 0⟩ ⟨false,
  300851777358485228520155237356798711894707298382848928152481964228442719644⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1496_1600 : bothSeg evalE (oGrid.idx 1496) (oGrid.dm 1496) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1496) oGrid.kl oGrid.kr 400 1600 ⟨false,
  300851777358485228520155237356798711894707298382848928152481964228442719644⟩ ⟨false, 0⟩ ⟨false,
  459119596332224660181665998485125258795048286077812481266984328002737657654⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1496_2000 : bothSeg evalE (oGrid.idx 1496) (oGrid.dm 1496) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1496) oGrid.kl oGrid.kr 400 2000 ⟨false,
  459119596332224660181665998485125258795048286077812481266984328002737657654⟩ ⟨false, 0⟩ ⟨false,
  666613628214651493683591285354681227064853540777362010199035467092904597250⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1496_2400 : bothLoop evalE (oGrid.idx 1496) (oGrid.dm 1496) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1496) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  666613628214651493683591285354681227064853540777362010199035467092904597250⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1496 : oGrid.row evalE 1496 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1496_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1496_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1496_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1496_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1496_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1496_2000).1
    (bothLoop_sound b_1496_2400).1))))))

theorem n_row_1496 : nGrid.row evalE 1496 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1496_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1496_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1496_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1496_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1496_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1496_2000).2 (bothLoop_sound b_1496_2400).2))))))

theorem b_1497_0 : bothSeg evalE (oGrid.idx 1497) (oGrid.dm 1497) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1497) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59437726937434764052495510748494598812145269633042284240804539612111433828⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1497_400 : bothSeg evalE (oGrid.idx 1497) (oGrid.dm 1497) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1497) oGrid.kl oGrid.kr 400 400 ⟨false,
  59437726937434764052495510748494598812145269633042284240804539612111433828⟩ ⟨false, 0⟩ ⟨false,
  131089480553458824662795031021794697966224414634016070086690669218315218782⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1497_800 : bothSeg evalE (oGrid.idx 1497) (oGrid.dm 1497) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1497) oGrid.kl oGrid.kr 400 800 ⟨false,
  131089480553458824662795031021794697966224414634016070086690669218315218782⟩ ⟨false, 0⟩ ⟨false,
  194297218168130173165333618329347319983131575194480491912721740360360271072⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1497_1200 : bothSeg evalE (oGrid.idx 1497) (oGrid.dm 1497) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1497) oGrid.kl oGrid.kr 400 1200 ⟨false,
  194297218168130173165333618329347319983131575194480491912721740360360271072⟩ ⟨false, 0⟩ ⟨false,
  301863530583810386529863621193155252257923004871721227850236738445041768778⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1497_1600 : bothSeg evalE (oGrid.idx 1497) (oGrid.dm 1497) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1497) oGrid.kl oGrid.kr 400 1600 ⟨false,
  301863530583810386529863621193155252257923004871721227850236738445041768778⟩ ⟨false, 0⟩ ⟨false,
  460399461485301492406514791898996384736944654766597276973790005266845067148⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1497_2000 : bothSeg evalE (oGrid.idx 1497) (oGrid.dm 1497) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1497) oGrid.kl oGrid.kr 400 2000 ⟨false,
  460399461485301492406514791898996384736944654766597276973790005266845067148⟩ ⟨false, 0⟩ ⟨false,
  668130902465382914806634316366202146942435376432710783530112965977721346710⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1497_2400 : bothLoop evalE (oGrid.idx 1497) (oGrid.dm 1497) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1497) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  668130902465382914806634316366202146942435376432710783530112965977721346710⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1497 : oGrid.row evalE 1497 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1497_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1497_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1497_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1497_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1497_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1497_2000).1
    (bothLoop_sound b_1497_2400).1))))))

theorem n_row_1497 : nGrid.row evalE 1497 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1497_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1497_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1497_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1497_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1497_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1497_2000).2 (bothLoop_sound b_1497_2400).2))))))

theorem b_1498_0 : bothSeg evalE (oGrid.idx 1498) (oGrid.dm 1498) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1498) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  59949294607237343351489167327175649529388941088416514791327312863077912916⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1498_400 : bothSeg evalE (oGrid.idx 1498) (oGrid.dm 1498) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1498) oGrid.kl oGrid.kr 400 400 ⟨false,
  59949294607237343351489167327175649529388941088416514791327312863077912916⟩ ⟨false, 0⟩ ⟨false,
  131602114126046467185991538153131125621014698461021916435179906398920455090⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1498_800 : bothSeg evalE (oGrid.idx 1498) (oGrid.dm 1498) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1498) oGrid.kl oGrid.kr 400 800 ⟨false,
  131602114126046467185991538153131125621014698461021916435179906398920455090⟩ ⟨false, 0⟩ ⟨false,
  194996767575850906592083926085762789071934273483003572620120192705119225272⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1498_1200 : bothSeg evalE (oGrid.idx 1498) (oGrid.dm 1498) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1498) oGrid.kl oGrid.kr 400 1200 ⟨false,
  194996767575850906592083926085762789071934273483003572620120192705119225272⟩ ⟨false, 0⟩ ⟨false,
  302869782909973406944972035787705629396258180321814111237075277174334837032⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1498_1600 : bothSeg evalE (oGrid.idx 1498) (oGrid.dm 1498) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1498) oGrid.kl oGrid.kr 400 1600 ⟨false,
  302869782909973406944972035787705629396258180321814111237075277174334837032⟩ ⟨false, 0⟩ ⟨false,
  461673839094692165961825394099572167882897069947015578996174302996040275880⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1498_2000 : bothSeg evalE (oGrid.idx 1498) (oGrid.dm 1498) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1498) oGrid.kl oGrid.kr 400 2000 ⟨false,
  461673839094692165961825394099572167882897069947015578996174302996040275880⟩ ⟨false, 0⟩ ⟨false,
  669642720874163189652713869498594987631398844431806939153352322691127334504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1498_2400 : bothLoop evalE (oGrid.idx 1498) (oGrid.dm 1498) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1498) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  669642720874163189652713869498594987631398844431806939153352322691127334504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1498 : oGrid.row evalE 1498 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1498_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1498_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1498_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1498_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1498_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1498_2000).1
    (bothLoop_sound b_1498_2400).1))))))

theorem n_row_1498 : nGrid.row evalE 1498 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1498_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1498_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1498_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1498_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1498_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1498_2000).2 (bothLoop_sound b_1498_2400).2))))))

theorem b_1499_0 : bothSeg evalE (oGrid.idx 1499) (oGrid.dm 1499) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1499) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  60460025191108027286914435986744608424047254983777324139063892890925105572⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1499_400 : bothSeg evalE (oGrid.idx 1499) (oGrid.dm 1499) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1499) oGrid.kl oGrid.kr 400 400 ⟨false,
  60460025191108027286914435986744608424047254983777324139063892890925105572⟩ ⟨false, 0⟩ ⟨false,
  132103828997450384962988568761102321923390733155696764203632008029866996386⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1499_800 : bothSeg evalE (oGrid.idx 1499) (oGrid.dm 1499) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1499) oGrid.kl oGrid.kr 400 800 ⟨false,
  132103828997450384962988568761102321923390733155696764203632008029866996386⟩ ⟨false, 0⟩ ⟨false,
  195690647455342866354304916169031079982445908435309314153462330494621489304⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1499_1200 : bothSeg evalE (oGrid.idx 1499) (oGrid.dm 1499) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1499) oGrid.kl oGrid.kr 400 1200 ⟨false,
  195690647455342866354304916169031079982445908435309314153462330494621489304⟩ ⟨false, 0⟩ ⟨false,
  303870345538032360824695028022508490206158898575033481803730060212461587556⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1499_1600 : bothSeg evalE (oGrid.idx 1499) (oGrid.dm 1499) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1499) oGrid.kl oGrid.kr 400 1600 ⟨false,
  303870345538032360824695028022508490206158898575033481803730060212461587556⟩ ⟨false, 0⟩ ⟨false,
  462942540303274271381033414738906290818038073679130212946928171856162369582⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1499_2000 : bothSeg evalE (oGrid.idx 1499) (oGrid.dm 1499) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1499) oGrid.kl oGrid.kr 400 2000 ⟨false,
  462942540303274271381033414738906290818038073679130212946928171856162369582⟩ ⟨false, 0⟩ ⟨false,
  671148894523490720567552201434894991562190754238322005028657963921441078214⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1499_2400 : bothLoop evalE (oGrid.idx 1499) (oGrid.dm 1499) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1499) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  671148894523490720567552201434894991562190754238322005028657963921441078214⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1499 : oGrid.row evalE 1499 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1499_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1499_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1499_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1499_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1499_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1499_2000).1
    (bothLoop_sound b_1499_2400).1))))))

theorem n_row_1499 : nGrid.row evalE 1499 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1499_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1499_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1499_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1499_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1499_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1499_2000).2 (bothLoop_sound b_1499_2400).2))))))

end SandierSerfaty.CertData.Box
