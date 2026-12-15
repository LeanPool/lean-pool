/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1464–1475

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1464_0 : bothSeg evalE (oGrid.idx 1464) (oGrid.dm 1464) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1464) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  43106966538378906142797964137036204228664934380633104536207212530034594752⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1464_400 : bothSeg evalE (oGrid.idx 1464) (oGrid.dm 1464) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1464) oGrid.kl oGrid.kr 400 400 ⟨false,
  43106966538378906142797964137036204228664934380633104536207212530034594752⟩ ⟨false, 0⟩ ⟨false,
  108969660155890871333083698208207232815795225623420179747627987201451474208⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1464_800 : bothSeg evalE (oGrid.idx 1464) (oGrid.dm 1464) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1464) oGrid.kl oGrid.kr 400 800 ⟨false,
  108969660155890871333083698208207232815795225623420179747627987201451474208⟩ ⟨false, 0⟩ ⟨false,
  169045995141065737719141866253030269813769875413215853019143313536018108304⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1464_1200 : bothSeg evalE (oGrid.idx 1464) (oGrid.dm 1464) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1464) oGrid.kl oGrid.kr 400 1200 ⟨false,
  169045995141065737719141866253030269813769875413215853019143313536018108304⟩ ⟨false, 0⟩ ⟨false,
  266480007234377191523867207038285766297172672083263567854520920306020391200⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1464_1600 : bothSeg evalE (oGrid.idx 1464) (oGrid.dm 1464) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1464) oGrid.kl oGrid.kr 400 1600 ⟨false,
  266480007234377191523867207038285766297172672083263567854520920306020391200⟩ ⟨false, 0⟩ ⟨false,
  416175650097107618774429587442295428770195487813728894606959545633906695816⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1464_2000 : bothSeg evalE (oGrid.idx 1464) (oGrid.dm 1464) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1464) oGrid.kl oGrid.kr 400 2000 ⟨false,
  416175650097107618774429587442295428770195487813728894606959545633906695816⟩ ⟨false, 0⟩ ⟨false,
  616089694868060669334498542573385648304118639717568059119924904763712839334⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1464_2400 : bothLoop evalE (oGrid.idx 1464) (oGrid.dm 1464) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1464) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  616089694868060669334498542573385648304118639717568059119924904763712839334⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1464 : oGrid.row evalE 1464 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1464_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1464_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1464_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1464_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1464_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1464_2000).1
    (bothLoop_sound b_1464_2400).1))))))

theorem n_row_1464 : nGrid.row evalE 1464 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1464_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1464_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1464_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1464_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1464_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1464_2000).2 (bothLoop_sound b_1464_2400).2))))))

theorem b_1465_0 : bothSeg evalE (oGrid.idx 1465) (oGrid.dm 1465) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1465) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  43572657228800743590264848619604486810297539818590163963913259995243371046⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1465_400 : bothSeg evalE (oGrid.idx 1465) (oGrid.dm 1465) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1465) oGrid.kl oGrid.kr 400 400 ⟨false,
  43572657228800743590264848619604486810297539818590163963913259995243371046⟩ ⟨false, 0⟩ ⟨false,
  109762255475659953174703067380902626508865244366116899562668378905723279246⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1465_800 : bothSeg evalE (oGrid.idx 1465) (oGrid.dm 1465) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1465) oGrid.kl oGrid.kr 400 800 ⟨false,
  109762255475659953174703067380902626508865244366116899562668378905723279246⟩ ⟨false, 0⟩ ⟨false,
  169852780234890687171298425701178740097654304046234432587648772938429995380⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1465_1200 : bothSeg evalE (oGrid.idx 1465) (oGrid.dm 1465) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1465) oGrid.kl oGrid.kr 400 1200 ⟨false,
  169852780234890687171298425701178740097654304046234432587648772938429995380⟩ ⟨false, 0⟩ ⟨false,
  267594142582884660190432625978091836670576612340333533039409995656441293992⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1465_1600 : bothSeg evalE (oGrid.idx 1465) (oGrid.dm 1465) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1465) oGrid.kl oGrid.kr 400 1600 ⟨false,
  267594142582884660190432625978091836670576612340333533039409995656441293992⟩ ⟨false, 0⟩ ⟨false,
  417557438621933373838836675369395370964055115023507063646040187176284422346⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1465_2000 : bothSeg evalE (oGrid.idx 1465) (oGrid.dm 1465) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1465) oGrid.kl oGrid.kr 400 2000 ⟨false,
  417557438621933373838836675369395370964055115023507063646040187176284422346⟩ ⟨false, 0⟩ ⟨false,
  617707845675404935535755498437283196031398368871768232040945207200079482386⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1465_2400 : bothLoop evalE (oGrid.idx 1465) (oGrid.dm 1465) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1465) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  617707845675404935535755498437283196031398368871768232040945207200079482386⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1465 : oGrid.row evalE 1465 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1465_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1465_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1465_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1465_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1465_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1465_2000).1
    (bothLoop_sound b_1465_2400).1))))))

theorem n_row_1465 : nGrid.row evalE 1465 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1465_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1465_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1465_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1465_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1465_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1465_2000).2 (bothLoop_sound b_1465_2400).2))))))

theorem b_1466_0 : bothSeg evalE (oGrid.idx 1466) (oGrid.dm 1466) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1466) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  44040317866963531053531774454148959774302607697613929261177558540908527048⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1466_400 : bothSeg evalE (oGrid.idx 1466) (oGrid.dm 1466) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1466) oGrid.kl oGrid.kr 400 400 ⟨false,
  44040317866963531053531774454148959774302607697613929261177558540908527048⟩ ⟨false, 0⟩ ⟨false,
  110548828511695760701362481073148289314379686575541030890334394747823682650⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1466_800 : bothSeg evalE (oGrid.idx 1466) (oGrid.dm 1466) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1466) oGrid.kl oGrid.kr 400 800 ⟨false,
  110548828511695760701362481073148289314379686575541030890334394747823682650⟩ ⟨false, 0⟩ ⟨false,
  170657782206659800033178578877717222638043747844641505165809515714215723298⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1466_1200 : bothSeg evalE (oGrid.idx 1466) (oGrid.dm 1466) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1466) oGrid.kl oGrid.kr 400 1200 ⟨false,
  170657782206659800033178578877717222638043747844641505165809515714215723298⟩ ⟨false, 0⟩ ⟨false,
  268706475733033991428687188244253044524405344853986912229753165254876400992⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1466_1600 : bothSeg evalE (oGrid.idx 1466) (oGrid.dm 1466) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1466) oGrid.kl oGrid.kr 400 1600 ⟨false,
  268706475733033991428687188244253044524405344853986912229753165254876400992⟩ ⟨false, 0⟩ ⟨false,
  418937440223854393928260982044604191382087763108295903189572512937983762706⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1466_2000 : bothSeg evalE (oGrid.idx 1466) (oGrid.dm 1466) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1466) oGrid.kl oGrid.kr 400 2000 ⟨false,
  418937440223854393928260982044604191382087763108295903189572512937983762706⟩ ⟨false, 0⟩ ⟨false,
  619324243236122537213630762878869139369132158413571761691120072113423176268⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1466_2400 : bothLoop evalE (oGrid.idx 1466) (oGrid.dm 1466) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1466) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  619324243236122537213630762878869139369132158413571761691120072113423176268⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1466 : oGrid.row evalE 1466 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1466_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1466_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1466_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1466_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1466_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1466_2000).1
    (bothLoop_sound b_1466_2400).1))))))

theorem n_row_1466 : nGrid.row evalE 1466 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1466_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1466_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1466_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1466_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1466_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1466_2000).2 (bothLoop_sound b_1466_2400).2))))))

theorem b_1467_0 : bothSeg evalE (oGrid.idx 1467) (oGrid.dm 1467) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1467) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  44509976816158850611421632705195059526695693284690485934905022386230994982⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1467_400 : bothSeg evalE (oGrid.idx 1467) (oGrid.dm 1467) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1467) oGrid.kl oGrid.kr 400 400 ⟨false,
  44509976816158850611421632705195059526695693284690485934905022386230994982⟩ ⟨false, 0⟩ ⟨false,
  111329198432333250968298039051551618888219959008407832570838376737112687602⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1467_800 : bothSeg evalE (oGrid.idx 1467) (oGrid.dm 1467) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1467) oGrid.kl oGrid.kr 400 800 ⟨false,
  111329198432333250968298039051551618888219959008407832570838376737112687602⟩ ⟨false, 0⟩ ⟨false,
  171460938975393563565176627681611182632059189112159735373014888083133651298⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1467_1200 : bothSeg evalE (oGrid.idx 1467) (oGrid.dm 1467) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1467) oGrid.kl oGrid.kr 400 1200 ⟨false,
  171460938975393563565176627681611182632059189112159735373014888083133651298⟩ ⟨false, 0⟩ ⟨false,
  269816944568969279061192592084803039055329514775837514107508314576610947322⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1467_1600 : bothSeg evalE (oGrid.idx 1467) (oGrid.dm 1467) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1467) oGrid.kl oGrid.kr 400 1600 ⟨false,
  269816944568969279061192592084803039055329514775837514107508314576610947322⟩ ⟨false, 0⟩ ⟨false,
  420315592725277745979573859611649228971627569252040997333981379983093373012⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1467_2000 : bothSeg evalE (oGrid.idx 1467) (oGrid.dm 1467) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1467) oGrid.kl oGrid.kr 400 2000 ⟨false,
  420315592725277745979573859611649228971627569252040997333981379983093373012⟩ ⟨false, 0⟩ ⟨false,
  620938825309657933598989097604947290517842359149390092906086418228003112044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1467_2400 : bothLoop evalE (oGrid.idx 1467) (oGrid.dm 1467) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1467) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  620938825309657933598989097604947290517842359149390092906086418228003112044⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1467 : oGrid.row evalE 1467 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1467_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1467_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1467_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1467_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1467_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1467_2000).1
    (bothLoop_sound b_1467_2400).1))))))

theorem n_row_1467 : nGrid.row evalE 1467 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1467_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1467_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1467_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1467_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1467_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1467_2000).2 (bothLoop_sound b_1467_2400).2))))))

theorem b_1468_0 : bothSeg evalE (oGrid.idx 1468) (oGrid.dm 1468) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1468) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  44981662897400458934763799790328468851312931971116981187720640936658572290⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1468_400 : bothSeg evalE (oGrid.idx 1468) (oGrid.dm 1468) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1468) oGrid.kl oGrid.kr 400 400 ⟨false,
  44981662897400458934763799790328468851312931971116981187720640936658572290⟩ ⟨false, 0⟩ ⟨false,
  112103212248373103456982673684865534780157573245588444412686409046023661940⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1468_800 : bothSeg evalE (oGrid.idx 1468) (oGrid.dm 1468) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1468) oGrid.kl oGrid.kr 400 800 ⟨false,
  112103212248373103456982673684865534780157573245588444412686409046023661940⟩ ⟨false, 0⟩ ⟨false,
  172262206986297526247148330540727764638965198884200466132657233776707704476⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1468_1200 : bothSeg evalE (oGrid.idx 1468) (oGrid.dm 1468) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1468) oGrid.kl oGrid.kr 400 1200 ⟨false,
  172262206986297526247148330540727764638965198884200466132657233776707704476⟩ ⟨false, 0⟩ ⟨false,
  270925505501130907543815248242077106208248067340752309095091851991902181710⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1468_1600 : bothSeg evalE (oGrid.idx 1468) (oGrid.dm 1468) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1468) oGrid.kl oGrid.kr 400 1600 ⟨false,
  270925505501130907543815248242077106208248067340752309095091851991902181710⟩ ⟨false, 0⟩ ⟨false,
  421691852475020680208264953580806349243623083045914249627671787048207217294⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1468_2000 : bothSeg evalE (oGrid.idx 1468) (oGrid.dm 1468) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1468) oGrid.kl oGrid.kr 400 2000 ⟨false,
  421691852475020680208264953580806349243623083045914249627671787048207217294⟩ ⟨false, 0⟩ ⟨false,
  622551548181947734867479739843621817153983758500717476145662668128111817938⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1468_2400 : bothLoop evalE (oGrid.idx 1468) (oGrid.dm 1468) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1468) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  622551548181947734867479739843621817153983758500717476145662668128111817938⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1468 : oGrid.row evalE 1468 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1468_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1468_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1468_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1468_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1468_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1468_2000).1
    (bothLoop_sound b_1468_2400).1))))))

theorem n_row_1468 : nGrid.row evalE 1468 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1468_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1468_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1468_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1468_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1468_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1468_2000).2 (bothLoop_sound b_1468_2400).2))))))

theorem b_1469_0 : bothSeg evalE (oGrid.idx 1469) (oGrid.dm 1469) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1469) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  45455396001730384973425415391792687783805705435446731337082966662729483558⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1469_400 : bothSeg evalE (oGrid.idx 1469) (oGrid.dm 1469) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1469) oGrid.kl oGrid.kr 400 400 ⟨false,
  45455396001730384973425415391792687783805705435446731337082966662729483558⟩ ⟨false, 0⟩ ⟨false,
  112870703527986583411271005156326020822388196010163173171840495421793520138⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1469_800 : bothSeg evalE (oGrid.idx 1469) (oGrid.dm 1469) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1469) oGrid.kl oGrid.kr 400 800 ⟨false,
  112870703527986583411271005156326020822388196010163173171840495421793520138⟩ ⟨false, 0⟩ ⟨false,
  173061528645202811687556506769763533925404355855035465196309235069259287954⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1469_1200 : bothSeg evalE (oGrid.idx 1469) (oGrid.dm 1469) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1469) oGrid.kl oGrid.kr 400 1200 ⟨false,
  173061528645202811687556506769763533925404355855035465196309235069259287954⟩ ⟨false, 0⟩ ⟨false,
  272032100900695808636412536081560295048129561104285936722243308108931335118⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1469_1600 : bothSeg evalE (oGrid.idx 1469) (oGrid.dm 1469) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1469) oGrid.kl oGrid.kr 400 1600 ⟨false,
  272032100900695808636412536081560295048129561104285936722243308108931335118⟩ ⟨false, 0⟩ ⟨false,
  423066161782750707021780454081610402079080767427661040343773044921501923432⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1469_2000 : bothSeg evalE (oGrid.idx 1469) (oGrid.dm 1469) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1469) oGrid.kl oGrid.kr 400 2000 ⟨false,
  423066161782750707021780454081610402079080767427661040343773044921501923432⟩ ⟨false, 0⟩ ⟨false,
  624162354099860699250278228371465012292924309888773821423148673418105099008⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1469_2400 : bothLoop evalE (oGrid.idx 1469) (oGrid.dm 1469) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1469) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  624162354099860699250278228371465012292924309888773821423148673418105099008⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1469 : oGrid.row evalE 1469 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1469_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1469_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1469_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1469_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1469_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1469_2000).1
    (bothLoop_sound b_1469_2400).1))))))

theorem n_row_1469 : nGrid.row evalE 1469 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1469_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1469_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1469_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1469_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1469_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1469_2000).2 (bothLoop_sound b_1469_2400).2))))))

theorem b_1470_0 : bothSeg evalE (oGrid.idx 1470) (oGrid.dm 1470) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1470) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  45931196618497790089209303480693357131860540877622271792819009914835252446⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1470_400 : bothSeg evalE (oGrid.idx 1470) (oGrid.dm 1470) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1470) oGrid.kl oGrid.kr 400 400 ⟨false,
  45931196618497790089209303480693357131860540877622271792819009914835252446⟩ ⟨false, 0⟩ ⟨false,
  113631521246788607228329360436813095822346592469341714581640112787690904290⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1470_800 : bothSeg evalE (oGrid.idx 1470) (oGrid.dm 1470) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1470) oGrid.kl oGrid.kr 400 800 ⟨false,
  113631521246788607228329360436813095822346592469341714581640112787690904290⟩ ⟨false, 0⟩ ⟨false,
  173858852997077711987611351449561982918657307814836238297080921812745243752⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1470_1200 : bothSeg evalE (oGrid.idx 1470) (oGrid.dm 1470) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1470) oGrid.kl oGrid.kr 400 1200 ⟨false,
  173858852997077711987611351449561982918657307814836238297080921812745243752⟩ ⟨false, 0⟩ ⟨false,
  273136679778088798081163154751548873227670236025221330174630071866204053602⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1470_1600 : bothSeg evalE (oGrid.idx 1470) (oGrid.dm 1470) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1470) oGrid.kl oGrid.kr 400 1600 ⟨false,
  273136679778088798081163154751548873227670236025221330174630071866204053602⟩ ⟨false, 0⟩ ⟨false,
  424438469597496754171371876294473382824004258182423730281254560243351118574⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1470_2000 : bothSeg evalE (oGrid.idx 1470) (oGrid.dm 1470) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1470) oGrid.kl oGrid.kr 400 2000 ⟨false,
  424438469597496754171371876294473382824004258182423730281254560243351118574⟩ ⟨false, 0⟩ ⟨false,
  625771191949708810388658934705915117645285729327859076850528799952667550694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1470_2400 : bothLoop evalE (oGrid.idx 1470) (oGrid.dm 1470) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1470) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  625771191949708810388658934705915117645285729327859076850528799952667550694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1470 : oGrid.row evalE 1470 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1470_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1470_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1470_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1470_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1470_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1470_2000).1
    (bothLoop_sound b_1470_2400).1))))))

theorem n_row_1470 : nGrid.row evalE 1470 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1470_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1470_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1470_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1470_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1470_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1470_2000).2 (bothLoop_sound b_1470_2400).2))))))

theorem b_1471_0 : bothSeg evalE (oGrid.idx 1471) (oGrid.dm 1471) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1471) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  46409074124481709747798618662048542858210884862002174518463985156618606210⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1471_400 : bothSeg evalE (oGrid.idx 1471) (oGrid.dm 1471) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1471) oGrid.kl oGrid.kr 400 400 ⟨false,
  46409074124481709747798618662048542858210884862002174518463985156618606210⟩ ⟨false, 0⟩ ⟨false,
  114385480385600340868475224303901032130537734052662140455207567276697337668⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1471_800 : bothSeg evalE (oGrid.idx 1471) (oGrid.dm 1471) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1471) oGrid.kl oGrid.kr 400 800 ⟨false,
  114385480385600340868475224303901032130537734052662140455207567276697337668⟩ ⟨false, 0⟩ ⟨false,
  174654091110468453004012858585492597792563228316030638372009647228647661808⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1471_1200 : bothSeg evalE (oGrid.idx 1471) (oGrid.dm 1471) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1471) oGrid.kl oGrid.kr 400 1200 ⟨false,
  174654091110468453004012858585492597792563228316030638372009647228647661808⟩ ⟨false, 0⟩ ⟨false,
  274239153167423084731043014457701981910242824476082469191637367089863822888⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1471_1600 : bothSeg evalE (oGrid.idx 1471) (oGrid.dm 1471) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1471) oGrid.kl oGrid.kr 400 1600 ⟨false,
  274239153167423084731043014457701981910242824476082469191637367089863822888⟩ ⟨false, 0⟩ ⟨false,
  425808686892089496584857576808722424057968442306853858604654940110556562600⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1471_2000 : bothSeg evalE (oGrid.idx 1471) (oGrid.dm 1471) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1471) oGrid.kl oGrid.kr 400 2000 ⟨false,
  425808686892089496584857576808722424057968442306853858604654940110556562600⟩ ⟨false, 0⟩ ⟨false,
  627377972641687527375081833398958413566756760376491421704926727514623561994⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1471_2400 : bothLoop evalE (oGrid.idx 1471) (oGrid.dm 1471) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1471) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  627377972641687527375081833398958413566756760376491421704926727514623561994⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1471 : oGrid.row evalE 1471 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1471_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1471_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1471_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1471_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1471_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1471_2000).1
    (bothLoop_sound b_1471_2400).1))))))

theorem n_row_1471 : nGrid.row evalE 1471 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1471_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1471_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1471_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1471_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1471_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1471_2000).2 (bothLoop_sound b_1471_2400).2))))))

theorem b_1472_0 : bothSeg evalE (oGrid.idx 1472) (oGrid.dm 1472) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1472) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  46889036486751654584085063911026023287396741596834590672023382843845152172⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1472_400 : bothSeg evalE (oGrid.idx 1472) (oGrid.dm 1472) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1472) oGrid.kl oGrid.kr 400 400 ⟨false,
  46889036486751654584085063911026023287396741596834590672023382843845152172⟩ ⟨false, 0⟩ ⟨false,
  115132454849506718574453954191199172367204357981088732779063277140611877536⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1472_800 : bothSeg evalE (oGrid.idx 1472) (oGrid.dm 1472) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1472) oGrid.kl oGrid.kr 400 800 ⟨false,
  115132454849506718574453954191199172367204357981088732779063277140611877536⟩ ⟨false, 0⟩ ⟨false,
  175447214623480190517507153269552115885540729600243057225942382806974472074⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1472_1200 : bothSeg evalE (oGrid.idx 1472) (oGrid.dm 1472) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1472) oGrid.kl oGrid.kr 400 1200 ⟨false,
  175447214623480190517507153269552115885540729600243057225942382806974472074⟩ ⟨false, 0⟩ ⟨false,
  275339492672481011134554334166689146088411035794074735100870620660280696288⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1472_1600 : bothSeg evalE (oGrid.idx 1472) (oGrid.dm 1472) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1472) oGrid.kl oGrid.kr 400 1600 ⟨false,
  275339492672481011134554334166689146088411035794074735100870620660280696288⟩ ⟨false, 0⟩ ⟨false,
  427176785209141917886304545476433531062671777373827656375261426414704473916⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1472_2000 : bothSeg evalE (oGrid.idx 1472) (oGrid.dm 1472) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1472) oGrid.kl oGrid.kr 400 2000 ⟨false,
  427176785209141917886304545476433531062671777373827656375261426414704473916⟩ ⟨false, 0⟩ ⟨false,
  628982667655856266487081294126243452333760688148979544904359141001343685512⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1472_2400 : bothLoop evalE (oGrid.idx 1472) (oGrid.dm 1472) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1472) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  628982667655856266487081294126243452333760688148979544904359141001343685512⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1472 : oGrid.row evalE 1472 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1472_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1472_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1472_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1472_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1472_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1472_2000).1
    (bothLoop_sound b_1472_2400).1))))))

theorem n_row_1472 : nGrid.row evalE 1472 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1472_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1472_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1472_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1472_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1472_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1472_2000).2 (bothLoop_sound b_1472_2400).2))))))

theorem b_1473_0 : bothSeg evalE (oGrid.idx 1473) (oGrid.dm 1473) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1473) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  47371084606775353470949213603576597516118868667282291416956192866221306498⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1473_400 : bothSeg evalE (oGrid.idx 1473) (oGrid.dm 1473) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1473) oGrid.kl oGrid.kr 400 400 ⟨false,
  47371084606775353470949213603576597516118868667282291416956192866221306498⟩ ⟨false, 0⟩ ⟨false,
  115872252397284560458376171711091635035250601378582283852123229257924453302⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1473_800 : bothSeg evalE (oGrid.idx 1473) (oGrid.dm 1473) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1473) oGrid.kl oGrid.kr 400 800 ⟨false,
  115872252397284560458376171711091635035250601378582283852123229257924453302⟩ ⟨false, 0⟩ ⟨false,
  176238113071014778048535263954474342269479952889697156644926317165849753920⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1473_1200 : bothSeg evalE (oGrid.idx 1473) (oGrid.dm 1473) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1473) oGrid.kl oGrid.kr 400 1200 ⟨false,
  176238113071014778048535263954474342269479952889697156644926317165849753920⟩ ⟨false, 0⟩ ⟨false,
  276437587793951566316884159886602524099622474414668084492417363900261216076⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1473_1600 : bothSeg evalE (oGrid.idx 1473) (oGrid.dm 1473) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1473) oGrid.kl oGrid.kr 400 1600 ⟨false,
  276437587793951566316884159886602524099622474414668084492417363900261216076⟩ ⟨false, 0⟩ ⟨false,
  428542653988286644342705676779345668326716495209337437019587784136336351390⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1473_2000 : bothSeg evalE (oGrid.idx 1473) (oGrid.dm 1473) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1473) oGrid.kl oGrid.kr 400 2000 ⟨false,
  428542653988286644342705676779345668326716495209337437019587784136336351390⟩ ⟨false, 0⟩ ⟨false,
  630585166369375655354311261434180322902220683499600146441564005139931409492⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1473_2400 : bothLoop evalE (oGrid.idx 1473) (oGrid.dm 1473) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1473) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  630585166369375655354311261434180322902220683499600146441564005139931409492⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1473 : oGrid.row evalE 1473 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1473_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1473_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1473_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1473_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1473_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1473_2000).1
    (bothLoop_sound b_1473_2400).1))))))

theorem n_row_1473 : nGrid.row evalE 1473 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1473_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1473_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1473_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1473_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1473_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1473_2000).2 (bothLoop_sound b_1473_2400).2))))))

theorem b_1474_0 : bothSeg evalE (oGrid.idx 1474) (oGrid.dm 1474) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1474) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  47855216378757211121869598295957429187915293271632296402683538350223227138⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1474_400 : bothSeg evalE (oGrid.idx 1474) (oGrid.dm 1474) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1474) oGrid.kl oGrid.kr 400 400 ⟨false,
  47855216378757211121869598295957429187915293271632296402683538350223227138⟩ ⟨false, 0⟩ ⟨false,
  116604752068020107514967385430090073251770838944947346355059481791603770686⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1474_800 : bothSeg evalE (oGrid.idx 1474) (oGrid.dm 1474) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1474) oGrid.kl oGrid.kr 400 800 ⟨false,
  116604752068020107514967385430090073251770838944947346355059481791603770686⟩ ⟨false, 0⟩ ⟨false,
  177026749770113682340859511120964478151545906555533474977351034171069151280⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1474_1200 : bothSeg evalE (oGrid.idx 1474) (oGrid.dm 1474) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1474) oGrid.kl oGrid.kr 400 1200 ⟨false,
  177026749770113682340859511120964478151545906555533474977351034171069151280⟩ ⟨false, 0⟩ ⟨false,
  277533401814773046777276979467424553678257680973771386719471715761284593708⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1474_1600 : bothSeg evalE (oGrid.idx 1474) (oGrid.dm 1474) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1474) oGrid.kl oGrid.kr 400 1600 ⟨false,
  277533401814773046777276979467424553678257680973771386719471715761284593708⟩ ⟨false, 0⟩ ⟨false,
  429906256451518427257335308140029999027080042239868940170774222434560778312⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1474_2000 : bothSeg evalE (oGrid.idx 1474) (oGrid.dm 1474) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1474) oGrid.kl oGrid.kr 400 2000 ⟨false,
  429906256451518427257335308140029999027080042239868940170774222434560778312⟩ ⟨false, 0⟩ ⟨false,
  632185431941849935578707692921809129950607386260057100580977133596586026386⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1474_2400 : bothLoop evalE (oGrid.idx 1474) (oGrid.dm 1474) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1474) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  632185431941849935578707692921809129950607386260057100580977133596586026386⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1474 : oGrid.row evalE 1474 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1474_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1474_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1474_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1474_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1474_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1474_2000).1
    (bothLoop_sound b_1474_2400).1))))))

theorem n_row_1474 : nGrid.row evalE 1474 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1474_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1474_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1474_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1474_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1474_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1474_2000).2 (bothLoop_sound b_1474_2400).2))))))

theorem b_1475_0 : bothSeg evalE (oGrid.idx 1475) (oGrid.dm 1475) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1475) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  48341417937332352262247899942942952236829676547381647435416125323215015278⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1475_400 : bothSeg evalE (oGrid.idx 1475) (oGrid.dm 1475) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1475) oGrid.kl oGrid.kr 400 400 ⟨false,
  48341417937332352262247899942942952236829676547381647435416125323215015278⟩ ⟨false, 0⟩ ⟨false,
  117329777914648905107992468875833891403830348272973982203505896569709439162⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1475_800 : bothSeg evalE (oGrid.idx 1475) (oGrid.dm 1475) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1475) oGrid.kl oGrid.kr 400 800 ⟨false,
  117329777914648905107992468875833891403830348272973982203505896569709439162⟩ ⟨false, 0⟩ ⟨false,
  177813025973536845123393016183836600660657929896708978349026600323155611072⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1475_1200 : bothSeg evalE (oGrid.idx 1475) (oGrid.dm 1475) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1475) oGrid.kl oGrid.kr 400 1200 ⟨false,
  177813025973536845123393016183836600660657929896708978349026600323155611072⟩ ⟨false, 0⟩ ⟨false,
  278626835953711664311748253211610127492241143875731108737882109329017437954⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1475_1600 : bothSeg evalE (oGrid.idx 1475) (oGrid.dm 1475) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1475) oGrid.kl oGrid.kr 400 1600 ⟨false,
  278626835953711664311748253211610127492241143875731108737882109329017437954⟩ ⟨false, 0⟩ ⟨false,
  431267493756772572418807082558517167491249321538399177022920837066265811640⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1475_2000 : bothSeg evalE (oGrid.idx 1475) (oGrid.dm 1475) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1475) oGrid.kl oGrid.kr 400 2000 ⟨false,
  431267493756772572418807082558517167491249321538399177022920837066265811640⟩ ⟨false, 0⟩ ⟨false,
  633783365468905312417069320860009880459677260032002263713336899954334438262⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1475_2400 : bothLoop evalE (oGrid.idx 1475) (oGrid.dm 1475) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1475) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  633783365468905312417069320860009880459677260032002263713336899954334438262⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1475 : oGrid.row evalE 1475 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1475_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1475_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1475_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1475_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1475_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1475_2000).1
    (bothLoop_sound b_1475_2400).1))))))

theorem n_row_1475 : nGrid.row evalE 1475 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1475_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1475_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1475_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1475_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1475_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1475_2000).2 (bothLoop_sound b_1475_2400).2))))))

end SandierSerfaty.CertData.Box
