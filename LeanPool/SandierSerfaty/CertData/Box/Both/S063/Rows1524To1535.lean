/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1524–1535

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1524_0 : bothSeg evalE (oGrid.idx 1524) (oGrid.dm 1524) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1524) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  72080918611184533074287269402252099550908014381047533482113416176873633416⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1524_400 : bothSeg evalE (oGrid.idx 1524) (oGrid.dm 1524) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1524) oGrid.kl oGrid.kr 400 400 ⟨false,
  72080918611184533074287269402252099550908014381047533482113416176873633416⟩ ⟨false, 0⟩ ⟨false,
  140741886803806357321574627116830276816279590618929024135229566273832137770⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1524_800 : bothSeg evalE (oGrid.idx 1524) (oGrid.dm 1524) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1524) oGrid.kl oGrid.kr 400 800 ⟨false,
  140741886803806357321574627116830276816279590618929024135229566273832137770⟩ ⟨false, 0⟩ ⟨false,
  210599909801385076156176962236545582776712411527996084025718781746941399468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1524_1200 : bothSeg evalE (oGrid.idx 1524) (oGrid.dm 1524) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1524) oGrid.kl oGrid.kr 400 1200 ⟨false,
  210599909801385076156176962236545582776712411527996084025718781746941399468⟩ ⟨false, 0⟩ ⟨false,
  326440031512081317797254370856344082474720534530409878714590722191155161360⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1524_1600 : bothSeg evalE (oGrid.idx 1524) (oGrid.dm 1524) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1524) oGrid.kl oGrid.kr 400 1600 ⟨false,
  326440031512081317797254370856344082474720534530409878714590722191155161360⟩ ⟨false, 0⟩ ⟨false,
  492219844433181965308630604915060519001096346133591550862228397652489640068⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1524_2000 : bothSeg evalE (oGrid.idx 1524) (oGrid.dm 1524) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1524) oGrid.kl oGrid.kr 400 2000 ⟨false,
  492219844433181965308630604915060519001096346133591550862228397652489640068⟩ ⟨false, 0⟩ ⟨false,
  706373118121827002976865354108799818527317417799406145711538470033686201914⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1524_2400 : bothLoop evalE (oGrid.idx 1524) (oGrid.dm 1524) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1524) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  706373118121827002976865354108799818527317417799406145711538470033686201914⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1524 : oGrid.row evalE 1524 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1524_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1524_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1524_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1524_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1524_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1524_2000).1
    (bothLoop_sound b_1524_2400).1))))))

theorem n_row_1524 : nGrid.row evalE 1524 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1524_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1524_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1524_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1524_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1524_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1524_2000).2 (bothLoop_sound b_1524_2400).2))))))

theorem b_1525_0 : bothSeg evalE (oGrid.idx 1525) (oGrid.dm 1525) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1525) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  72459504513618024672028049150607179631417879219862136065556340865185207326⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1525_400 : bothSeg evalE (oGrid.idx 1525) (oGrid.dm 1525) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1525) oGrid.kl oGrid.kr 400 400 ⟨false,
  72459504513618024672028049150607179631417879219862136065556340865185207326⟩ ⟨false, 0⟩ ⟨false,
  140919308693166709691655750397020509033881393950839436181554892101845535250⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1525_800 : bothSeg evalE (oGrid.idx 1525) (oGrid.dm 1525) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1525) oGrid.kl oGrid.kr 400 800 ⟨false,
  140919308693166709691655750397020509033881393950839436181554892101845535250⟩ ⟨false, 0⟩ ⟨false,
  211075394993234004216805724439197666698572821172579742245180272488911804258⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1525_1200 : bothSeg evalE (oGrid.idx 1525) (oGrid.dm 1525) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1525) oGrid.kl oGrid.kr 400 1200 ⟨false,
  211075394993234004216805724439197666698572821172579742245180272488911804258⟩ ⟨false, 0⟩ ⟨false,
  327221664333054028353137754553809813541355017887479701817878165757518523558⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1525_1600 : bothSeg evalE (oGrid.idx 1525) (oGrid.dm 1525) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1525) oGrid.kl oGrid.kr 400 1600 ⟨false,
  327221664333054028353137754553809813541355017887479701817878165757518523558⟩ ⟨false, 0⟩ ⟨false,
  493269941494145451039556153838785640801262002488097734079998108529658663626⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1525_2000 : bothSeg evalE (oGrid.idx 1525) (oGrid.dm 1525) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1525) oGrid.kl oGrid.kr 400 2000 ⟨false,
  493269941494145451039556153838785640801262002488097734079998108529658663626⟩ ⟨false, 0⟩ ⟨false,
  707661489364239313323238856177248536771646759736294831163905435456642558628⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1525_2400 : bothLoop evalE (oGrid.idx 1525) (oGrid.dm 1525) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1525) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  707661489364239313323238856177248536771646759736294831163905435456642558628⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1525 : oGrid.row evalE 1525 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1525_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1525_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1525_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1525_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1525_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1525_2000).1
    (bothLoop_sound b_1525_2400).1))))))

theorem n_row_1525 : nGrid.row evalE 1525 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1525_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1525_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1525_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1525_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1525_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1525_2000).2 (bothLoop_sound b_1525_2400).2))))))

theorem b_1526_0 : bothSeg evalE (oGrid.idx 1526) (oGrid.dm 1526) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1526) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  72828142612516934978864773051394647578890606444338096092590800673747649312⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1526_400 : bothSeg evalE (oGrid.idx 1526) (oGrid.dm 1526) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1526) oGrid.kl oGrid.kr 400 400 ⟨false,
  72828142612516934978864773051394647578890606444338096092590800673747649312⟩ ⟨false, 0⟩ ⟨false,
  141083156106345336752523517934168242992993724181104333159857147363020330164⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1526_800 : bothSeg evalE (oGrid.idx 1526) (oGrid.dm 1526) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1526) oGrid.kl oGrid.kr 400 800 ⟨false,
  141083156106345336752523517934168242992993724181104333159857147363020330164⟩ ⟨false, 0⟩ ⟨false,
  211539989642293475172814689507862339695014352699082839442319763246830335446⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1526_1200 : bothSeg evalE (oGrid.idx 1526) (oGrid.dm 1526) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1526) oGrid.kl oGrid.kr 400 1200 ⟨false,
  211539989642293475172814689507862339695014352699082839442319763246830335446⟩ ⟨false, 0⟩ ⟨false,
  327992385630688278810364338810893001503927714229619431950163317647953149352⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1526_1600 : bothSeg evalE (oGrid.idx 1526) (oGrid.dm 1526) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1526) oGrid.kl oGrid.kr 400 1600 ⟨false,
  327992385630688278810364338810893001503927714229619431950163317647953149352⟩ ⟨false, 0⟩ ⟨false,
  494309138798552945717441644362291042304301165715021549917807842445818247256⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1526_2000 : bothSeg evalE (oGrid.idx 1526) (oGrid.dm 1526) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1526) oGrid.kl oGrid.kr 400 2000 ⟨false,
  494309138798552945717441644362291042304301165715021549917807842445818247256⟩ ⟨false, 0⟩ ⟨false,
  708938990890973242539596992882487256970371187350775014110087800148904096008⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1526_2400 : bothLoop evalE (oGrid.idx 1526) (oGrid.dm 1526) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1526) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  708938990890973242539596992882487256970371187350775014110087800148904096008⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1526 : oGrid.row evalE 1526 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1526_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1526_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1526_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1526_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1526_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1526_2000).1
    (bothLoop_sound b_1526_2400).1))))))

theorem n_row_1526 : nGrid.row evalE 1526 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1526_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1526_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1526_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1526_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1526_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1526_2000).2 (bothLoop_sound b_1526_2400).2))))))

theorem b_1527_0 : bothSeg evalE (oGrid.idx 1527) (oGrid.dm 1527) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1527) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  73186470113259137539889002132512416148694462598740362087009425450617094512⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1527_400 : bothSeg evalE (oGrid.idx 1527) (oGrid.dm 1527) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1527) oGrid.kl oGrid.kr 400 400 ⟨false,
  73186470113259137539889002132512416148694462598740362087009425450617094512⟩ ⟨false, 0⟩ ⟨false,
  141233397732628163084995694725318808483573432414269293711721616279537618058⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1527_800 : bothSeg evalE (oGrid.idx 1527) (oGrid.dm 1527) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1527) oGrid.kl oGrid.kr 400 800 ⟨false,
  141233397732628163084995694725318808483573432414269293711721616279537618058⟩ ⟨false, 0⟩ ⟨false,
  211993559648679960618311141751544531079175008160385778580395264029318722840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1527_1200 : bothSeg evalE (oGrid.idx 1527) (oGrid.dm 1527) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1527) oGrid.kl oGrid.kr 400 1200 ⟨false,
  211993559648679960618311141751544531079175008160385778580395264029318722840⟩ ⟨false, 0⟩ ⟨false,
  328752061276460982328157622601977896738763069100854911713836283808451903136⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1527_1600 : bothSeg evalE (oGrid.idx 1527) (oGrid.dm 1527) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1527) oGrid.kl oGrid.kr 400 1600 ⟨false,
  328752061276460982328157622601977896738763069100854911713836283808451903136⟩ ⟨false, 0⟩ ⟨false,
  495337302162667571078207140669930374123561266093478114666237990986319571668⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1527_2000 : bothSeg evalE (oGrid.idx 1527) (oGrid.dm 1527) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1527) oGrid.kl oGrid.kr 400 2000 ⟨false,
  495337302162667571078207140669930374123561266093478114666237990986319571668⟩ ⟨false, 0⟩ ⟨false,
  710205488460106427488603566901317668344997221139348663456703308162819084490⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1527_2400 : bothLoop evalE (oGrid.idx 1527) (oGrid.dm 1527) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1527) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  710205488460106427488603566901317668344997221139348663456703308162819084490⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1527 : oGrid.row evalE 1527 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1527_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1527_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1527_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1527_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1527_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1527_2000).1
    (bothLoop_sound b_1527_2400).1))))))

theorem n_row_1527 : nGrid.row evalE 1527 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1527_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1527_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1527_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1527_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1527_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1527_2000).2 (bothLoop_sound b_1527_2400).2))))))

theorem b_1528_0 : bothSeg evalE (oGrid.idx 1528) (oGrid.dm 1528) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1528) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  73534123400753480425653330338625416494512845235543699621273325260376827472⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1528_400 : bothSeg evalE (oGrid.idx 1528) (oGrid.dm 1528) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1528) oGrid.kl oGrid.kr 400 400 ⟨false,
  73534123400753480425653330338625416494512845235543699621273325260376827472⟩ ⟨false, 0⟩ ⟨false,
  141370003306786997193852862196252808070345964042755051271032774657711850026⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1528_800 : bothSeg evalE (oGrid.idx 1528) (oGrid.dm 1528) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1528) oGrid.kl oGrid.kr 400 800 ⟨false,
  141370003306786997193852862196252808070345964042755051271032774657711850026⟩ ⟨false, 0⟩ ⟨false,
  212435971227137341950782671095523738487510108676979974101047175067070205088⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1528_1200 : bothSeg evalE (oGrid.idx 1528) (oGrid.dm 1528) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1528) oGrid.kl oGrid.kr 400 1200 ⟨false,
  212435971227137341950782671095523738487510108676979974101047175067070205088⟩ ⟨false, 0⟩ ⟨false,
  329500557456573198200670688956804517597979434258316657555249516281861536710⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1528_1600 : bothSeg evalE (oGrid.idx 1528) (oGrid.dm 1528) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1528) oGrid.kl oGrid.kr 400 1600 ⟨false,
  329500557456573198200670688956804517597979434258316657555249516281861536710⟩ ⟨false, 0⟩ ⟨false,
  496354297717580107028076440140147600168454207642702891385946478559871686926⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1528_2000 : bothSeg evalE (oGrid.idx 1528) (oGrid.dm 1528) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1528) oGrid.kl oGrid.kr 400 2000 ⟨false,
  496354297717580107028076440140147600168454207642702891385946478559871686926⟩ ⟨false, 0⟩ ⟨false,
  711460848144621361243690695010625756307496854498560851816488711678352179230⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1528_2400 : bothLoop evalE (oGrid.idx 1528) (oGrid.dm 1528) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1528) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  711460848144621361243690695010625756307496854498560851816488711678352179230⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1528 : oGrid.row evalE 1528 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1528_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1528_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1528_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1528_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1528_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1528_2000).1
    (bothLoop_sound b_1528_2400).1))))))

theorem n_row_1528 : nGrid.row evalE 1528 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1528_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1528_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1528_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1528_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1528_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1528_2000).2 (bothLoop_sound b_1528_2400).2))))))

theorem b_1529_0 : bothSeg evalE (oGrid.idx 1529) (oGrid.dm 1529) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1529) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  73870747245689848330171311201369316604535016292565052288290512454603768988⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1529_400 : bothSeg evalE (oGrid.idx 1529) (oGrid.dm 1529) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1529) oGrid.kl oGrid.kr 400 400 ⟨false,
  73870747245689848330171311201369316604535016292565052288290512454603768988⟩ ⟨false, 0⟩ ⟨false,
  141492953919575705580522758654990458059843978708375354716627201328707844906⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1529_800 : bothSeg evalE (oGrid.idx 1529) (oGrid.dm 1529) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1529) oGrid.kl oGrid.kr 400 800 ⟨false,
  141492953919575705580522758654990458059843978708375354716627201328707844906⟩ ⟨false, 0⟩ ⟨false,
  212867105131887761092604994252854953287881102636963144542291361034619053920⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1529_1200 : bothSeg evalE (oGrid.idx 1529) (oGrid.dm 1529) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1529) oGrid.kl oGrid.kr 400 1200 ⟨false,
  212867105131887761092604994252854953287881102636963144542291361034619053920⟩ ⟨false, 0⟩ ⟨false,
  330237754896800756603215722524273757878281593532707917041496806127133306094⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1529_1600 : bothSeg evalE (oGrid.idx 1529) (oGrid.dm 1529) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1529) oGrid.kl oGrid.kr 400 1600 ⟨false,
  330237754896800756603215722524273757878281593532707917041496806127133306094⟩ ⟨false, 0⟩ ⟨false,
  497360006134059450280740291921936655858542479957423403858799311445706816400⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1529_2000 : bothSeg evalE (oGrid.idx 1529) (oGrid.dm 1529) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1529) oGrid.kl oGrid.kr 400 2000 ⟨false,
  497360006134059450280740291921936655858542479957423403858799311445706816400⟩ ⟨false, 0⟩ ⟨false,
  712704950557255772705021991230489943344458838851185836713804414946524982458⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1529_2400 : bothLoop evalE (oGrid.idx 1529) (oGrid.dm 1529) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1529) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  712704950557255772705021991230489943344458838851185836713804414946524982458⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1529 : oGrid.row evalE 1529 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1529_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1529_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1529_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1529_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1529_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1529_2000).1
    (bothLoop_sound b_1529_2400).1))))))

theorem n_row_1529 : nGrid.row evalE 1529 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1529_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1529_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1529_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1529_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1529_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1529_2000).2 (bothLoop_sound b_1529_2400).2))))))

theorem b_1530_0 : bothSeg evalE (oGrid.idx 1530) (oGrid.dm 1530) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1530) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  74195998612643445986446069256402305034012884626874708754412667627655314614⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1530_400 : bothSeg evalE (oGrid.idx 1530) (oGrid.dm 1530) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1530) oGrid.kl oGrid.kr 400 400 ⟨false,
  74195998612643445986446069256402305034012884626874708754412667627655314614⟩ ⟨false, 0⟩ ⟨false,
  141602266236055794603267701536527155809429492638885556058179537009100160548⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1530_800 : bothSeg evalE (oGrid.idx 1530) (oGrid.dm 1530) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1530) oGrid.kl oGrid.kr 400 800 ⟨false,
  141602266236055794603267701536527155809429492638885556058179537009100160548⟩ ⟨false, 0⟩ ⟨false,
  213286878207411573522237571993060173475218588739348671845144959928792247566⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1530_1200 : bothSeg evalE (oGrid.idx 1530) (oGrid.dm 1530) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1530) oGrid.kl oGrid.kr 400 1200 ⟨false,
  213286878207411573522237571993060173475218588739348671845144959928792247566⟩ ⟨false, 0⟩ ⟨false,
  330963570413273986137657870198148146783305836613998592090964205058203261376⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1530_1600 : bothSeg evalE (oGrid.idx 1530) (oGrid.dm 1530) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1530) oGrid.kl oGrid.kr 400 1600 ⟨false,
  330963570413273986137657870198148146783305836613998592090964205058203261376⟩ ⟨false, 0⟩ ⟨false,
  498354344173332176017186575811765162167955822606434627077372087441063890202⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1530_2000 : bothSeg evalE (oGrid.idx 1530) (oGrid.dm 1530) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1530) oGrid.kl oGrid.kr 400 2000 ⟨false,
  498354344173332176017186575811765162167955822606434627077372087441063890202⟩ ⟨false, 0⟩ ⟨false,
  713937712401282109258496826218902945148931561978895754159411612640748817524⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1530_2400 : bothLoop evalE (oGrid.idx 1530) (oGrid.dm 1530) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1530) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  713937712401282109258496826218902945148931561978895754159411612640748817524⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1530 : oGrid.row evalE 1530 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1530_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1530_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1530_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1530_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1530_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1530_2000).1
    (bothLoop_sound b_1530_2400).1))))))

theorem n_row_1530 : nGrid.row evalE 1530 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1530_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1530_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1530_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1530_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1530_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1530_2000).2 (bothLoop_sound b_1530_2400).2))))))

theorem b_1531_0 : bothSeg evalE (oGrid.idx 1531) (oGrid.dm 1531) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1531) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  74509536931183934687381492126234583599740963533083867996516190796764028218⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1531_400 : bothSeg evalE (oGrid.idx 1531) (oGrid.dm 1531) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1531) oGrid.kl oGrid.kr 400 400 ⟨false,
  74509536931183934687381492126234583599740963533083867996516190796764028218⟩ ⟨false, 0⟩ ⟨false,
  141697936344500526544636760917164124518459145163570397669922548302258833206⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1531_800 : bothSeg evalE (oGrid.idx 1531) (oGrid.dm 1531) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1531) oGrid.kl oGrid.kr 400 800 ⟨false,
  141697936344500526544636760917164124518459145163570397669922548302258833206⟩ ⟨false, 0⟩ ⟨false,
  213695189054472079579792556477566375486421192367885409495214881781655546588⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1531_1200 : bothSeg evalE (oGrid.idx 1531) (oGrid.dm 1531) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1531) oGrid.kl oGrid.kr 400 1200 ⟨false,
  213695189054472079579792556477566375486421192367885409495214881781655546588⟩ ⟨false, 0⟩ ⟨false,
  331677902578502220140660258875885202569294603416895108837447069286333690474⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1531_1600 : bothSeg evalE (oGrid.idx 1531) (oGrid.dm 1531) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1531) oGrid.kl oGrid.kr 400 1600 ⟨false,
  331677902578502220140660258875885202569294603416895108837447069286333690474⟩ ⟨false, 0⟩ ⟨false,
  499337210353106878531739983122496311011653131146520601632278812682364805042⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1531_2000 : bothSeg evalE (oGrid.idx 1531) (oGrid.dm 1531) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1531) oGrid.kl oGrid.kr 400 2000 ⟨false,
  499337210353106878531739983122496311011653131146520601632278812682364805042⟩ ⟨false, 0⟩ ⟨false,
  715159032136531798441559263105528365842370819361826538203660574446897794114⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1531_2400 : bothLoop evalE (oGrid.idx 1531) (oGrid.dm 1531) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1531) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  715159032136531798441559263105528365842370819361826538203660574446897794114⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1531 : oGrid.row evalE 1531 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1531_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1531_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1531_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1531_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1531_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1531_2000).1
    (bothLoop_sound b_1531_2400).1))))))

theorem n_row_1531 : nGrid.row evalE 1531 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1531_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1531_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1531_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1531_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1531_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1531_2000).2 (bothLoop_sound b_1531_2400).2))))))

theorem b_1532_0 : bothSeg evalE (oGrid.idx 1532) (oGrid.dm 1532) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1532) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  74811021844273360006593993178454898838931896454231914891893479223399979626⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1532_400 : bothSeg evalE (oGrid.idx 1532) (oGrid.dm 1532) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1532) oGrid.kl oGrid.kr 400 400 ⟨false,
  74811021844273360006593993178454898838931896454231914891893479223399979626⟩ ⟨false, 0⟩ ⟨false,
  141779973022035449906837793821645913744449786543188892004792056477123311934⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1532_800 : bothSeg evalE (oGrid.idx 1532) (oGrid.dm 1532) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1532) oGrid.kl oGrid.kr 400 800 ⟨false,
  141779973022035449906837793821645913744449786543188892004792056477123311934⟩ ⟨false, 0⟩ ⟨false,
  214091951822369488263301543206264540148902071645171995881805686566444640164⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1532_1200 : bothSeg evalE (oGrid.idx 1532) (oGrid.dm 1532) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1532) oGrid.kl oGrid.kr 400 1200 ⟨false,
  214091951822369488263301543206264540148902071645171995881805686566444640164⟩ ⟨false, 0⟩ ⟨false,
  332380665513627535970107673370728176567995692485761771760092097386130039060⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1532_1600 : bothSeg evalE (oGrid.idx 1532) (oGrid.dm 1532) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1532) oGrid.kl oGrid.kr 400 1600 ⟨false,
  332380665513627535970107673370728176567995692485761771760092097386130039060⟩ ⟨false, 0⟩ ⟨false,
  500308518739827745079493811562471668119440136120881866859010179316652375566⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1532_2000 : bothSeg evalE (oGrid.idx 1532) (oGrid.dm 1532) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1532) oGrid.kl oGrid.kr 400 2000 ⟨false,
  500308518739827745079493811562471668119440136120881866859010179316652375566⟩ ⟨false, 0⟩ ⟨false,
  716368823771648742831214415331689757584495444905500456326200250158505806976⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1532_2400 : bothLoop evalE (oGrid.idx 1532) (oGrid.dm 1532) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1532) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  716368823771648742831214415331689757584495444905500456326200250158505806976⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1532 : oGrid.row evalE 1532 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1532_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1532_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1532_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1532_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1532_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1532_2000).1
    (bothLoop_sound b_1532_2400).1))))))

theorem n_row_1532 : nGrid.row evalE 1532 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1532_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1532_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1532_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1532_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1532_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1532_2000).2 (bothLoop_sound b_1532_2400).2))))))

theorem b_1533_0 : bothSeg evalE (oGrid.idx 1533) (oGrid.dm 1533) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1533) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  75100146511670061959322645087096583605943796901522708040565792234485185700⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1533_400 : bothSeg evalE (oGrid.idx 1533) (oGrid.dm 1533) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1533) oGrid.kl oGrid.kr 400 400 ⟨false,
  75100146511670061959322645087096583605943796901522708040565792234485185700⟩ ⟨false, 0⟩ ⟨false,
  141848414291924189612083809116120548038698084828861914601121954159328368882⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1533_800 : bothSeg evalE (oGrid.idx 1533) (oGrid.dm 1533) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1533) oGrid.kl oGrid.kr 400 800 ⟨false,
  141848414291924189612083809116120548038698084828861914601121954159328368882⟩ ⟨false, 0⟩ ⟨false,
  214477108817425634891290155175877814170661864630058039543952404117369307536⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1533_1200 : bothSeg evalE (oGrid.idx 1533) (oGrid.dm 1533) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1533) oGrid.kl oGrid.kr 400 1200 ⟨false,
  214477108817425634891290155175877814170661864630058039543952404117369307536⟩ ⟨false, 0⟩ ⟨false,
  333071801496909248644323697452630003626940594200590424796822415938051589262⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1533_1600 : bothSeg evalE (oGrid.idx 1533) (oGrid.dm 1533) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1533) oGrid.kl oGrid.kr 400 1600 ⟨false,
  333071801496909248644323697452630003626940594200590424796822415938051589262⟩ ⟨false, 0⟩ ⟨false,
  501268211557158884299603171460494664671868778128190086479538046507107091606⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1533_2000 : bothSeg evalE (oGrid.idx 1533) (oGrid.dm 1533) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1533) oGrid.kl oGrid.kr 400 2000 ⟨false,
  501268211557158884299603171460494664671868778128190086479538046507107091606⟩ ⟨false, 0⟩ ⟨false,
  717567029472573569528940734948256977667252629659589225436587365845553094412⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1533_2400 : bothLoop evalE (oGrid.idx 1533) (oGrid.dm 1533) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1533) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  717567029472573569528940734948256977667252629659589225436587365845553094412⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1533 : oGrid.row evalE 1533 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1533_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1533_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1533_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1533_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1533_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1533_2000).1
    (bothLoop_sound b_1533_2400).1))))))

theorem n_row_1533 : nGrid.row evalE 1533 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1533_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1533_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1533_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1533_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1533_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1533_2000).2 (bothLoop_sound b_1533_2400).2))))))

theorem b_1534_0 : bothSeg evalE (oGrid.idx 1534) (oGrid.dm 1534) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1534) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  75376593006045135362205761242344444878981151377394613286442447760289988830⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1534_400 : bothSeg evalE (oGrid.idx 1534) (oGrid.dm 1534) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1534) oGrid.kl oGrid.kr 400 400 ⟨false,
  75376593006045135362205761242344444878981151377394613286442447760289988830⟩ ⟨false, 0⟩ ⟨false,
  141903286891248376674567228893695211223369113019527825515708757034158547732⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1534_800 : bothSeg evalE (oGrid.idx 1534) (oGrid.dm 1534) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1534) oGrid.kl oGrid.kr 400 800 ⟨false,
  141903286891248376674567228893695211223369113019527825515708757034158547732⟩ ⟨false, 0⟩ ⟨false,
  214850596697903572712878524362936208101310591566033811367267250238849303956⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1534_1200 : bothSeg evalE (oGrid.idx 1534) (oGrid.dm 1534) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1534) oGrid.kl oGrid.kr 400 1200 ⟨false,
  214850596697903572712878524362936208101310591566033811367267250238849303956⟩ ⟨false, 0⟩ ⟨false,
  333751247158643278914305903921396674268853069292263190398250320719126876414⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1534_1600 : bothSeg evalE (oGrid.idx 1534) (oGrid.dm 1534) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1534) oGrid.kl oGrid.kr 400 1600 ⟨false,
  333751247158643278914305903921396674268853069292263190398250320719126876414⟩ ⟨false, 0⟩ ⟨false,
  502216225380903529294518072931039484729514416207928623350332259536700927426⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1534_2000 : bothSeg evalE (oGrid.idx 1534) (oGrid.dm 1534) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1534) oGrid.kl oGrid.kr 400 2000 ⟨false,
  502216225380903529294518072931039484729514416207928623350332259536700927426⟩ ⟨false, 0⟩ ⟨false,
  718753585757462754322794992157752631214671753048682741474909860940214894158⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1534_2400 : bothLoop evalE (oGrid.idx 1534) (oGrid.dm 1534) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1534) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  718753585757462754322794992157752631214671753048682741474909860940214894158⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1534 : oGrid.row evalE 1534 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1534_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1534_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1534_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1534_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1534_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1534_2000).1
    (bothLoop_sound b_1534_2400).1))))))

theorem n_row_1534 : nGrid.row evalE 1534 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1534_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1534_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1534_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1534_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1534_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1534_2000).2 (bothLoop_sound b_1534_2400).2))))))

theorem b_1535_0 : bothSeg evalE (oGrid.idx 1535) (oGrid.dm 1535) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1535) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  75640054151143569697979321791638463900180469098764016249648257695736138376⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1535_400 : bothSeg evalE (oGrid.idx 1535) (oGrid.dm 1535) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1535) oGrid.kl oGrid.kr 400 400 ⟨false,
  75640054151143569697979321791638463900180469098764016249648257695736138376⟩ ⟨false, 0⟩ ⟨false,
  141944632884942584862990987502400855084736852994813059588511361004004390906⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1535_800 : bothSeg evalE (oGrid.idx 1535) (oGrid.dm 1535) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1535) oGrid.kl oGrid.kr 400 800 ⟨false,
  141944632884942584862990987502400855084736852994813059588511361004004390906⟩ ⟨false, 0⟩ ⟨false,
  215212367934447633126189032924003413219814488928693636457556640959801535474⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1535_1200 : bothSeg evalE (oGrid.idx 1535) (oGrid.dm 1535) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1535) oGrid.kl oGrid.kr 400 1200 ⟨false,
  215212367934447633126189032924003413219814488928693636457556640959801535474⟩ ⟨false, 0⟩ ⟨false,
  334418954941601990428768720819117909487861976946257509067799183203643813382⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1535_1600 : bothSeg evalE (oGrid.idx 1535) (oGrid.dm 1535) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1535) oGrid.kl oGrid.kr 400 1600 ⟨false,
  334418954941601990428768720819117909487861976946257509067799183203643813382⟩ ⟨false, 0⟩ ⟨false,
  503152512599443710024799298061427266077024947393426552909832707877067106576⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1535_2000 : bothSeg evalE (oGrid.idx 1535) (oGrid.dm 1535) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1535) oGrid.kl oGrid.kr 400 2000 ⟨false,
  503152512599443710024799298061427266077024947393426552909832707877067106576⟩ ⟨false, 0⟩ ⟨false,
  719928444957128215186570223955115084546865864925823590644536764939314141454⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1535_2400 : bothLoop evalE (oGrid.idx 1535) (oGrid.dm 1535) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1535) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  719928444957128215186570223955115084546865864925823590644536764939314141454⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1535 : oGrid.row evalE 1535 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1535_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1535_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1535_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1535_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1535_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1535_2000).1
    (bothLoop_sound b_1535_2400).1))))))

theorem n_row_1535 : nGrid.row evalE 1535 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1535_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1535_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1535_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1535_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1535_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1535_2000).2 (bothLoop_sound b_1535_2400).2))))))

end SandierSerfaty.CertData.Box
