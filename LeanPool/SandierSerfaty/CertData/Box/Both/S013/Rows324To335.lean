/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 324–335

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_324_0 : bothSeg evalE (oGrid.idx 324) (oGrid.dm 324) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 324) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1466151991266392746009239777748711768923894432121104237391956310805391176882⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_324_400 : bothSeg evalE (oGrid.idx 324) (oGrid.dm 324) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 324) oGrid.kl oGrid.kr 400 400 ⟨false,
  1466151991266392746009239777748711768923894432121104237391956310805391176882⟩ ⟨false, 0⟩ ⟨false,
  2357227816036402931717977491711145200903419441851492513417602921137422477650⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_324_800 : bothSeg evalE (oGrid.idx 324) (oGrid.dm 324) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 324) oGrid.kl oGrid.kr 400 800 ⟨false,
  2357227816036402931717977491711145200903419441851492513417602921137422477650⟩ ⟨false, 0⟩ ⟨false,
  2649385560515198506498186646131874579431825560661446835425776132932397676564⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_324_1200 : bothSeg evalE (oGrid.idx 324) (oGrid.dm 324) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 324) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2649385560515198506498186646131874579431825560661446835425776132932397676564⟩ ⟨false, 0⟩ ⟨false,
  2635453320230654079209028435263094829166292259374680596201113054654173832300⟩ ⟨false,
  32474409657722535269799510833324107779613086153207325792266926322605784688⟩ = true := by
  decide +kernel

theorem b_324_1600 : bothSeg evalE (oGrid.idx 324) (oGrid.dm 324) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 324) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2635453320230654079209028435263094829166292259374680596201113054654173832300⟩ ⟨false,
  32474409657722535269799510833324107779613086153207325792266926322605784688⟩ ⟨false,
  2477117876556794097734388283917072755956408822302567472816446500333680369738⟩ ⟨false,
  190809853331582516744439662179346180989496523225320449176933480643099247250⟩ = true := by
  decide +kernel

theorem b_324_2000 : bothSeg evalE (oGrid.idx 324) (oGrid.dm 324) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 324) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2477117876556794097734388283917072755956408822302567472816446500333680369738⟩ ⟨false,
  190809853331582516744439662179346180989496523225320449176933480643099247250⟩ ⟨false,
  2472603741830169186364269268156550545210966379634227861335435208173356469784⟩ ⟨false,
  201926683617012001522014964506417323702193765863246602127608992751607277812⟩ = true := by
  decide +kernel

theorem b_324_2400 : bothLoop evalE (oGrid.idx 324) (oGrid.dm 324) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 324) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2472603741830169186364269268156550545210966379634227861335435208173356469784⟩ ⟨false,
  201926683617012001522014964506417323702193765863246602127608992751607277812⟩ = true := by
  decide +kernel

theorem o_row_324 : oGrid.row evalE 324 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_324_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_324_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_324_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_324_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_324_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_324_2000).1
    (bothLoop_sound b_324_2400).1))))))

theorem n_row_324 : nGrid.row evalE 324 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_324_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_324_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_324_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_324_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_324_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_324_2000).2 (bothLoop_sound b_324_2400).2))))))

theorem b_325_0 : bothSeg evalE (oGrid.idx 325) (oGrid.dm 325) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 325) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1459548043087839923940331451013856413916724386592026056991042475648774345554⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_325_400 : bothSeg evalE (oGrid.idx 325) (oGrid.dm 325) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 325) oGrid.kl oGrid.kr 400 400 ⟨false,
  1459548043087839923940331451013856413916724386592026056991042475648774345554⟩ ⟨false, 0⟩ ⟨false,
  2346409070345342727154694075492042121944329199175802320452633539973427892022⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_325_800 : bothSeg evalE (oGrid.idx 325) (oGrid.dm 325) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 325) oGrid.kl oGrid.kr 400 800 ⟨false,
  2346409070345342727154694075492042121944329199175802320452633539973427892022⟩ ⟨false, 0⟩ ⟨false,
  2636818559972956773808863053948756604454634574922212315411406463243653981326⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_325_1200 : bothSeg evalE (oGrid.idx 325) (oGrid.dm 325) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 325) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2636818559972956773808863053948756604454634574922212315411406463243653981326⟩ ⟨false, 0⟩ ⟨false,
  2622524156795966211142560605419431081124210291336019712252742682919516421952⟩ ⟨false,
  32556021074315544467515007816666507390515044822072008500857428538044573164⟩ = true := by
  decide +kernel

theorem b_325_1600 : bothSeg evalE (oGrid.idx 325) (oGrid.dm 325) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 325) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2622524156795966211142560605419431081124210291336019712252742682919516421952⟩ ⟨false,
  32556021074315544467515007816666507390515044822072008500857428538044573164⟩ ⟨false,
  2464319350273595969506375515298819250502926019884786867652629786150931277988⟩ ⟨false,
  190760827596685786103700097937278338011799316273304853100970325306629717128⟩ = true := by
  decide +kernel

theorem b_325_2000 : bothSeg evalE (oGrid.idx 325) (oGrid.dm 325) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 325) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2464319350273595969506375515298819250502926019884786867652629786150931277988⟩ ⟨false,
  190760827596685786103700097937278338011799316273304853100970325306629717128⟩ ⟨false,
  2459960414474807415056868791369562677865152096515354983505986532095900883210⟩ ⟨false,
  201755746395049473553296625297548194465593364616374042732089805653346803456⟩ = true := by
  decide +kernel

theorem b_325_2400 : bothLoop evalE (oGrid.idx 325) (oGrid.dm 325) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 325) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2459960414474807415056868791369562677865152096515354983505986532095900883210⟩ ⟨false,
  201755746395049473553296625297548194465593364616374042732089805653346803456⟩ = true := by
  decide +kernel

theorem o_row_325 : oGrid.row evalE 325 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_325_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_325_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_325_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_325_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_325_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_325_2000).1
    (bothLoop_sound b_325_2400).1))))))

theorem n_row_325 : nGrid.row evalE 325 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_325_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_325_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_325_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_325_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_325_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_325_2000).2 (bothLoop_sound b_325_2400).2))))))

theorem b_326_0 : bothSeg evalE (oGrid.idx 326) (oGrid.dm 326) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 326) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1452965918212244528114485025266077485310475741489919413475058819358682095158⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_326_400 : bothSeg evalE (oGrid.idx 326) (oGrid.dm 326) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 326) oGrid.kl oGrid.kr 400 400 ⟨false,
  1452965918212244528114485025266077485310475741489919413475058819358682095158⟩ ⟨false, 0⟩ ⟨false,
  2335625434768742753166418023740162023746682030415922008199645786807866867164⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_326_800 : bothSeg evalE (oGrid.idx 326) (oGrid.dm 326) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 326) oGrid.kl oGrid.kr 400 800 ⟨false,
  2335625434768742753166418023740162023746682030415922008199645786807866867164⟩ ⟨false, 0⟩ ⟨false,
  2624292219083922524529871491894874962604140401021740413926338248037296631804⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_326_1200 : bothSeg evalE (oGrid.idx 326) (oGrid.dm 326) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 326) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2624292219083922524529871491894874962604140401021740413926338248037296631804⟩ ⟨false, 0⟩ ⟨false,
  2609630897306758251915714888196861628058744380180089440622705374621820060158⟩ ⟨false,
  32644636630178388441161344757710135291061218179474500745520459038131976942⟩ = true := by
  decide +kernel

theorem b_326_1600 : bothSeg evalE (oGrid.idx 326) (oGrid.dm 326) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 326) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2609630897306758251915714888196861628058744380180089440622705374621820060158⟩ ⟨false,
  32644636630178388441161344757710135291061218179474500745520459038131976942⟩ ⟨false,
  2451564505058291355604287370134363045199296580554072907042036800242438911162⟩ ⟨false,
  190711028878645284752588862820208718150509017805491034326189033417513125938⟩ = true := by
  decide +kernel

theorem b_326_2000 : bothSeg evalE (oGrid.idx 326) (oGrid.dm 326) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 326) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2451564505058291355604287370134363045199296580554072907042036800242438911162⟩ ⟨false,
  190711028878645284752588862820208718150509017805491034326189033417513125938⟩ ⟨false,
  2447358324964748375822954355792945977525539037404316904935763827172524032456⟩ ⟨false,
  201585041049554827245426277249705663356254546434761172710002389406466596506⟩ = true := by
  decide +kernel

theorem b_326_2400 : bothLoop evalE (oGrid.idx 326) (oGrid.dm 326) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 326) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2447358324964748375822954355792945977525539037404316904935763827172524032456⟩ ⟨false,
  201585041049554827245426277249705663356254546434761172710002389406466596506⟩ = true := by
  decide +kernel

theorem o_row_326 : oGrid.row evalE 326 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_326_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_326_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_326_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_326_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_326_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_326_2000).1
    (bothLoop_sound b_326_2400).1))))))

theorem n_row_326 : nGrid.row evalE 326 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_326_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_326_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_326_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_326_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_326_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_326_2000).2 (bothLoop_sound b_326_2400).2))))))

theorem b_327_0 : bothSeg evalE (oGrid.idx 327) (oGrid.dm 327) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 327) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1446405559171110146481772365313742270685582778570225124948016954361480383446⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_327_400 : bothSeg evalE (oGrid.idx 327) (oGrid.dm 327) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 327) oGrid.kl oGrid.kr 400 400 ⟨false,
  1446405559171110146481772365313742270685582778570225124948016954361480383446⟩ ⟨false, 0⟩ ⟨false,
  2324876813695642182744720718563673418304346396820928117387281524749215510638⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_327_800 : bothSeg evalE (oGrid.idx 327) (oGrid.dm 327) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 327) oGrid.kl oGrid.kr 400 800 ⟨false,
  2324876813695642182744720718563673418304346396820928117387281524749215510638⟩ ⟨false, 0⟩ ⟨false,
  2611806404188659930585425212603293299494341917915774321111302953636344442760⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_327_1200 : bothSeg evalE (oGrid.idx 327) (oGrid.dm 327) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 327) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2611806404188659930585425212603293299494341917915774321111302953636344442760⟩ ⟨false, 0⟩ ⟨false,
  2596773273037131844517612038213006776595618120581522890221897064946945721664⟩ ⟨false,
  32740615739513867806013418652856198592073152584172201366445819153917208196⟩ = true := by
  decide +kernel

theorem b_327_1600 : bothSeg evalE (oGrid.idx 327) (oGrid.dm 327) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 327) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2596773273037131844517612038213006776595618120581522890221897064946945721664⟩ ⟨false,
  32740615739513867806013418652856198592073152584172201366445819153917208196⟩ ⟨false,
  2438853090767428083691145953706943352536365152439602290956294355206166353450⟩ ⟨false,
  190660798009217628632479503158919622651326120726092800632048528894696576410⟩ = true := by
  decide +kernel

theorem b_327_2000 : bothSeg evalE (oGrid.idx 327) (oGrid.dm 327) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 327) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2438853090767428083691145953706943352536365152439602290956294355206166353450⟩ ⟨false,
  190660798009217628632479503158919622651326120726092800632048528894696576410⟩ ⟨false,
  2434797236242266121492928938259351468281781178747866441974723580115358582108⟩ ⟨false,
  201414862947091837365124101640226594809850345557080227776144162493927329824⟩ = true := by
  decide +kernel

theorem b_327_2400 : bothLoop evalE (oGrid.idx 327) (oGrid.dm 327) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 327) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2434797236242266121492928938259351468281781178747866441974723580115358582108⟩ ⟨false,
  201414862947091837365124101640226594809850345557080227776144162493927329824⟩ = true := by
  decide +kernel

theorem o_row_327 : oGrid.row evalE 327 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_327_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_327_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_327_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_327_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_327_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_327_2000).1
    (bothLoop_sound b_327_2400).1))))))

theorem n_row_327 : nGrid.row evalE 327 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_327_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_327_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_327_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_327_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_327_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_327_2000).2 (bothLoop_sound b_327_2400).2))))))

theorem b_328_0 : bothSeg evalE (oGrid.idx 328) (oGrid.dm 328) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 328) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1439866888955411365963481815526842978732918348525208569971846909095927231420⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_328_400 : bothSeg evalE (oGrid.idx 328) (oGrid.dm 328) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 328) oGrid.kl oGrid.kr 400 400 ⟨false,
  1439866888955411365963481815526842978732918348525208569971846909095927231420⟩ ⟨false, 0⟩ ⟨false,
  2314163103184262565241565108387200194317324045512552485758948525452628579072⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_328_800 : bothSeg evalE (oGrid.idx 328) (oGrid.dm 328) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 328) oGrid.kl oGrid.kr 400 800 ⟨false,
  2314163103184262565241565108387200194317324045512552485758948525452628579072⟩ ⟨false, 0⟩ ⟨false,
  2599361047923017037214473583362062439540129543745366243346160022040287770716⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_328_1200 : bothSeg evalE (oGrid.idx 328) (oGrid.dm 328) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 328) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2599361047923017037214473583362062439540129543745366243346160022040287770716⟩ ⟨false, 0⟩ ⟨false,
  2583951213421694921456152539259523793868903763144889080462753953363335750016⟩ ⟨false,
  32843934978807911846659855140368582044461396579924169038060480162321111546⟩ = true := by
  decide +kernel

theorem b_328_1600 : bothSeg evalE (oGrid.idx 328) (oGrid.dm 328) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 328) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2583951213421694921456152539259523793868903763144889080462753953363335750016⟩ ⟨false,
  32843934978807911846659855140368582044461396579924169038060480162321111546⟩ ⟨false,
  2426185211457594951396700111507174215241965330115843586905070296353138984746⟩ ⟨false,
  190609936942907881906112282892718160671399829608969662595744137172517876816⟩ = true := by
  decide +kernel

theorem b_328_2000 : bothSeg evalE (oGrid.idx 328) (oGrid.dm 328) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 328) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2426185211457594951396700111507174215241965330115843586905070296353138984746⟩ ⟨false,
  190609936942907881906112282892718160671399829608969662595744137172517876816⟩ ⟨false,
  2422277149312656146703892476413547606862328916340086649516063440827278157500⟩ ⟨false,
  201244675068118340111263955992457495105907094378160907877267101097873878084⟩ = true := by
  decide +kernel

theorem b_328_2400 : bothLoop evalE (oGrid.idx 328) (oGrid.dm 328) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 328) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2422277149312656146703892476413547606862328916340086649516063440827278157500⟩ ⟨false,
  201244675068118340111263955992457495105907094378160907877267101097873878084⟩ = true := by
  decide +kernel

theorem o_row_328 : oGrid.row evalE 328 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_328_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_328_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_328_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_328_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_328_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_328_2000).1
    (bothLoop_sound b_328_2400).1))))))

theorem n_row_328 : nGrid.row evalE 328 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_328_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_328_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_328_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_328_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_328_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_328_2000).2 (bothLoop_sound b_328_2400).2))))))

theorem b_329_0 : bothSeg evalE (oGrid.idx 329) (oGrid.dm 329) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 329) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1433349868890682453922904861780082926044732261354220147220342118084008229538⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_329_400 : bothSeg evalE (oGrid.idx 329) (oGrid.dm 329) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 329) oGrid.kl oGrid.kr 400 400 ⟨false,
  1433349868890682453922904861780082926044732261354220147220342118084008229538⟩ ⟨false, 0⟩ ⟨false,
  2303484247065144165094087575085021998665154944270537104987766045263506697772⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_329_800 : bothSeg evalE (oGrid.idx 329) (oGrid.dm 329) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 329) oGrid.kl oGrid.kr 400 800 ⟨false,
  2303484247065144165094087575085021998665154944270537104987766045263506697772⟩ ⟨false, 0⟩ ⟨false,
  2586956095086348170211296042901097092703743232631835510150426178020660476138⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_329_1200 : bothSeg evalE (oGrid.idx 329) (oGrid.dm 329) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 329) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2586956095086348170211296042901097092703743232631835510150426178020660476138⟩ ⟨false, 0⟩ ⟨false,
  2571164603610977373692446018231060835999752031356091255953273203910792310214⟩ ⟨false,
  32954583065039381213814286931524447581760088695208308219360225763495432588⟩ = true := by
  decide +kernel

theorem b_329_1600 : bothSeg evalE (oGrid.idx 329) (oGrid.dm 329) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 329) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2571164603610977373692446018231060835999752031356091255953273203910792310214⟩ ⟨false,
  32954583065039381213814286931524447581760088695208308219360225763495432588⟩ ⟨false,
  2413560749774234760707043070075006978891594865882579607539030809395321960356⟩ ⟨false,
  190558436901781994199217235087578304689917254168719956633602620278965782446⟩ = true := by
  decide +kernel

theorem b_329_2000 : bothSeg evalE (oGrid.idx 329) (oGrid.dm 329) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 329) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2413560749774234760707043070075006978891594865882579607539030809395321960356⟩ ⟨false,
  190558436901781994199217235087578304689917254168719956633602620278965782446⟩ ⟨false,
  2409797993168898865763472755362461332134329958289051230273024458632253255230⟩ ⟨false,
  201074372767280015513055978635106362446615699420395090292708991516729850536⟩ = true := by
  decide +kernel

theorem b_329_2400 : bothLoop evalE (oGrid.idx 329) (oGrid.dm 329) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 329) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2409797993168898865763472755362461332134329958289051230273024458632253255230⟩ ⟨false,
  201074372767280015513055978635106362446615699420395090292708991516729850536⟩ = true := by
  decide +kernel

theorem o_row_329 : oGrid.row evalE 329 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_329_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_329_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_329_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_329_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_329_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_329_2000).1
    (bothLoop_sound b_329_2400).1))))))

theorem n_row_329 : nGrid.row evalE 329 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_329_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_329_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_329_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_329_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_329_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_329_2000).2 (bothLoop_sound b_329_2400).2))))))

theorem b_330_0 : bothSeg evalE (oGrid.idx 330) (oGrid.dm 330) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 330) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1426854449632784949085251516348730398094692046336157686674905562820889788540⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_330_400 : bothSeg evalE (oGrid.idx 330) (oGrid.dm 330) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 330) oGrid.kl oGrid.kr 400 400 ⟨false,
  1426854449632784949085251516348730398094692046336157686674905562820889788540⟩ ⟨false, 0⟩ ⟨false,
  2292840163664230661020017245749619221087438829517599928863889519705821337050⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_330_800 : bothSeg evalE (oGrid.idx 330) (oGrid.dm 330) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 330) oGrid.kl oGrid.kr 400 800 ⟨false,
  2292840163664230661020017245749619221087438829517599928863889519705821337050⟩ ⟨false, 0⟩ ⟨false,
  2574591387384568302400309162523002665967546814604273107070334129204115901970⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_330_1200 : bothSeg evalE (oGrid.idx 330) (oGrid.dm 330) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 330) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2574591387384568302400309162523002665967546814604273107070334129204115901970⟩ ⟨false, 0⟩ ⟨false,
  2558413463461426557256573973286543073272013707826613452841567167053660798828⟩ ⟨false,
  33072889664226307344462690085370450815405440100700575564500934468076562942⟩ = true := by
  decide +kernel

theorem b_330_1600 : bothSeg evalE (oGrid.idx 330) (oGrid.dm 330) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 330) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2558413463461426557256573973286543073272013707826613452841567167053660798828⟩ ⟨false,
  33072889664226307344462690085370450815405440100700575564500934468076562942⟩ ⟨false,
  2400979820307522920000613011083098275221392465770167383075460686108544554874⟩ ⟨false,
  190506532818129944600423652288815248866026682157146645330607415413192806896⟩ = true := by
  decide +kernel

theorem b_330_2000 : bothSeg evalE (oGrid.idx 330) (oGrid.dm 330) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 330) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2400979820307522920000613011083098275221392465770167383075460686108544554874⟩ ⟨false,
  190506532818129944600423652288815248866026682157146645330607415413192806896⟩ ⟨false,
  2397359859565117918328436265903918267995885093480113670186509710762418479108⟩ ⟨false,
  200905022073520625000277443208171273880701494196267389949608570977669316758⟩ = true := by
  decide +kernel

theorem b_330_2400 : bothLoop evalE (oGrid.idx 330) (oGrid.dm 330) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 330) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2397359859565117918328436265903918267995885093480113670186509710762418479108⟩ ⟨false,
  200905022073520625000277443208171273880701494196267389949608570977669316758⟩ = true := by
  decide +kernel

theorem o_row_330 : oGrid.row evalE 330 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_330_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_330_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_330_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_330_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_330_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_330_2000).1
    (bothLoop_sound b_330_2400).1))))))

theorem n_row_330 : nGrid.row evalE 330 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_330_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_330_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_330_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_330_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_330_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_330_2000).2 (bothLoop_sound b_330_2400).2))))))

theorem b_331_0 : bothSeg evalE (oGrid.idx 331) (oGrid.dm 331) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 331) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1420380552568083127838929342160957363219986675694866465463611787526656291452⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_331_400 : bothSeg evalE (oGrid.idx 331) (oGrid.dm 331) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 331) oGrid.kl oGrid.kr 400 400 ⟨false,
  1420380552568083127838929342160957363219986675694866465463611787526656291452⟩ ⟨false, 0⟩ ⟨false,
  2282230739805337383369309725833454447606358914196310282620060930498807736476⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_331_800 : bothSeg evalE (oGrid.idx 331) (oGrid.dm 331) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 331) oGrid.kl oGrid.kr 400 800 ⟨false,
  2282230739805337383369309725833454447606358914196310282620060930498807736476⟩ ⟨false, 0⟩ ⟨false,
  2562266875251547764011688103389395484283468952522252798042427060982655199432⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_331_1200 : bothSeg evalE (oGrid.idx 331) (oGrid.dm 331) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 331) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2562266875251547764011688103389395484283468952522252798042427060982655199432⟩ ⟨false, 0⟩ ⟨false,
  2545696497992436247333714025593648472456431860858279100118714210037235419178⟩ ⟨false,
  33198791502480579045512876316486965499791133193051126306822418230831418708⟩ = true := by
  decide +kernel

theorem b_331_1600 : bothSeg evalE (oGrid.idx 331) (oGrid.dm 331) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 331) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2545696497992436247333714025593648472456431860858279100118714210037235419178⟩ ⟨false,
  33198791502480579045512876316486965499791133193051126306822418230831418708⟩ ⟨false,
  2388441202621889542246566003776427393183713174306160585436727712044062340836⟩ ⟨false,
  190454086873027284132660898133708044772509819745169640988808916224004497050⟩ = true := by
  decide +kernel

theorem b_331_2000 : bothSeg evalE (oGrid.idx 331) (oGrid.dm 331) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 331) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2388441202621889542246566003776427393183713174306160585436727712044062340836⟩ ⟨false,
  190454086873027284132660898133708044772509819745169640988808916224004497050⟩ ⟨false,
  2384961535064621045008031094302659362435063215137698794366484409621351514192⟩ ⟨false,
  200735848734040330779687501133414476761842231968465407280347282841561300104⟩ = true := by
  decide +kernel

theorem b_331_2400 : bothLoop evalE (oGrid.idx 331) (oGrid.dm 331) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 331) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2384961535064621045008031094302659362435063215137698794366484409621351514192⟩ ⟨false,
  200735848734040330779687501133414476761842231968465407280347282841561300104⟩ = true := by
  decide +kernel

theorem o_row_331 : oGrid.row evalE 331 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_331_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_331_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_331_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_331_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_331_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_331_2000).1
    (bothLoop_sound b_331_2400).1))))))

theorem n_row_331 : nGrid.row evalE 331 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_331_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_331_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_331_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_331_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_331_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_331_2000).2 (bothLoop_sound b_331_2400).2))))))

theorem b_332_0 : bothSeg evalE (oGrid.idx 332) (oGrid.dm 332) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 332) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1413928138619375515807381852554798504582367415300462484452066415202536761754⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_332_400 : bothSeg evalE (oGrid.idx 332) (oGrid.dm 332) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 332) oGrid.kl oGrid.kr 400 400 ⟨false,
  1413928138619375515807381852554798504582367415300462484452066415202536761754⟩ ⟨false, 0⟩ ⟨false,
  2271655918948749710245339937431313100065102696768618152298896985764892597468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_332_800 : bothSeg evalE (oGrid.idx 332) (oGrid.dm 332) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 332) oGrid.kl oGrid.kr 400 800 ⟨false,
  2271655918948749710245339937431313100065102696768618152298896985764892597468⟩ ⟨false, 0⟩ ⟨false,
  2549982486251624045698879846834464914900393845666794835627604482596418759854⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_332_1200 : bothSeg evalE (oGrid.idx 332) (oGrid.dm 332) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 332) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2549982486251624045698879846834464914900393845666794835627604482596418759854⟩ ⟨false, 0⟩ ⟨false,
  2533014410696805867670312358793630709086793587964507265513100463598897947910⟩ ⟨false,
  33332214715726756069932538298848457482472969109834986801118897150536151770⟩ = true := by
  decide +kernel

theorem b_332_1600 : bothSeg evalE (oGrid.idx 332) (oGrid.dm 332) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 332) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2533014410696805867670312358793630709086793587964507265513100463598897947910⟩ ⟨false,
  33332214715726756069932538298848457482472969109834986801118897150536151770⟩ ⟨false,
  2375945594255878526311823308493394423760950959242704221586222075411712521192⟩ ⟨false,
  190401031156654097428421588599084742808315597831638030727997285337721578488⟩ = true := by
  decide +kernel

theorem b_332_2000 : bothSeg evalE (oGrid.idx 332) (oGrid.dm 332) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 332) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2375945594255878526311823308493394423760950959242704221586222075411712521192⟩ ⟨false,
  190401031156654097428421588599084742808315597831638030727997285337721578488⟩ ⟨false,
  2372603684697323420051623374731160145995970213801243195132510453410326569666⟩ ⟨false,
  200566627064276671682113898551705577707755316635034076142469857341537826426⟩ = true := by
  decide +kernel

theorem b_332_2400 : bothLoop evalE (oGrid.idx 332) (oGrid.dm 332) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 332) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2372603684697323420051623374731160145995970213801243195132510453410326569666⟩ ⟨false,
  200566627064276671682113898551705577707755316635034076142469857341537826426⟩ = true := by
  decide +kernel

theorem o_row_332 : oGrid.row evalE 332 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_332_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_332_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_332_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_332_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_332_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_332_2000).1
    (bothLoop_sound b_332_2400).1))))))

theorem n_row_332 : nGrid.row evalE 332 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_332_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_332_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_332_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_332_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_332_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_332_2000).2 (bothLoop_sound b_332_2400).2))))))

theorem b_333_0 : bothSeg evalE (oGrid.idx 333) (oGrid.dm 333) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 333) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1407497142095427604077028282964281017525657623401029136023265014716739212964⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_333_400 : bothSeg evalE (oGrid.idx 333) (oGrid.dm 333) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 333) oGrid.kl oGrid.kr 400 400 ⟨false,
  1407497142095427604077028282964281017525657623401029136023265014716739212964⟩ ⟨false, 0⟩ ⟨false,
  2261115604773148342354617261864254186923027680926765597327958120480331697550⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_333_800 : bothSeg evalE (oGrid.idx 333) (oGrid.dm 333) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 333) oGrid.kl oGrid.kr 400 800 ⟨false,
  2261115604773148342354617261864254186923027680926765597327958120480331697550⟩ ⟨false, 0⟩ ⟨false,
  2537738081899534450478075842962996931332078435881729720062526288303782805850⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_333_1200 : bothSeg evalE (oGrid.idx 333) (oGrid.dm 333) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 333) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2537738081899534450478075842962996931332078435881729720062526288303782805850⟩ ⟨false, 0⟩ ⟨false,
  2520367047158068647462103023521892529310455925620554370044549219644697643860⟩ ⟨false,
  33473499371112025659898568622012173771303041662093551372217870557732608630⟩ = true := by
  decide +kernel

theorem b_333_1600 : bothSeg evalE (oGrid.idx 333) (oGrid.dm 333) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 333) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2520367047158068647462103023521892529310455925620554370044549219644697643860⟩ ⟨false,
  33473499371112025659898568622012173771303041662093551372217870557732608630⟩ ⟨false,
  2363493008979029179056733419984262346494117602414002376128826180771422456840⟩ ⟨false,
  190347537550151494065268172159642356587641364868645545287940909431007795650⟩ = true := by
  decide +kernel

theorem b_333_2000 : bothSeg evalE (oGrid.idx 333) (oGrid.dm 333) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 333) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2363493008979029179056733419984262346494117602414002376128826180771422456840⟩ ⟨false,
  190347537550151494065268172159642356587641364868645545287940909431007795650⟩ ⟨false,
  2360286304628615204380075566356386550794914089313369229683532365163707153726⟩ ⟨false,
  200397895208523711959702922167492231679594066409548655108637970908676604526⟩ = true := by
  decide +kernel

theorem b_333_2400 : bothLoop evalE (oGrid.idx 333) (oGrid.dm 333) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 333) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2360286304628615204380075566356386550794914089313369229683532365163707153726⟩ ⟨false,
  200397895208523711959702922167492231679594066409548655108637970908676604526⟩ = true := by
  decide +kernel

theorem o_row_333 : oGrid.row evalE 333 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_333_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_333_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_333_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_333_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_333_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_333_2000).1
    (bothLoop_sound b_333_2400).1))))))

theorem n_row_333 : nGrid.row evalE 333 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_333_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_333_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_333_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_333_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_333_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_333_2000).2 (bothLoop_sound b_333_2400).2))))))

theorem b_334_0 : bothSeg evalE (oGrid.idx 334) (oGrid.dm 334) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 334) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1401087521880550854825632857806844793883172825874641609622876227803636344992⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_334_400 : bothSeg evalE (oGrid.idx 334) (oGrid.dm 334) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 334) oGrid.kl oGrid.kr 400 400 ⟨false,
  1401087521880550854825632857806844793883172825874641609622876227803636344992⟩ ⟨false, 0⟩ ⟨false,
  2250609734071148165600809592257075015905715387703772101288117585082127523242⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_334_800 : bothSeg evalE (oGrid.idx 334) (oGrid.dm 334) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 334) oGrid.kl oGrid.kr 400 800 ⟨false,
  2250609734071148165600809592257075015905715387703772101288117585082127523242⟩ ⟨false, 0⟩ ⟨false,
  2525533605064189545500180442060726455183726751412277116947290038840083160578⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_334_1200 : bothSeg evalE (oGrid.idx 334) (oGrid.dm 334) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 334) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2525533605064189545500180442060726455183726751412277116947290038840083160578⟩ ⟨false, 0⟩ ⟨false,
  2507754265371505388963130380203640514200645539042348986207613381943369643250⟩ ⟨false,
  33622363795430470632620008155708306665824110508273185679054672595990487258⟩ = true := by
  decide +kernel

theorem b_334_1600 : bothSeg evalE (oGrid.idx 334) (oGrid.dm 334) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 334) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2507754265371505388963130380203640514200645539042348986207613381943369643250⟩ ⟨false,
  33622363795430470632620008155708306665824110508273185679054672595990487258⟩ ⟨false,
  2351083256014015224274125974688356390095147858869224627811532528403003206112⟩ ⟨false,
  190293373152920635321624413670992430771321790681397544075135526136356924396⟩ = true := by
  decide +kernel

theorem b_334_2000 : bothSeg evalE (oGrid.idx 334) (oGrid.dm 334) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 334) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2351083256014015224274125974688356390095147858869224627811532528403003206112⟩ ⟨false,
  190293373152920635321624413670992430771321790681397544075135526136356924396⟩ ⟨false,
  2348009209871401560610971826554464427363055076757415006274327348944950285314⟩ ⟨false,
  200229228373408569806775870595986014754438281907810267232701238477158406236⟩ = true := by
  decide +kernel

theorem b_334_2400 : bothLoop evalE (oGrid.idx 334) (oGrid.dm 334) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 334) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2348009209871401560610971826554464427363055076757415006274327348944950285314⟩ ⟨false,
  200229228373408569806775870595986014754438281907810267232701238477158406236⟩ = true := by
  decide +kernel

theorem o_row_334 : oGrid.row evalE 334 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_334_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_334_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_334_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_334_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_334_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_334_2000).1
    (bothLoop_sound b_334_2400).1))))))

theorem n_row_334 : nGrid.row evalE 334 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_334_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_334_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_334_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_334_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_334_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_334_2000).2 (bothLoop_sound b_334_2400).2))))))

theorem b_335_0 : bothSeg evalE (oGrid.idx 335) (oGrid.dm 335) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 335) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  1394699202037574001692077057872434230896082326447626131597925107523590825212⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_335_400 : bothSeg evalE (oGrid.idx 335) (oGrid.dm 335) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 335) oGrid.kl oGrid.kr 400 400 ⟨false,
  1394699202037574001692077057872434230896082326447626131597925107523590825212⟩ ⟨false, 0⟩ ⟨false,
  2240138199576373914136526391757380653116894696246374185244313778322684943940⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_335_800 : bothSeg evalE (oGrid.idx 335) (oGrid.dm 335) oGrid.sm oGrid.thr (inRowB oGrid.jl
  oGrid.jr 335) oGrid.kl oGrid.kr 400 800 ⟨false,
  2240138199576373914136526391757380653116894696246374185244313778322684943940⟩ ⟨false, 0⟩ ⟨false,
  2513368982154621976956023235737040758931906256346190993437509708957694707352⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_335_1200 : bothSeg evalE (oGrid.idx 335) (oGrid.dm 335) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 335) oGrid.kl oGrid.kr 400 1200 ⟨false,
  2513368982154621976956023235737040758931906256346190993437509708957694707352⟩ ⟨false, 0⟩ ⟨false,
  2495175969196435428599180345365490990105049389172496486949939209665336903382⟩ ⟨false,
  33778813748220515117322074146371743418670197575463265763992026373163818052⟩ = true := by
  decide +kernel

theorem b_335_1600 : bothSeg evalE (oGrid.idx 335) (oGrid.dm 335) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 335) oGrid.kl oGrid.kr 400 1600 ⟨false,
  2495175969196435428599180345365490990105049389172496486949939209665336903382⟩ ⟨false,
  33778813748220515117322074146371743418670197575463265763992026373163818052⟩ ⟨false,
  2338716337207093716496592655636922101095170183987730378669464308689181105394⟩ ⟨false,
  190238445737562227219909763874940632428549402760229374044466927349319616040⟩ = true := by
  decide +kernel

theorem b_335_2000 : bothSeg evalE (oGrid.idx 335) (oGrid.dm 335) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 335) oGrid.kl oGrid.kr 400 2000 ⟨false,
  2338716337207093716496592655636922101095170183987730378669464308689181105394⟩ ⟨false,
  190238445737562227219909763874940632428549402760229374044466927349319616040⟩ ⟨false,
  2335772408933194961284119792823093834554950793608817778708027928634341310172⟩ ⟨false,
  200060729723766509195189391533055811823225874377409478864290873787532187084⟩ = true := by
  decide +kernel

theorem b_335_2400 : bothLoop evalE (oGrid.idx 335) (oGrid.dm 335) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 335) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  2335772408933194961284119792823093834554950793608817778708027928634341310172⟩ ⟨false,
  200060729723766509195189391533055811823225874377409478864290873787532187084⟩ = true := by
  decide +kernel

theorem o_row_335 : oGrid.row evalE 335 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_335_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_335_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_335_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_335_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_335_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_335_2000).1
    (bothLoop_sound b_335_2400).1))))))

theorem n_row_335 : nGrid.row evalE 335 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_335_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_335_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_335_800).2 (negLoop_of_seg (m := 1179)
    (bothSeg_sound b_335_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_335_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_335_2000).2 (bothLoop_sound b_335_2400).2))))))

end SandierSerfaty.CertData.Box
