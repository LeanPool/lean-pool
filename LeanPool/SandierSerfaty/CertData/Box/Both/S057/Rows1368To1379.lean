/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1368–1379

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1368_0 : bothSeg evalE (oGrid.idx 1368) (oGrid.dm 1368) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1368) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  2674963201036110218437098441652550093444474970550844497614003770798676938⟩ ⟨false,
  253099656785923321664892558323853330094024232057094109469812132461790010⟩ = true := by
  decide +kernel

theorem b_1368_400 : bothSeg evalE (oGrid.idx 1368) (oGrid.dm 1368) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1368) oGrid.kl oGrid.kr 400 400 ⟨false,
  2674963201036110218437098441652550093444474970550844497614003770798676938⟩ ⟨false,
  253099656785923321664892558323853330094024232057094109469812132461790010⟩ ⟨false,
  27192454961728817451473666057892225241283629692626295643441906538836141954⟩ ⟨false,
  253099656785923321664892558323853330094024232057094109469812132461790010⟩ = true := by
  decide +kernel

theorem b_1368_800 : bothSeg evalE (oGrid.idx 1368) (oGrid.dm 1368) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1368) oGrid.kl oGrid.kr 400 800 ⟨false,
  27192454961728817451473666057892225241283629692626295643441906538836141954⟩ ⟨false,
  253099656785923321664892558323853330094024232057094109469812132461790010⟩ ⟨false,
  86470581387537041771418703962322883729783299525202469532024922854468882306⟩ ⟨false,
  253099656785923321664892558323853330094024232057094109469812132461790010⟩ = true := by
  decide +kernel

theorem b_1368_1200 : bothSeg evalE (oGrid.idx 1368) (oGrid.dm 1368) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1368) oGrid.kl oGrid.kr 400 1200 ⟨false,
  86470581387537041771418703962322883729783299525202469532024922854468882306⟩ ⟨false,
  253099656785923321664892558323853330094024232057094109469812132461790010⟩ ⟨false,
  154722544232999110962109669016775348666388091540834713811181232137874840998⟩ ⟨false,
  253099656785923321664892558323853330094024232057094109469812132461790010⟩ = true := by
  decide +kernel

theorem b_1368_1600 : bothSeg evalE (oGrid.idx 1368) (oGrid.dm 1368) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1368) oGrid.kl oGrid.kr 400 1600 ⟨false,
  154722544232999110962109669016775348666388091540834713811181232137874840998⟩ ⟨false,
  253099656785923321664892558323853330094024232057094109469812132461790010⟩ ⟨false,
  278804437197475888452617348609869853975890230591690304187299800189043665756⟩ ⟨false,
  253099656785923321664892558323853330094024232057094109469812132461790010⟩ = true := by
  decide +kernel

theorem b_1368_2000 : bothSeg evalE (oGrid.idx 1368) (oGrid.dm 1368) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1368) oGrid.kl oGrid.kr 400 2000 ⟨false,
  278804437197475888452617348609869853975890230591690304187299800189043665756⟩ ⟨false,
  253099656785923321664892558323853330094024232057094109469812132461790010⟩ ⟨false,
  456194390524666102071006078680750384416192149761136973726461098985435845508⟩ ⟨false,
  253099656785923321664892558323853330094024232057094109469812132461790010⟩ = true := by
  decide +kernel

theorem b_1368_2400 : bothLoop evalE (oGrid.idx 1368) (oGrid.dm 1368) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1368) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  456194390524666102071006078680750384416192149761136973726461098985435845508⟩ ⟨false,
  253099656785923321664892558323853330094024232057094109469812132461790010⟩ = true := by
  decide +kernel

theorem o_row_1368 : oGrid.row evalE 1368 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1368_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1368_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1368_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1368_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1368_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1368_2000).1
    (bothLoop_sound b_1368_2400).1))))))

theorem n_row_1368 : nGrid.row evalE 1368 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1368_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1368_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1368_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1368_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1368_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1368_2000).2 (bothLoop_sound b_1368_2400).2))))))

theorem b_1369_0 : bothSeg evalE (oGrid.idx 1369) (oGrid.dm 1369) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1369) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3081944627479827578421917029043468109972663449238026937380253648287149080⟩ ⟨false,
  133244756025856691427501165840593379706178608834359056243982327613580770⟩ = true := by
  decide +kernel

theorem b_1369_400 : bothSeg evalE (oGrid.idx 1369) (oGrid.dm 1369) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1369) oGrid.kl oGrid.kr 400 400 ⟨false,
  3081944627479827578421917029043468109972663449238026937380253648287149080⟩ ⟨false,
  133244756025856691427501165840593379706178608834359056243982327613580770⟩ ⟨false,
  27988629621224089257700117229894392679442976575496011145863861727523326036⟩ ⟨false,
  133244756025856691427501165840593379706178608834359056243982327613580770⟩ = true := by
  decide +kernel

theorem b_1369_800 : bothSeg evalE (oGrid.idx 1369) (oGrid.dm 1369) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1369) oGrid.kl oGrid.kr 400 800 ⟨false,
  27988629621224089257700117229894392679442976575496011145863861727523326036⟩ ⟨false,
  133244756025856691427501165840593379706178608834359056243982327613580770⟩ ⟨false,
  87391694981024155534438985001806790000549037280753217499355609799787674378⟩ ⟨false,
  133244756025856691427501165840593379706178608834359056243982327613580770⟩ = true := by
  decide +kernel

theorem b_1369_1200 : bothSeg evalE (oGrid.idx 1369) (oGrid.dm 1369) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1369) oGrid.kl oGrid.kr 400 1200 ⟨false,
  87391694981024155534438985001806790000549037280753217499355609799787674378⟩ ⟨false,
  133244756025856691427501165840593379706178608834359056243982327613580770⟩ ⟨false,
  155921324571742442599460689590295509572747213043997147661409301170584607858⟩ ⟨false,
  133244756025856691427501165840593379706178608834359056243982327613580770⟩ = true := by
  decide +kernel

theorem b_1369_1600 : bothSeg evalE (oGrid.idx 1369) (oGrid.dm 1369) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1369) oGrid.kl oGrid.kr 400 1600 ⟨false,
  155921324571742442599460689590295509572747213043997147661409301170584607858⟩ ⟨false,
  133244756025856691427501165840593379706178608834359056243982327613580770⟩ ⟨false,
  280269098804634186876499573982475972568965109089105715597425486033632877182⟩ ⟨false,
  133244756025856691427501165840593379706178608834359056243982327613580770⟩ = true := by
  decide +kernel

theorem b_1369_2000 : bothSeg evalE (oGrid.idx 1369) (oGrid.dm 1369) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1369) oGrid.kl oGrid.kr 400 2000 ⟨false,
  280269098804634186876499573982475972568965109089105715597425486033632877182⟩ ⟨false,
  133244756025856691427501165840593379706178608834359056243982327613580770⟩ ⟨false,
  457891875570362224848763664125115383067635955026158072459232009108654636724⟩ ⟨false,
  133244756025856691427501165840593379706178608834359056243982327613580770⟩ = true := by
  decide +kernel

theorem b_1369_2400 : bothLoop evalE (oGrid.idx 1369) (oGrid.dm 1369) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1369) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  457891875570362224848763664125115383067635955026158072459232009108654636724⟩ ⟨false,
  133244756025856691427501165840593379706178608834359056243982327613580770⟩ = true := by
  decide +kernel

theorem o_row_1369 : oGrid.row evalE 1369 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1369_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1369_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1369_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1369_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1369_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1369_2000).1
    (bothLoop_sound b_1369_2400).1))))))

theorem n_row_1369 : nGrid.row evalE 1369 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1369_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1369_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1369_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1369_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1369_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1369_2000).2 (bothLoop_sound b_1369_2400).2))))))

theorem b_1370_0 : bothSeg evalE (oGrid.idx 1370) (oGrid.dm 1370) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1370) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3488160616172023756024760980334673634123400188083794439891650816305656668⟩ ⟨false,
  42575713115150310854798077606592859751391640947692105535776724457499350⟩ = true := by
  decide +kernel

theorem b_1370_400 : bothSeg evalE (oGrid.idx 1370) (oGrid.dm 1370) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1370) oGrid.kl oGrid.kr 400 400 ⟨false,
  3488160616172023756024760980334673634123400188083794439891650816305656668⟩ ⟨false,
  42575713115150310854798077606592859751391640947692105535776724457499350⟩ ⟨false,
  28785067861609577164118002781773786597990554562351093880080437739905694938⟩ ⟨false,
  42575713115150310854798077606592859751391640947692105535776724457499350⟩ = true := by
  decide +kernel

theorem b_1370_800 : bothSeg evalE (oGrid.idx 1370) (oGrid.dm 1370) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1370) oGrid.kl oGrid.kr 400 800 ⟨false,
  28785067861609577164118002781773786597990554562351093880080437739905694938⟩ ⟨false,
  42575713115150310854798077606592859751391640947692105535776724457499350⟩ ⟨false,
  88309390389697122506133162584411793289911386491368828185038555210324171740⟩ ⟨false,
  42575713115150310854798077606592859751391640947692105535776724457499350⟩ = true := by
  decide +kernel

theorem b_1370_1200 : bothSeg evalE (oGrid.idx 1370) (oGrid.dm 1370) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1370) oGrid.kl oGrid.kr 400 1200 ⟨false,
  88309390389697122506133162584411793289911386491368828185038555210324171740⟩ ⟨false,
  42575713115150310854798077606592859751391640947692105535776724457499350⟩ ⟨false,
  157118743300353205687576143600966455592199193589262597207885966397711837086⟩ ⟨false,
  42575713115150310854798077606592859751391640947692105535776724457499350⟩ = true := by
  decide +kernel

theorem b_1370_1600 : bothSeg evalE (oGrid.idx 1370) (oGrid.dm 1370) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1370) oGrid.kl oGrid.kr 400 1600 ⟨false,
  157118743300353205687576143600966455592199193589262597207885966397711837086⟩ ⟨false,
  42575713115150310854798077606592859751391640947692105535776724457499350⟩ ⟨false,
  281732420562367746568756359308895956321004641349492707537953766002817658676⟩ ⟨false,
  42575713115150310854798077606592859751391640947692105535776724457499350⟩ = true := by
  decide +kernel

theorem b_1370_2000 : bothSeg evalE (oGrid.idx 1370) (oGrid.dm 1370) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1370) oGrid.kl oGrid.kr 400 2000 ⟨false,
  281732420562367746568756359308895956321004641349492707537953766002817658676⟩ ⟨false,
  42575713115150310854798077606592859751391640947692105535776724457499350⟩ ⟨false,
  459588060881098548883897876656174610831667268013512197830814631905961192134⟩ ⟨false,
  42575713115150310854798077606592859751391640947692105535776724457499350⟩ = true := by
  decide +kernel

theorem b_1370_2400 : bothLoop evalE (oGrid.idx 1370) (oGrid.dm 1370) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1370) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  459588060881098548883897876656174610831667268013512197830814631905961192134⟩ ⟨false,
  42575713115150310854798077606592859751391640947692105535776724457499350⟩ = true := by
  decide +kernel

theorem o_row_1370 : oGrid.row evalE 1370 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1370_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1370_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1370_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1370_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1370_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1370_2000).1
    (bothLoop_sound b_1370_2400).1))))))

theorem n_row_1370 : nGrid.row evalE 1370 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1370_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1370_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1370_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1370_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1370_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1370_2000).2 (bothLoop_sound b_1370_2400).2))))))

theorem b_1371_0 : bothSeg evalE (oGrid.idx 1371) (oGrid.dm 1371) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1371) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  3893772018395530024550928588599119341454042430490312236322311149034566500⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1371_400 : bothSeg evalE (oGrid.idx 1371) (oGrid.dm 1371) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1371) oGrid.kl oGrid.kr 400 400 ⟨false,
  3893772018395530024550928588599119341454042430490312236322311149034566500⟩ ⟨false, 0⟩ ⟨false,
  29581974159967285207668061665663109647754603419108965257740303833477083898⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1371_800 : bothSeg evalE (oGrid.idx 1371) (oGrid.dm 1371) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1371) oGrid.kl oGrid.kr 400 800 ⟨false,
  29581974159967285207668061665663109647754603419108965257740303833477083898⟩ ⟨false, 0⟩ ⟨false,
  89223889880237477324620362716520780535840938310185362188056681383719056878⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1371_1200 : bothSeg evalE (oGrid.idx 1371) (oGrid.dm 1371) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1371) oGrid.kl oGrid.kr 400 1200 ⟨false,
  89223889880237477324620362716520780535840938310185362188056681383719056878⟩ ⟨false, 0⟩ ⟨false,
  158314926527642735701052444353311118277195359615638474627315012433676760476⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1371_1600 : bothSeg evalE (oGrid.idx 1371) (oGrid.dm 1371) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1371) oGrid.kl oGrid.kr 400 1600 ⟨false,
  158314926527642735701052444353311118277195359615638474627315012433676760476⟩ ⟨false, 0⟩ ⟨false,
  283194528505944818138172037079557739856492400884140171915720779605974080912⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1371_2000 : bothSeg evalE (oGrid.idx 1371) (oGrid.dm 1371) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1371) oGrid.kl oGrid.kr 400 2000 ⟨false,
  283194528505944818138172037079557739856492400884140171915720779605974080912⟩ ⟨false, 0⟩ ⟨false,
  461283072420940595307598047486307130725639676781658512621357714909763285978⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1371_2400 : bothLoop evalE (oGrid.idx 1371) (oGrid.dm 1371) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1371) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  461283072420940595307598047486307130725639676781658512621357714909763285978⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1371 : oGrid.row evalE 1371 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1371_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1371_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1371_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1371_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1371_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1371_2000).1
    (bothLoop_sound b_1371_2400).1))))))

theorem n_row_1371 : nGrid.row evalE 1371 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1371_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1371_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1371_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1371_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1371_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1371_2000).2 (bothLoop_sound b_1371_2400).2))))))

theorem b_1372_0 : bothSeg evalE (oGrid.idx 1372) (oGrid.dm 1372) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1372) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4298880925209018677556784048675203069108699997172219230871781577496211312⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1372_400 : bothSeg evalE (oGrid.idx 1372) (oGrid.dm 1372) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1372) oGrid.kl oGrid.kr 400 400 ⟨false,
  4298880925209018677556784048675203069108699997172219230871781577496211312⟩ ⟨false, 0⟩ ⟨false,
  30379500968139363051905999857000908151048413854111585652215918493768690178⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1372_800 : bothSeg evalE (oGrid.idx 1372) (oGrid.dm 1372) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1372) oGrid.kl oGrid.kr 400 800 ⟨false,
  30379500968139363051905999857000908151048413854111585652215918493768690178⟩ ⟨false, 0⟩ ⟨false,
  90135383357543395370558843092771124014543515769483313839100476611840022834⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1372_1200 : bothSeg evalE (oGrid.idx 1372) (oGrid.dm 1372) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1372) oGrid.kl oGrid.kr 400 1200 ⟨false,
  90135383357543395370558843092771124014543515769483313839100476611840022834⟩ ⟨false, 0⟩ ⟨false,
  159509982571576353877529271697758864227437812140829196528765999087521605728⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1372_1600 : bothSeg evalE (oGrid.idx 1372) (oGrid.dm 1372) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1372) oGrid.kl oGrid.kr 400 1600 ⟨false,
  159509982571576353877529271697758864227437812140829196528765999087521605728⟩ ⟨false, 0⟩ ⟨false,
  284655530879919873567726280488602497398438311466493922340566610826764485998⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1372_2000 : bothSeg evalE (oGrid.idx 1372) (oGrid.dm 1372) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1372) oGrid.kl oGrid.kr 400 2000 ⟨false,
  284655530879919873567726280488602497398438311466493922340566610826764485998⟩ ⟨false, 0⟩ ⟨false,
  462977018363329713026722305630599239454651944038521130557218697408676550572⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1372_2400 : bothLoop evalE (oGrid.idx 1372) (oGrid.dm 1372) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1372) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  462977018363329713026722305630599239454651944038521130557218697408676550572⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1372 : oGrid.row evalE 1372 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1372_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1372_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1372_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1372_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1372_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1372_2000).1
    (bothLoop_sound b_1372_2400).1))))))

theorem n_row_1372 : nGrid.row evalE 1372 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1372_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1372_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1372_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1372_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1372_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1372_2000).2 (bothLoop_sound b_1372_2400).2))))))

theorem b_1373_0 : bothSeg evalE (oGrid.idx 1373) (oGrid.dm 1373) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1373) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  4703480651940191833531280140320745391839247563366041656099496990884479928⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1373_400 : bothSeg evalE (oGrid.idx 1373) (oGrid.dm 1373) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1373) oGrid.kl oGrid.kr 400 400 ⟨false,
  4703480651940191833531280140320745391839247563366041656099496990884479928⟩ ⟨false, 0⟩ ⟨false,
  31177689685030548581176455847896874975540860526885175528484368195644534740⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1373_800 : bothSeg evalE (oGrid.idx 1373) (oGrid.dm 1373) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1373) oGrid.kl oGrid.kr 400 800 ⟨false,
  31177689685030548581176455847896874975540860526885175528484368195644534740⟩ ⟨false, 0⟩ ⟨false,
  91043971711307630205041395995896026007532515128516727837455786871207280130⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1373_1200 : bothSeg evalE (oGrid.idx 1373) (oGrid.dm 1373) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1373) oGrid.kl oGrid.kr 400 1200 ⟨false,
  91043971711307630205041395995896026007532515128516727837455786871207280130⟩ ⟨false, 0⟩ ⟨false,
  160703920787387425035969301586311646821236990353428862616051196324828105542⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1373_1600 : bothSeg evalE (oGrid.idx 1373) (oGrid.dm 1373) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1373) oGrid.kl oGrid.kr 400 1600 ⟨false,
  160703920787387425035969301586311646821236990353428862616051196324828105542⟩ ⟨false, 0⟩ ⟨false,
  286115436966247461805819742255736787286445137910854672416657069244057775924⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1373_2000 : bothSeg evalE (oGrid.idx 1373) (oGrid.dm 1373) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1373) oGrid.kl oGrid.kr 400 2000 ⟨false,
  286115436966247461805819742255736787286445137910854672416657069244057775924⟩ ⟨false, 0⟩ ⟨false,
  464669907919196855487237990350500689518142717427951322617670553729872504646⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1373_2400 : bothLoop evalE (oGrid.idx 1373) (oGrid.dm 1373) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1373) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  464669907919196855487237990350500689518142717427951322617670553729872504646⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1373 : oGrid.row evalE 1373 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1373_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1373_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1373_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1373_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1373_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1373_2000).1
    (bothLoop_sound b_1373_2400).1))))))

theorem n_row_1373 : nGrid.row evalE 1373 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1373_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1373_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1373_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1373_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1373_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1373_2000).2 (bothLoop_sound b_1373_2400).2))))))

theorem b_1374_0 : bothSeg evalE (oGrid.idx 1374) (oGrid.dm 1374) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1374) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  5107630939890478754357373959923664667638595916623541504913524107486066134⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1374_400 : bothSeg evalE (oGrid.idx 1374) (oGrid.dm 1374) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1374) oGrid.kl oGrid.kr 400 400 ⟨false,
  5107630939890478754357373959923664667638595916623541504913524107486066134⟩ ⟨false, 0⟩ ⟨false,
  31976648300542305417001714479481097931441601237496049602399816229863538826⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1374_800 : bothSeg evalE (oGrid.idx 1374) (oGrid.dm 1374) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1374) oGrid.kl oGrid.kr 400 800 ⟨false,
  31976648300542305417001714479481097931441601237496049602399816229863538826⟩ ⟨false, 0⟩ ⟨false,
  91949729323377967109601360017793759973822443635989592078226004475178949666⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1374_1200 : bothSeg evalE (oGrid.idx 1374) (oGrid.dm 1374) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1374) oGrid.kl oGrid.kr 400 1200 ⟨false,
  91949729323377967109601360017793759973822443635989592078226004475178949666⟩ ⟨false, 0⟩ ⟨false,
  161896721597713114265732875171312655334561352159482574540198641535053273128⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1374_1600 : bothSeg evalE (oGrid.idx 1374) (oGrid.dm 1374) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1374) oGrid.kl oGrid.kr 400 1600 ⟨false,
  161896721597713114265732875171312655334561352159482574540198641535053273128⟩ ⟨false, 0⟩ ⟨false,
  287574227114417763463712155548851645329396416937579869371365619653316934988⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1374_2000 : bothSeg evalE (oGrid.idx 1374) (oGrid.dm 1374) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1374) oGrid.kl oGrid.kr 400 2000 ⟨false,
  287574227114417763463712155548851645329396416937579869371365619653316934988⟩ ⟨false, 0⟩ ⟨false,
  466361721367098056516700199660069917094833325985442615116418302421248407786⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1374_2400 : bothLoop evalE (oGrid.idx 1374) (oGrid.dm 1374) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1374) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  466361721367098056516700199660069917094833325985442615116418302421248407786⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1374 : oGrid.row evalE 1374 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1374_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1374_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1374_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1374_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1374_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1374_2000).1
    (bothLoop_sound b_1374_2400).1))))))

theorem n_row_1374 : nGrid.row evalE 1374 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1374_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1374_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1374_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1374_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1374_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1374_2000).2 (bothLoop_sound b_1374_2400).2))))))

theorem b_1375_0 : bothSeg evalE (oGrid.idx 1375) (oGrid.dm 1375) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1375) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  5511395041194728410249295799529633746872407865794507801978251357835263530⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1375_400 : bothSeg evalE (oGrid.idx 1375) (oGrid.dm 1375) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1375) oGrid.kl oGrid.kr 400 400 ⟨false,
  5511395041194728410249295799529633746872407865794507801978251357835263530⟩ ⟨false, 0⟩ ⟨false,
  32776483611236963156235492713608555103641976046151692916461760810341297190⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1375_800 : bothSeg evalE (oGrid.idx 1375) (oGrid.dm 1375) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1375) oGrid.kl oGrid.kr 400 800 ⟨false,
  32776483611236963156235492713608555103641976046151692916461760810341297190⟩ ⟨false, 0⟩ ⟨false,
  92852875224912660445093606585583658868167752974152346047693710225908504126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1375_1200 : bothSeg evalE (oGrid.idx 1375) (oGrid.dm 1375) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1375) oGrid.kl oGrid.kr 400 1200 ⟨false,
  92852875224912660445093606585583658868167752974152346047693710225908504126⟩ ⟨false, 0⟩ ⟨false,
  163088523216357037197270629472775824761141526636972305811575164740459081102⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1375_1600 : bothSeg evalE (oGrid.idx 1375) (oGrid.dm 1375) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1375) oGrid.kl oGrid.kr 400 1600 ⟨false,
  163088523216357037197270629472775824761141526636972305811575164740459081102⟩ ⟨false, 0⟩ ⟨false,
  289032039465219039330008444018287813331756154131096570793404344829588687702⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1375_2000 : bothSeg evalE (oGrid.idx 1375) (oGrid.dm 1375) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1375) oGrid.kl oGrid.kr 400 2000 ⟨false,
  289032039465219039330008444018287813331756154131096570793404344829588687702⟩ ⟨false, 0⟩ ⟨false,
  468052596776976799957003032741047856030122431628561333310681618758794783844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1375_2400 : bothLoop evalE (oGrid.idx 1375) (oGrid.dm 1375) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1375) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  468052596776976799957003032741047856030122431628561333310681618758794783844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1375 : oGrid.row evalE 1375 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1375_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1375_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1375_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1375_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1375_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1375_2000).1
    (bothLoop_sound b_1375_2400).1))))))

theorem n_row_1375 : nGrid.row evalE 1375 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1375_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1375_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1375_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1375_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1375_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1375_2000).2 (bothLoop_sound b_1375_2400).2))))))

theorem b_1376_0 : bothSeg evalE (oGrid.idx 1376) (oGrid.dm 1376) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1376) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  5914828616338159152687694674069359156648974228907824438157502326187165018⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1376_400 : bothSeg evalE (oGrid.idx 1376) (oGrid.dm 1376) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1376) oGrid.kl oGrid.kr 400 400 ⟨false,
  5914828616338159152687694674069359156648974228907824438157502326187165018⟩ ⟨false, 0⟩ ⟨false,
  33577300242317223266408822893403518561481475293976662043329812268498596394⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1376_800 : bothSeg evalE (oGrid.idx 1376) (oGrid.dm 1376) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1376) oGrid.kl oGrid.kr 400 800 ⟨false,
  33577300242317223266408822893403518561481475293976662043329812268498596394⟩ ⟨false, 0⟩ ⟨false,
  93753487001856080641977024644877163554212654784320719397181271790105291888⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1376_1200 : bothSeg evalE (oGrid.idx 1376) (oGrid.dm 1376) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1376) oGrid.kl oGrid.kr 400 1200 ⟨false,
  93753487001856080641977024644877163554212654784320719397181271790105291888⟩ ⟨false, 0⟩ ⟨false,
  164279316023296525477807703641636724901033801520972381471380921004119214376⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1376_1600 : bothSeg evalE (oGrid.idx 1376) (oGrid.dm 1376) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1376) oGrid.kl oGrid.kr 400 1600 ⟨false,
  164279316023296525477807703641636724901033801520972381471380921004119214376⟩ ⟨false, 0⟩ ⟨false,
  290488864325744694325577512559046598959035445592397936513324027196919905534⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1376_2000 : bothSeg evalE (oGrid.idx 1376) (oGrid.dm 1376) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1376) oGrid.kl oGrid.kr 400 2000 ⟨false,
  290488864325744694325577512559046598959035445592397936513324027196919905534⟩ ⟨false, 0⟩ ⟨false,
  469742524385171004711185837754018361500500933647070300990018801757135270672⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1376_2400 : bothLoop evalE (oGrid.idx 1376) (oGrid.dm 1376) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1376) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  469742524385171004711185837754018361500500933647070300990018801757135270672⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1376 : oGrid.row evalE 1376 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1376_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1376_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1376_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1376_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1376_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1376_2000).1
    (bothLoop_sound b_1376_2400).1))))))

theorem n_row_1376 : nGrid.row evalE 1376 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1376_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1376_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1376_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1376_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1376_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1376_2000).2 (bothLoop_sound b_1376_2400).2))))))

theorem b_1377_0 : bothSeg evalE (oGrid.idx 1377) (oGrid.dm 1377) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1377) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  6317988222459022680217304171796609594646958499381388054381494074752626158⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1377_400 : bothSeg evalE (oGrid.idx 1377) (oGrid.dm 1377) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1377) oGrid.kl oGrid.kr 400 400 ⟨false,
  6317988222459022680217304171796609594646958499381388054381494074752626158⟩ ⟨false, 0⟩ ⟨false,
  34379197018291188806302010932540775441005727482474150344207783469389752148⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1377_800 : bothSeg evalE (oGrid.idx 1377) (oGrid.dm 1377) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1377) oGrid.kl oGrid.kr 400 800 ⟨false,
  34379197018291188806302010932540775441005727482474150344207783469389752148⟩ ⟨false, 0⟩ ⟨false,
  94651733967163273898897966643904882408172212083745510636432215191193068766⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1377_1200 : bothSeg evalE (oGrid.idx 1377) (oGrid.dm 1377) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1377) oGrid.kl oGrid.kr 400 1200 ⟨false,
  94651733967163273898897966643904882408172212083745510636432215191193068766⟩ ⟨false, 0⟩ ⟨false,
  165469180874353892476456191292486203413226810651833192261903558894034893434⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1377_1600 : bothSeg evalE (oGrid.idx 1377) (oGrid.dm 1377) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1377) oGrid.kl oGrid.kr 400 1600 ⟨false,
  165469180874353892476456191292486203413226810651833192261903558894034893434⟩ ⟨false, 0⟩ ⟨false,
  291944782479064341923349986577991737206963319460463176470987753678566791258⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1377_2000 : bothSeg evalE (oGrid.idx 1377) (oGrid.dm 1377) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1377) oGrid.kl oGrid.kr 400 2000 ⟨false,
  291944782479064341923349986577991737206963319460463176470987753678566791258⟩ ⟨false, 0⟩ ⟨false,
  471431584904084010229137004904661642229536869608088187251455133442240170104⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1377_2400 : bothLoop evalE (oGrid.idx 1377) (oGrid.dm 1377) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1377) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  471431584904084010229137004904661642229536869608088187251455133442240170104⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1377 : oGrid.row evalE 1377 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1377_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1377_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1377_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1377_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1377_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1377_2000).1
    (bothLoop_sound b_1377_2400).1))))))

theorem n_row_1377 : nGrid.row evalE 1377 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1377_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1377_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1377_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1377_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1377_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1377_2000).2 (bothLoop_sound b_1377_2400).2))))))

theorem b_1378_0 : bothSeg evalE (oGrid.idx 1378) (oGrid.dm 1378) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1378) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  6720929462490568691595883360429549978612254106260121783456009435494589938⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1378_400 : bothSeg evalE (oGrid.idx 1378) (oGrid.dm 1378) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1378) oGrid.kl oGrid.kr 400 400 ⟨false,
  6720929462490568691595883360429549978612254106260121783456009435494589938⟩ ⟨false, 0⟩ ⟨false,
  35182272995209052706056610642610418297631119034945411718633871716330834002⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1378_800 : bothSeg evalE (oGrid.idx 1378) (oGrid.dm 1378) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1378) oGrid.kl oGrid.kr 400 800 ⟨false,
  35182272995209052706056610642610418297631119034945411718633871716330834002⟩ ⟨false, 0⟩ ⟨false,
  95547725962555683506132482278785693339681296726444484725105988456632082792⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1378_1200 : bothSeg evalE (oGrid.idx 1378) (oGrid.dm 1378) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1378) oGrid.kl oGrid.kr 400 1200 ⟨false,
  95547725962555683506132482278785693339681296726444484725105988456632082792⟩ ⟨false, 0⟩ ⟨false,
  166658145759608957921588040085565861224724382543754942259619997592197888316⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1378_1600 : bothSeg evalE (oGrid.idx 1378) (oGrid.dm 1378) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1378) oGrid.kl oGrid.kr 400 1600 ⟨false,
  166658145759608957921588040085565861224724382543754942259619997592197888316⟩ ⟨false, 0⟩ ⟨false,
  293399821842636127735835245050170933469605281793629366959718043481727513186⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1378_2000 : bothSeg evalE (oGrid.idx 1378) (oGrid.dm 1378) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1378) oGrid.kl oGrid.kr 400 2000 ⟨false,
  293399821842636127735835245050170933469605281793629366959718043481727513186⟩ ⟨false, 0⟩ ⟨false,
  473119806180596821135430557514012578451600063972675403225451724123184146352⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1378_2400 : bothLoop evalE (oGrid.idx 1378) (oGrid.dm 1378) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1378) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  473119806180596821135430557514012578451600063972675403225451724123184146352⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1378 : oGrid.row evalE 1378 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1378_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1378_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1378_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1378_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1378_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1378_2000).1
    (bothLoop_sound b_1378_2400).1))))))

theorem n_row_1378 : nGrid.row evalE 1378 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1378_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1378_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1378_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1378_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1378_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1378_2000).2 (bothLoop_sound b_1378_2400).2))))))

theorem b_1379_0 : bothSeg evalE (oGrid.idx 1379) (oGrid.dm 1379) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1379) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  7123709952553262657782109456048413120965337083078559864956285798868091972⟩ ⟨false, 0⟩ = true := by
  decide +kernel

theorem b_1379_400 : bothSeg evalE (oGrid.idx 1379) (oGrid.dm 1379) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1379) oGrid.kl oGrid.kr 400 400 ⟨false,
  7123709952553262657782109456048413120965337083078559864956285798868091972⟩ ⟨false, 0⟩ ⟨false,
  35986627153062577043670189707914844590341153101912385195888957584221725866⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1379_800 : bothSeg evalE (oGrid.idx 1379) (oGrid.dm 1379) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1379) oGrid.kl oGrid.kr 400 800 ⟨false,
  35986627153062577043670189707914844590341153101912385195888957584221725866⟩ ⟨false, 0⟩ ⟨false,
  96441594683299937077028836102393385350143981184898786488541945761989668844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1379_1200 : bothSeg evalE (oGrid.idx 1379) (oGrid.dm 1379) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1379) oGrid.kl oGrid.kr 400 1200 ⟨false,
  96441594683299937077028836102393385350143981184898786488541945761989668844⟩ ⟨false, 0⟩ ⟨false,
  167846263664999791143403684638042961236706942021330556063919769730813056256⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1379_1600 : bothSeg evalE (oGrid.idx 1379) (oGrid.dm 1379) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1379) oGrid.kl oGrid.kr 400 1600 ⟨false,
  167846263664999791143403684638042961236706942021330556063919769730813056256⟩ ⟨false, 0⟩ ⟨false,
  294854035329907271943299731411169114629347293016942976694002672039819744176⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1379_2000 : bothSeg evalE (oGrid.idx 1379) (oGrid.dm 1379) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1379) oGrid.kl oGrid.kr 400 2000 ⟨false,
  294854035329907271943299731411169114629347293016942976694002672039819744176⟩ ⟨false, 0⟩ ⟨false,
  474807241057668570672631071155462503080412633029074737767677630223193722504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1379_2400 : bothLoop evalE (oGrid.idx 1379) (oGrid.dm 1379) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1379) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  474807241057668570672631071155462503080412633029074737767677630223193722504⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1379 : oGrid.row evalE 1379 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1379_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1379_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1379_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1379_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1379_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1379_2000).1
    (bothLoop_sound b_1379_2400).1))))))

theorem n_row_1379 : nGrid.row evalE 1379 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1379_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1379_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1379_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1379_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1379_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1379_2000).2 (bothLoop_sound b_1379_2400).2))))))

end SandierSerfaty.CertData.Box
