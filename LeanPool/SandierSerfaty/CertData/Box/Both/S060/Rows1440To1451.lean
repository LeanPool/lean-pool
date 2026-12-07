/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1440–1451

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1440_0 : bothSeg evalE (oGrid.idx 1440) (oGrid.dm 1440) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1440) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  32404822396895028697821897304990852739345936921364487501548692953485740448⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1440_400 : bothSeg evalE (oGrid.idx 1440) (oGrid.dm 1440) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1440) oGrid.kl oGrid.kr 400 400 ⟨false,
  32404822396895028697821897304990852739345936921364487501548692953485740448⟩ ⟨false, 0⟩ ⟨false,
  88581027171824758785269729923237380628130828183792413853982327416643661776⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1440_800 : bothSeg evalE (oGrid.idx 1440) (oGrid.dm 1440) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1440) oGrid.kl oGrid.kr 400 800 ⟨false,
  88581027171824758785269729923237380628130828183792413853982327416643661776⟩ ⟨false, 0⟩ ⟨false,
  149233290572065904142337052288017516404194997984492408921567387836932418880⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1440_1200 : bothSeg evalE (oGrid.idx 1440) (oGrid.dm 1440) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1440) oGrid.kl oGrid.kr 400 1200 ⟨false,
  149233290572065904142337052288017516404194997984492408921567387836932418880⟩ ⟨false, 0⟩ ⟨false,
  239285266318551977863941295832858575306130482558623327005913202065347760146⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1440_1600 : bothSeg evalE (oGrid.idx 1440) (oGrid.dm 1440) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1440) oGrid.kl oGrid.kr 400 1600 ⟨false,
  239285266318551977863941295832858575306130482558623327005913202065347760146⟩ ⟨false, 0⟩ ⟨false,
  382561978118526508826790485692647443307281962563275383296345710636502600696⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1440_2000 : bothSeg evalE (oGrid.idx 1440) (oGrid.dm 1440) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1440) oGrid.kl oGrid.kr 400 2000 ⟨false,
  382561978118526508826790485692647443307281962563275383296345710636502600696⟩ ⟨false, 0⟩ ⟨false,
  576813596141613949426814996130079556804387129086080240199214044154367700930⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1440_2400 : bothLoop evalE (oGrid.idx 1440) (oGrid.dm 1440) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1440) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  576813596141613949426814996130079556804387129086080240199214044154367700930⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1440 : oGrid.row evalE 1440 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1440_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1440_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1440_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1440_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1440_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1440_2000).1
    (bothLoop_sound b_1440_2400).1))))))

theorem n_row_1440 : nGrid.row evalE 1440 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1440_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1440_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1440_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1440_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1440_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1440_2000).2 (bothLoop_sound b_1440_2400).2))))))

theorem b_1441_0 : bothSeg evalE (oGrid.idx 1441) (oGrid.dm 1441) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1441) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  32837016155277915820527999871242837362152935121810111576171061032914365774⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1441_400 : bothSeg evalE (oGrid.idx 1441) (oGrid.dm 1441) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1441) oGrid.kl oGrid.kr 400 400 ⟨false,
  32837016155277915820527999871242837362152935121810111576171061032914365774⟩ ⟨false, 0⟩ ⟨false,
  89466865136797832729282578948595301179703636057662881171671952421260749754⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1441_800 : bothSeg evalE (oGrid.idx 1441) (oGrid.dm 1441) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1441) oGrid.kl oGrid.kr 400 800 ⟨false,
  89466865136797832729282578948595301179703636057662881171671952421260749754⟩ ⟨false, 0⟩ ⟨false,
  150073752695784812309924060135557403662116978916811456992506274156407804250⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1441_1200 : bothSeg evalE (oGrid.idx 1441) (oGrid.dm 1441) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1441) oGrid.kl oGrid.kr 400 1200 ⟨false,
  150073752695784812309924060135557403662116978916811456992506274156407804250⟩ ⟨false, 0⟩ ⟨false,
  240433525771524739616166370782199294266845594846972068753370291458875042594⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1441_1600 : bothSeg evalE (oGrid.idx 1441) (oGrid.dm 1441) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1441) oGrid.kl oGrid.kr 400 1600 ⟨false,
  240433525771524739616166370782199294266845594846972068753370291458875042594⟩ ⟨false, 0⟩ ⟨false,
  383977505316529478272520323288620537142926103159885735858883721705047442330⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1441_2000 : bothSeg evalE (oGrid.idx 1441) (oGrid.dm 1441) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1441) oGrid.kl oGrid.kr 400 2000 ⟨false,
  383977505316529478272520323288620537142926103159885735858883721705047442330⟩ ⟨false, 0⟩ ⟨false,
  578464658288162572767825205216660563478767723133314943273282923122738259954⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1441_2400 : bothLoop evalE (oGrid.idx 1441) (oGrid.dm 1441) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1441) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  578464658288162572767825205216660563478767723133314943273282923122738259954⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1441 : oGrid.row evalE 1441 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1441_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1441_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1441_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1441_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1441_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1441_2000).1
    (bothLoop_sound b_1441_2400).1))))))

theorem n_row_1441 : nGrid.row evalE 1441 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1441_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1441_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1441_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1441_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1441_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1441_2000).2 (bothLoop_sound b_1441_2400).2))))))

theorem b_1442_0 : bothSeg evalE (oGrid.idx 1442) (oGrid.dm 1442) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1442) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  33270072319531875848440280282756678620595052453879306606848553464693247788⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1442_400 : bothSeg evalE (oGrid.idx 1442) (oGrid.dm 1442) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1442) oGrid.kl oGrid.kr 400 400 ⟨false,
  33270072319531875848440280282756678620595052453879306606848553464693247788⟩ ⟨false, 0⟩ ⟨false,
  90350825582973059578643935021294118206777630553180169064353575326191998844⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1442_800 : bothSeg evalE (oGrid.idx 1442) (oGrid.dm 1442) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1442) oGrid.kl oGrid.kr 400 800 ⟨false,
  90350825582973059578643935021294118206777630553180169064353575326191998844⟩ ⟨false, 0⟩ ⟨false,
  150913054056069344268798877028664749473070340086957588649685983800678558752⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1442_1200 : bothSeg evalE (oGrid.idx 1442) (oGrid.dm 1442) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1442) oGrid.kl oGrid.kr 400 1200 ⟨false,
  150913054056069344268798877028664749473070340086957588649685983800678558752⟩ ⟨false, 0⟩ ⟨false,
  241580606255841719531892139581523737310069241703982971649047970340148720182⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1442_1600 : bothSeg evalE (oGrid.idx 1442) (oGrid.dm 1442) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1442) oGrid.kl oGrid.kr 400 1600 ⟨false,
  241580606255841719531892139581523737310069241703982971649047970340148720182⟩ ⟨false, 0⟩ ⟨false,
  385391870337657937317209693398437577544305775804787164799078185388067125064⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1442_2000 : bothSeg evalE (oGrid.idx 1442) (oGrid.dm 1442) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1442) oGrid.kl oGrid.kr 400 2000 ⟨false,
  385391870337657937317209693398437577544305775804787164799078185388067125064⟩ ⟨false, 0⟩ ⟨false,
  580114593470015192903711975404467456818139908209519107454051811028797190584⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1442_2400 : bothLoop evalE (oGrid.idx 1442) (oGrid.dm 1442) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1442) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  580114593470015192903711975404467456818139908209519107454051811028797190584⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1442 : oGrid.row evalE 1442 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1442_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1442_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1442_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1442_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1442_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1442_2000).1
    (bothLoop_sound b_1442_2400).1))))))

theorem n_row_1442 : nGrid.row evalE 1442 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1442_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1442_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1442_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1442_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1442_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1442_2000).2 (bothLoop_sound b_1442_2400).2))))))

theorem b_1443_0 : bothSeg evalE (oGrid.idx 1443) (oGrid.dm 1443) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1443) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  33704027469944159010146305344472743687822431514239240108830108097081121388⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1443_400 : bothSeg evalE (oGrid.idx 1443) (oGrid.dm 1443) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1443) oGrid.kl oGrid.kr 400 400 ⟨false,
  33704027469944159010146305344472743687822431514239240108830108097081121388⟩ ⟨false, 0⟩ ⟨false,
  91232749784155358611190826933210939378190142702363186404166796839461841114⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1443_800 : bothSeg evalE (oGrid.idx 1443) (oGrid.dm 1443) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1443) oGrid.kl oGrid.kr 400 800 ⟨false,
  91232749784155358611190826933210939378190142702363186404166796839461841114⟩ ⟨false, 0⟩ ⟨false,
  151751207359676447870539229806350151798369685645279072360593733606524681260⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1443_1200 : bothSeg evalE (oGrid.idx 1443) (oGrid.dm 1443) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1443) oGrid.kl oGrid.kr 400 1200 ⟨false,
  151751207359676447870539229806350151798369685645279072360593733606524681260⟩ ⟨false, 0⟩ ⟨false,
  242726520440635338077895526446096977171272675335309818688725319072705507592⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1443_1600 : bothSeg evalE (oGrid.idx 1443) (oGrid.dm 1443) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1443) oGrid.kl oGrid.kr 400 1600 ⟨false,
  242726520440635338077895526446096977171272675335309818688725319072705507592⟩ ⟨false, 0⟩ ⟨false,
  386805085786519326945393724668874818599850588517651542343277248931134647898⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1443_2000 : bothSeg evalE (oGrid.idx 1443) (oGrid.dm 1443) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1443) oGrid.kl oGrid.kr 400 2000 ⟨false,
  386805085786519326945393724668874818599850588517651542343277248931134647898⟩ ⟨false, 0⟩ ⟨false,
  581763414226825469558795834932518438778502063140793691643318216605894711596⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1443_2400 : bothLoop evalE (oGrid.idx 1443) (oGrid.dm 1443) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1443) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  581763414226825469558795834932518438778502063140793691643318216605894711596⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1443 : oGrid.row evalE 1443 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1443_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1443_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1443_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1443_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1443_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1443_2000).1
    (bothLoop_sound b_1443_2400).1))))))

theorem n_row_1443 : nGrid.row evalE 1443 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1443_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1443_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1443_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1443_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1443_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1443_2000).2 (bothLoop_sound b_1443_2400).2))))))

theorem b_1444_0 : bothSeg evalE (oGrid.idx 1444) (oGrid.dm 1444) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1444) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  34138921373030149998442486686436052809495273974415932360613989973327603662⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1444_400 : bothSeg evalE (oGrid.idx 1444) (oGrid.dm 1444) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1444) oGrid.kl oGrid.kr 400 400 ⟨false,
  34138921373030149998442486686436052809495273974415932360613989973327603662⟩ ⟨false, 0⟩ ⟨false,
  92112447007859681600689300312904889060387997341163116651671028526441341726⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1444_800 : bothSeg evalE (oGrid.idx 1444) (oGrid.dm 1444) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1444) oGrid.kl oGrid.kr 400 800 ⟨false,
  92112447007859681600689300312904889060387997341163116651671028526441341726⟩ ⟨false, 0⟩ ⟨false,
  152588161934072213801379308190035724405301575165119274428302176942006341544⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1444_1200 : bothSeg evalE (oGrid.idx 1444) (oGrid.dm 1444) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1444) oGrid.kl oGrid.kr 400 1200 ⟨false,
  152588161934072213801379308190035724405301575165119274428302176942006341544⟩ ⟨false, 0⟩ ⟨false,
  243871217615864730394753546090842112083844456213352007644550398265992963356⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1444_1600 : bothSeg evalE (oGrid.idx 1444) (oGrid.dm 1444) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1444) oGrid.kl oGrid.kr 400 1600 ⟨false,
  243871217615864730394753546090842112083844456213352007644550398265992963356⟩ ⟨false, 0⟩ ⟨false,
  388217100888666079138928970356569870795108026056843310687064373407701089290⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1444_2000 : bothSeg evalE (oGrid.idx 1444) (oGrid.dm 1444) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1444) oGrid.kl oGrid.kr 400 2000 ⟨false,
  388217100888666079138928970356569870795108026056843310687064373407701089290⟩ ⟨false, 0⟩ ⟨false,
  583411069719275937228500182063833443546123311334781542800661589560437578428⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1444_2400 : bothLoop evalE (oGrid.idx 1444) (oGrid.dm 1444) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1444) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  583411069719275937228500182063833443546123311334781542800661589560437578428⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1444 : oGrid.row evalE 1444 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1444_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1444_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1444_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1444_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1444_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1444_2000).1
    (bothLoop_sound b_1444_2400).1))))))

theorem n_row_1444 : nGrid.row evalE 1444 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1444_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1444_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1444_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1444_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1444_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1444_2000).2 (bothLoop_sound b_1444_2400).2))))))

theorem b_1445_0 : bothSeg evalE (oGrid.idx 1445) (oGrid.dm 1445) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1445) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  34574798162026037447529877938721080429277474249928076434068748368952594692⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1445_400 : bothSeg evalE (oGrid.idx 1445) (oGrid.dm 1445) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1445) oGrid.kl oGrid.kr 400 400 ⟨false,
  34574798162026037447529877938721080429277474249928076434068748368952594692⟩ ⟨false, 0⟩ ⟨false,
  92989762581123532685917175999799977452711243988501551415259565317117365816⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1445_800 : bothSeg evalE (oGrid.idx 1445) (oGrid.dm 1445) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1445) oGrid.kl oGrid.kr 400 800 ⟨false,
  92989762581123532685917175999799977452711243988501551415259565317117365816⟩ ⟨false, 0⟩ ⟨false,
  153423928434715719385854028261536223416259928983541896009206752572383412390⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1445_1200 : bothSeg evalE (oGrid.idx 1445) (oGrid.dm 1445) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1445) oGrid.kl oGrid.kr 400 1200 ⟨false,
  153423928434715719385854028261536223416259928983541896009206752572383412390⟩ ⟨false, 0⟩ ⟨false,
  245014708399599319261916831125350336958396248628914419073170923308349864254⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1445_1600 : bothSeg evalE (oGrid.idx 1445) (oGrid.dm 1445) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1445) oGrid.kl oGrid.kr 400 1600 ⟨false,
  245014708399599319261916831125350336958396248628914419073170923308349864254⟩ ⟨false, 0⟩ ⟨false,
  389627926197879004516552903337508807845166369389547122780194068882661255194⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1445_2000 : bothSeg evalE (oGrid.idx 1445) (oGrid.dm 1445) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1445) oGrid.kl oGrid.kr 400 2000 ⟨false,
  389627926197879004516552903337508807845166369389547122780194068882661255194⟩ ⟨false, 0⟩ ⟨false,
  585057570436361312975896149788995054022604260496461587285627152151398101448⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1445_2400 : bothLoop evalE (oGrid.idx 1445) (oGrid.dm 1445) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1445) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  585057570436361312975896149788995054022604260496461587285627152151398101448⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1445 : oGrid.row evalE 1445 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1445_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1445_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1445_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1445_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1445_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1445_2000).1
    (bothLoop_sound b_1445_2400).1))))))

theorem n_row_1445 : nGrid.row evalE 1445 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1445_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1445_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1445_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1445_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1445_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1445_2000).2 (bothLoop_sound b_1445_2400).2))))))

theorem b_1446_0 : bothSeg evalE (oGrid.idx 1446) (oGrid.dm 1446) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1446) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  35011699433892131678514387163967244539845462545336928840786158089198918942⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1446_400 : bothSeg evalE (oGrid.idx 1446) (oGrid.dm 1446) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1446) oGrid.kl oGrid.kr 400 400 ⟨false,
  35011699433892131678514387163967244539845462545336928840786158089198918942⟩ ⟨false, 0⟩ ⟨false,
  93864499054228853215918809840448439999458711739951139526890892233792135056⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1446_800 : bothSeg evalE (oGrid.idx 1446) (oGrid.dm 1446) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1446) oGrid.kl oGrid.kr 400 800 ⟨false,
  93864499054228853215918809840448439999458711739951139526890892233792135056⟩ ⟨false, 0⟩ ⟨false,
  154258463026844547502273673081827361139769125836069149126360165753917980520⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1446_1200 : bothSeg evalE (oGrid.idx 1446) (oGrid.dm 1446) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1446) oGrid.kl oGrid.kr 400 1200 ⟨false,
  154258463026844547502273673081827361139769125836069149126360165753917980520⟩ ⟨false, 0⟩ ⟨false,
  246156948919804063754353127351075903185917551064483066435034622346845906842⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1446_1600 : bothSeg evalE (oGrid.idx 1446) (oGrid.dm 1446) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1446) oGrid.kl oGrid.kr 400 1600 ⟨false,
  246156948919804063754353127351075903185917551064483066435034622346845906842⟩ ⟨false, 0⟩ ⟨false,
  391037517777952355897981614713585572347965168394477132201643716209668930254⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1446_2000 : bothSeg evalE (oGrid.idx 1446) (oGrid.dm 1446) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1446) oGrid.kl oGrid.kr 400 2000 ⟨false,
  391037517777952355897981614713585572347965168394477132201643716209668930254⟩ ⟨false, 0⟩ ⟨false,
  586702872377173480151021462225737802916402600231015730821876449021081146266⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1446_2400 : bothLoop evalE (oGrid.idx 1446) (oGrid.dm 1446) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1446) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  586702872377173480151021462225737802916402600231015730821876449021081146266⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1446 : oGrid.row evalE 1446 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1446_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1446_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1446_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1446_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1446_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1446_2000).1
    (bothLoop_sound b_1446_2400).1))))))

theorem n_row_1446 : nGrid.row evalE 1446 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1446_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1446_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1446_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1446_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1446_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1446_2000).2 (bothLoop_sound b_1446_2400).2))))))

theorem b_1447_0 : bothSeg evalE (oGrid.idx 1447) (oGrid.dm 1447) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1447) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  35449670770937954837751785733117313367419959131399107606126773647018483762⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1447_400 : bothSeg evalE (oGrid.idx 1447) (oGrid.dm 1447) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1447) oGrid.kl oGrid.kr 400 400 ⟨false,
  35449670770937954837751785733117313367419959131399107606126773647018483762⟩ ⟨false, 0⟩ ⟨false,
  94736502056135742087455803325025429466384454515947721118277291410459603510⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1447_800 : bothSeg evalE (oGrid.idx 1447) (oGrid.dm 1447) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1447) oGrid.kl oGrid.kr 400 800 ⟨false,
  94736502056135742087455803325025429466384454515947721118277291410459603510⟩ ⟨false, 0⟩ ⟨false,
  155091763738952949521274438396306653373297588022661751469663508264201427480⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1447_1200 : bothSeg evalE (oGrid.idx 1447) (oGrid.dm 1447) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1447) oGrid.kl oGrid.kr 400 1200 ⟨false,
  155091763738952949521274438396306653373297588022661751469663508264201427480⟩ ⟨false, 0⟩ ⟨false,
  247297937167817352500856487496958534207673431991241810628300481640166550270⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1447_1600 : bothSeg evalE (oGrid.idx 1447) (oGrid.dm 1447) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1447) oGrid.kl oGrid.kr 400 1600 ⟨false,
  247297937167817352500856487496958534207673431991241810628300481640166550270⟩ ⟨false, 0⟩ ⟨false,
  392445873556171536702565086923556394238849264803866127971336092426231688742⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1447_2000 : bothSeg evalE (oGrid.idx 1447) (oGrid.dm 1447) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1447) oGrid.kl oGrid.kr 400 2000 ⟨false,
  392445873556171536702565086923556394238849264803866127971336092426231688742⟩ ⟨false, 0⟩ ⟨false,
  588346973404379116943300845033673951801243670274993946990912231399205035514⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1447_2400 : bothLoop evalE (oGrid.idx 1447) (oGrid.dm 1447) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1447) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  588346973404379116943300845033673951801243670274993946990912231399205035514⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1447 : oGrid.row evalE 1447 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1447_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1447_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1447_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1447_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1447_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1447_2000).1
    (bothLoop_sound b_1447_2400).1))))))

theorem n_row_1447 : nGrid.row evalE 1447 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1447_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1447_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1447_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1447_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1447_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1447_2000).2 (bothLoop_sound b_1447_2400).2))))))

theorem b_1448_0 : bothSeg evalE (oGrid.idx 1448) (oGrid.dm 1448) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1448) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  35888759658460454181992460528520569837718964402991714874865626007490712728⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1448_400 : bothSeg evalE (oGrid.idx 1448) (oGrid.dm 1448) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1448) oGrid.kl oGrid.kr 400 400 ⟨false,
  35888759658460454181992460528520569837718964402991714874865626007490712728⟩ ⟨false, 0⟩ ⟨false,
  95605567756412614950895916614867704787462154224406516033075600047004041592⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1448_800 : bothSeg evalE (oGrid.idx 1448) (oGrid.dm 1448) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1448) oGrid.kl oGrid.kr 400 800 ⟨false,
  95605567756412614950895916614867704787462154224406516033075600047004041592⟩ ⟨false, 0⟩ ⟨false,
  155923794861729467960888502202624189383871986552772139928320509671386400972⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1448_1200 : bothSeg evalE (oGrid.idx 1448) (oGrid.dm 1448) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1448) oGrid.kl oGrid.kr 400 1200 ⟨false,
  155923794861729467960888502202624189383871986552772139928320509671386400972⟩ ⟨false, 0⟩ ⟨false,
  248437637397288357236317818145551416199931107667655442996245460135768769800⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1448_1600 : bothSeg evalE (oGrid.idx 1448) (oGrid.dm 1448) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1448) oGrid.kl oGrid.kr 400 1600 ⟨false,
  248437637397288357236317818145551416199931107667655442996245460135768769800⟩ ⟨false, 0⟩ ⟨false,
  393852957722250269874718321715198667096400096816818341075560202974156784792⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1448_2000 : bothSeg evalE (oGrid.idx 1448) (oGrid.dm 1448) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1448) oGrid.kl oGrid.kr 400 2000 ⟨false,
  393852957722250269874718321715198667096400096816818341075560202974156784792⟩ ⟨false, 0⟩ ⟨false,
  589989837643156785459593309412695123395596469713531433268802635095359639848⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1448_2400 : bothLoop evalE (oGrid.idx 1448) (oGrid.dm 1448) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1448) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  589989837643156785459593309412695123395596469713531433268802635095359639848⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1448 : oGrid.row evalE 1448 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1448_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1448_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1448_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1448_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1448_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1448_2000).1
    (bothLoop_sound b_1448_2400).1))))))

theorem n_row_1448 : nGrid.row evalE 1448 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1448_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1448_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1448_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1448_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1448_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1448_2000).2 (bothLoop_sound b_1448_2400).2))))))

theorem b_1449_0 : bothSeg evalE (oGrid.idx 1449) (oGrid.dm 1449) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1449) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  36329013327342813053628754267575765093753871575723013569374145495663307188⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1449_400 : bothSeg evalE (oGrid.idx 1449) (oGrid.dm 1449) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1449) oGrid.kl oGrid.kr 400 400 ⟨false,
  36329013327342813053628754267575765093753871575723013569374145495663307188⟩ ⟨false, 0⟩ ⟨false,
  96471543849051254794369815165000863552214684794539126206716039377499502128⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1449_800 : bothSeg evalE (oGrid.idx 1449) (oGrid.dm 1449) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1449) oGrid.kl oGrid.kr 400 800 ⟨false,
  96471543849051254794369815165000863552214684794539126206716039377499502128⟩ ⟨false, 0⟩ ⟨false,
  156754547086452960088646691029549336239014874352957003268615507469588944850⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1449_1200 : bothSeg evalE (oGrid.idx 1449) (oGrid.dm 1449) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1449) oGrid.kl oGrid.kr 400 1200 ⟨false,
  156754547086452960088646691029549336239014874352957003268615507469588944850⟩ ⟨false, 0⟩ ⟨false,
  249576040262572787877323721608057446640371064353705607298983549244836881432⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1449_1600 : bothSeg evalE (oGrid.idx 1449) (oGrid.dm 1449) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1449) oGrid.kl oGrid.kr 400 1600 ⟨false,
  249576040262572787877323721608057446640371064353705607298983549244836881432⟩ ⟨false, 0⟩ ⟨false,
  395258760866726168565416881068467198986604120487930903006557432928975578988⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1449_2000 : bothSeg evalE (oGrid.idx 1449) (oGrid.dm 1449) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1449) oGrid.kl oGrid.kr 400 2000 ⟨false,
  395258760866726168565416881068467198986604120487930903006557432928975578988⟩ ⟨false, 0⟩ ⟨false,
  591631455619592422557460757675402471535421852937175194081745949379724756790⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1449_2400 : bothLoop evalE (oGrid.idx 1449) (oGrid.dm 1449) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1449) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  591631455619592422557460757675402471535421852937175194081745949379724756790⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1449 : oGrid.row evalE 1449 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1449_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1449_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1449_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1449_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1449_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1449_2000).1
    (bothLoop_sound b_1449_2400).1))))))

theorem n_row_1449 : nGrid.row evalE 1449 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1449_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1449_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1449_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1449_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1449_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1449_2000).2 (bothLoop_sound b_1449_2400).2))))))

theorem b_1450_0 : bothSeg evalE (oGrid.idx 1450) (oGrid.dm 1450) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1450) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  36770480157333045358964785595564581289248774189383295007638773010016820382⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1450_400 : bothSeg evalE (oGrid.idx 1450) (oGrid.dm 1450) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1450) oGrid.kl oGrid.kr 400 400 ⟨false,
  36770480157333045358964785595564581289248774189383295007638773010016820382⟩ ⟨false, 0⟩ ⟨false,
  97334238189770280337968261629662080857466298365097324746438171526116581408⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1450_800 : bothSeg evalE (oGrid.idx 1450) (oGrid.dm 1450) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1450) oGrid.kl oGrid.kr 400 800 ⟨false,
  97334238189770280337968261629662080857466298365097324746438171526116581408⟩ ⟨false, 0⟩ ⟨false,
  157583998269948497185291550888889007198292921452165407088738792476558349450⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1450_1200 : bothSeg evalE (oGrid.idx 1450) (oGrid.dm 1450) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1450) oGrid.kl oGrid.kr 400 1200 ⟨false,
  157583998269948497185291550888889007198292921452165407088738792476558349450⟩ ⟨false, 0⟩ ⟨false,
  250713123583688523834517142086283847006775105831608253051470632151608333748⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1450_1600 : bothSeg evalE (oGrid.idx 1450) (oGrid.dm 1450) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1450) oGrid.kl oGrid.kr 400 1600 ⟨false,
  250713123583688523834517142086283847006775105831608253051470632151608333748⟩ ⟨false, 0⟩ ⟨false,
  396663260745916183283110962938457828378752719843304394129736427737421869142⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1450_2000 : bothSeg evalE (oGrid.idx 1450) (oGrid.dm 1450) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1450) oGrid.kl oGrid.kr 400 2000 ⟨false,
  396663260745916183283110962938457828378752719843304394129736427737421869142⟩ ⟨false, 0⟩ ⟨false,
  593271805025634707147316775736356188029096461752705677315410298197307746406⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1450_2400 : bothLoop evalE (oGrid.idx 1450) (oGrid.dm 1450) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1450) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  593271805025634707147316775736356188029096461752705677315410298197307746406⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1450 : oGrid.row evalE 1450 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1450_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1450_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1450_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1450_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1450_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1450_2000).1
    (bothLoop_sound b_1450_2400).1))))))

theorem n_row_1450 : nGrid.row evalE 1450 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1450_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1450_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1450_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1450_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1450_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1450_2000).2 (bothLoop_sound b_1450_2400).2))))))

theorem b_1451_0 : bothSeg evalE (oGrid.idx 1451) (oGrid.dm 1451) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1451) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  37213209703624535510196541342785964671502210156628590632502790625209658636⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1451_400 : bothSeg evalE (oGrid.idx 1451) (oGrid.dm 1451) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1451) oGrid.kl oGrid.kr 400 400 ⟨false,
  37213209703624535510196541342785964671502210156628590632502790625209658636⟩ ⟨false, 0⟩ ⟨false,
  98193480437386300177964616417748571972981531406778145380677515830595093274⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1451_800 : bothSeg evalE (oGrid.idx 1451) (oGrid.dm 1451) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1451) oGrid.kl oGrid.kr 400 800 ⟨false,
  98193480437386300177964616417748571972981531406778145380677515830595093274⟩ ⟨false, 0⟩ ⟨false,
  158412120243734473271626396762892601163211290487124922870702361563201667700⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1451_1200 : bothSeg evalE (oGrid.idx 1451) (oGrid.dm 1451) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1451) oGrid.kl oGrid.kr 400 1200 ⟨false,
  158412120243734473271626396762892601163211290487124922870702361563201667700⟩ ⟨false, 0⟩ ⟨false,
  251848859155462455362102923341889096795770881963868066074754868675503354684⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1451_1600 : bothSeg evalE (oGrid.idx 1451) (oGrid.dm 1451) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1451) oGrid.kl oGrid.kr 400 1600 ⟨false,
  251848859155462455362102923341889096795770881963868066074754868675503354684⟩ ⟨false, 0⟩ ⟨false,
  398066429091063259314360733221313930342889248381537332670543539522486563674⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1451_2000 : bothSeg evalE (oGrid.idx 1451) (oGrid.dm 1451) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1451) oGrid.kl oGrid.kr 400 2000 ⟨false,
  398066429091063259314360733221313930342889248381537332670543539522486563674⟩ ⟨false, 0⟩ ⟨false,
  594910857528241637764061933848972580396338677614282436820577435573209244066⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1451_2400 : bothLoop evalE (oGrid.idx 1451) (oGrid.dm 1451) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1451) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  594910857528241637764061933848972580396338677614282436820577435573209244066⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1451 : oGrid.row evalE 1451 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1451_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1451_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1451_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1451_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1451_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1451_2000).1
    (bothLoop_sound b_1451_2400).1))))))

theorem n_row_1451 : nGrid.row evalE 1451 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1451_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1451_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1451_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1451_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1451_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1451_2000).2 (bothLoop_sound b_1451_2400).2))))))

end SandierSerfaty.CertData.Box
