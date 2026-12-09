/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1404–1415

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1404_0 : bothSeg evalE (oGrid.idx 1404) (oGrid.dm 1404) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1404) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  17258457980001762301363962767770789065284323570026761028607886243313252926⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1404_400 : bothSeg evalE (oGrid.idx 1404) (oGrid.dm 1404) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1404) oGrid.kl oGrid.kr 400 400 ⟨false,
  17258457980001762301363962767770789065284323570026761028607886243313252926⟩ ⟨false, 0⟩ ⟨false,
  56722323342346712800390576349289044368089526971872515070789708449431362264⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1404_800 : bothSeg evalE (oGrid.idx 1404) (oGrid.dm 1404) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1404) oGrid.kl oGrid.kr 400 800 ⟨false,
  56722323342346712800390576349289044368089526971872515070789708449431362264⟩ ⟨false, 0⟩ ⟨false,
  118378795231383128550354135770235869905781871006392009229303886426554622468⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1404_1200 : bothSeg evalE (oGrid.idx 1404) (oGrid.dm 1404) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1404) oGrid.kl oGrid.kr 400 1200 ⟨false,
  118378795231383128550354135770235869905781871006392009229303886426554622468⟩ ⟨false, 0⟩ ⟨false,
  197363659265259478118807797386243581267728964906675749812882138365254561112⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1404_1600 : bothSeg evalE (oGrid.idx 1404) (oGrid.dm 1404) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1404) oGrid.kl oGrid.kr 400 1600 ⟨false,
  197363659265259478118807797386243581267728964906675749812882138365254561112⟩ ⟨false, 0⟩ ⟨false,
  331030469754541201638681657174725585835837474486344738071279629853158479704⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1404_2000 : bothSeg evalE (oGrid.idx 1404) (oGrid.dm 1404) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1404) oGrid.kl oGrid.kr 400 2000 ⟨false,
  331030469754541201638681657174725585835837474486344738071279629853158479704⟩ ⟨false, 0⟩ ⟨false,
  516826835843014809117586485362240232688456303420067491903462892709271948490⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1404_2400 : bothLoop evalE (oGrid.idx 1404) (oGrid.dm 1404) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1404) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  516826835843014809117586485362240232688456303420067491903462892709271948490⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1404 : oGrid.row evalE 1404 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1404_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1404_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1404_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1404_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1404_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1404_2000).1
    (bothLoop_sound b_1404_2400).1))))))

theorem n_row_1404 : nGrid.row evalE 1404 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1404_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1404_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1404_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1404_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1404_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1404_2000).2 (bothLoop_sound b_1404_2400).2))))))

theorem b_1405_0 : bothSeg evalE (oGrid.idx 1405) (oGrid.dm 1405) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1405) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  17669537645117057315880254168335288544309148707127080410077687848949451280⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1405_400 : bothSeg evalE (oGrid.idx 1405) (oGrid.dm 1405) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1405) oGrid.kl oGrid.kr 400 400 ⟨false,
  17669537645117057315880254168335288544309148707127080410077687848949451280⟩ ⟨false, 0⟩ ⟨false,
  57581645135591161145766543256428244317545870663620250772798667679418745974⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1405_800 : bothSeg evalE (oGrid.idx 1405) (oGrid.dm 1405) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1405) oGrid.kl oGrid.kr 400 800 ⟨false,
  57581645135591161145766543256428244317545870663620250772798667679418745974⟩ ⟨false, 0⟩ ⟨false,
  119247144565950024188952010379588982232180782155818271194051840966493674716⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1405_1200 : bothSeg evalE (oGrid.idx 1405) (oGrid.dm 1405) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1405) oGrid.kl oGrid.kr 400 1200 ⟨false,
  119247144565950024188952010379588982232180782155818271194051840966493674716⟩ ⟨false, 0⟩ ⟨false,
  198538847278446751282805255264234427920241592572983793028815848226853732144⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1405_1600 : bothSeg evalE (oGrid.idx 1405) (oGrid.dm 1405) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1405) oGrid.kl oGrid.kr 400 1600 ⟨false,
  198538847278446751282805255264234427920241592572983793028815848226853732144⟩ ⟨false, 0⟩ ⟨false,
  332472277021820691448405587449939848376507063914231556627162300650730799530⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1405_2000 : bothSeg evalE (oGrid.idx 1405) (oGrid.dm 1405) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1405) oGrid.kl oGrid.kr 400 2000 ⟨false,
  332472277021820691448405587449939848376507063914231556627162300650730799530⟩ ⟨false, 0⟩ ⟨false,
  518502866446987269170100306627229970143012121427533755302591242933010241388⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1405_2400 : bothLoop evalE (oGrid.idx 1405) (oGrid.dm 1405) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1405) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  518502866446987269170100306627229970143012121427533755302591242933010241388⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1405 : oGrid.row evalE 1405 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1405_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1405_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1405_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1405_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1405_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1405_2000).1
    (bothLoop_sound b_1405_2400).1))))))

theorem n_row_1405 : nGrid.row evalE 1405 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1405_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1405_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1405_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1405_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1405_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1405_2000).2 (bothLoop_sound b_1405_2400).2))))))

theorem b_1406_0 : bothSeg evalE (oGrid.idx 1406) (oGrid.dm 1406) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1406) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  18081168432148784767076463007613134901607580899269347572630041537933204252⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1406_400 : bothSeg evalE (oGrid.idx 1406) (oGrid.dm 1406) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1406) oGrid.kl oGrid.kr 400 400 ⟨false,
  18081168432148784767076463007613134901607580899269347572630041537933204252⟩ ⟨false, 0⟩ ⟨false,
  58443312831592646091231304383906116773472161698016908830374766819633640804⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1406_800 : bothSeg evalE (oGrid.idx 1406) (oGrid.dm 1406) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1406) oGrid.kl oGrid.kr 400 800 ⟨false,
  58443312831592646091231304383906116773472161698016908830374766819633640804⟩ ⟨false, 0⟩ ⟨false,
  120115036321031416916194138378517096089998643176470133332575063730435129508⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1406_1200 : bothSeg evalE (oGrid.idx 1406) (oGrid.dm 1406) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1406) oGrid.kl oGrid.kr 400 1200 ⟨false,
  120115036321031416916194138378517096089998643176470133332575063730435129508⟩ ⟨false, 0⟩ ⟨false,
  199713623340373833797228403881452467066070497996301272641611350380911054946⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1406_1600 : bothSeg evalE (oGrid.idx 1406) (oGrid.dm 1406) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1406) oGrid.kl oGrid.kr 400 1600 ⟨false,
  199713623340373833797228403881452467066070497996301272641611350380911054946⟩ ⟨false, 0⟩ ⟨false,
  333913691532875168307950788985881555982603811871806485108767438616327969210⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1406_2000 : bothSeg evalE (oGrid.idx 1406) (oGrid.dm 1406) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1406) oGrid.kl oGrid.kr 400 2000 ⟨false,
  333913691532875168307950788985881555982603811871806485108767438616327969210⟩ ⟨false, 0⟩ ⟨false,
  520178541901789144686040643778586867519593338037240697006954596326464719656⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1406_2400 : bothLoop evalE (oGrid.idx 1406) (oGrid.dm 1406) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1406) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  520178541901789144686040643778586867519593338037240697006954596326464719656⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1406 : oGrid.row evalE 1406 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1406_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1406_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1406_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1406_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1406_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1406_2000).1
    (bothLoop_sound b_1406_2400).1))))))

theorem n_row_1406 : nGrid.row evalE 1406 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1406_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1406_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1406_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1406_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1406_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1406_2000).2 (bothLoop_sound b_1406_2400).2))))))

theorem b_1407_0 : bothSeg evalE (oGrid.idx 1407) (oGrid.dm 1407) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1407) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  18493352517231406548333399369383020300504442363779112539216591769217305642⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1407_400 : bothSeg evalE (oGrid.idx 1407) (oGrid.dm 1407) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1407) oGrid.kl oGrid.kr 400 400 ⟨false,
  18493352517231406548333399369383020300504442363779112539216591769217305642⟩ ⟨false, 0⟩ ⟨false,
  59307288626890194419497484381494576447891296178717534869071441892917687512⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1407_800 : bothSeg evalE (oGrid.idx 1407) (oGrid.dm 1407) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1407) oGrid.kl oGrid.kr 400 800 ⟨false,
  59307288626890194419497484381494576447891296178717534869071441892917687512⟩ ⟨false, 0⟩ ⟨false,
  120982472430391580183982826688561629688081977852178021667322548814597240820⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1407_1200 : bothSeg evalE (oGrid.idx 1407) (oGrid.dm 1407) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1407) oGrid.kl oGrid.kr 400 1200 ⟨false,
  120982472430391580183982826688561629688081977852178021667322548814597240820⟩ ⟨false, 0⟩ ⟨false,
  200887982230441532242293026551887138261345914217931299789430521086959339700⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1407_1600 : bothSeg evalE (oGrid.idx 1407) (oGrid.dm 1407) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1407) oGrid.kl oGrid.kr 400 1600 ⟨false,
  200887982230441532242293026551887138261345914217931299789430521086959339700⟩ ⟨false, 0⟩ ⟨false,
  335354707998197113968463583442633564404843419679673250624082976765298140554⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1407_2000 : bothSeg evalE (oGrid.idx 1407) (oGrid.dm 1407) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1407) oGrid.kl oGrid.kr 400 2000 ⟨false,
  335354707998197113968463583442633564404843419679673250624082976765298140554⟩ ⟨false, 0⟩ ⟨false,
  521853856849886185855668085241004144072353064263799931584491070591284782986⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1407_2400 : bothLoop evalE (oGrid.idx 1407) (oGrid.dm 1407) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1407) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  521853856849886185855668085241004144072353064263799931584491070591284782986⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1407 : oGrid.row evalE 1407 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1407_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1407_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1407_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1407_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1407_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1407_2000).1
    (bothLoop_sound b_1407_2400).1))))))

theorem n_row_1407 : nGrid.row evalE 1407 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1407_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1407_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1407_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1407_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1407_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1407_2000).2 (bothLoop_sound b_1407_2400).2))))))

theorem b_1408_0 : bothSeg evalE (oGrid.idx 1408) (oGrid.dm 1408) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1408) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  18906095293518882144502384785000786678390529654647589892017052466063106260⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1408_400 : bothSeg evalE (oGrid.idx 1408) (oGrid.dm 1408) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1408) oGrid.kl oGrid.kr 400 400 ⟨false,
  18906095293518882144502384785000786678390529654647589892017052466063106260⟩ ⟨false, 0⟩ ⟨false,
  60173542269515356698131931199018793882170736887045969977221981779859870052⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1408_800 : bothSeg evalE (oGrid.idx 1408) (oGrid.dm 1408) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1408) oGrid.kl oGrid.kr 400 800 ⟨false,
  60173542269515356698131931199018793882170736887045969977221981779859870052⟩ ⟨false, 0⟩ ⟨false,
  121849451505742855562112924594129386687787300599707507167618187480248467028⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1408_1200 : bothSeg evalE (oGrid.idx 1408) (oGrid.dm 1408) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1408) oGrid.kl oGrid.kr 400 1200 ⟨false,
  121849451505742855562112924594129386687787300599707507167618187480248467028⟩ ⟨false, 0⟩ ⟨false,
  202061916615430776151446779203935712806774880306421687134825782181152186510⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1408_1600 : bothSeg evalE (oGrid.idx 1408) (oGrid.dm 1408) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1408) oGrid.kl oGrid.kr 400 1600 ⟨false,
  202061916615430776151446779203935712806774880306421687134825782181152186510⟩ ⟨false, 0⟩ ⟨false,
  336795319015784236890190807424554454741407811626086768600992020456892625438⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1408_2000 : bothSeg evalE (oGrid.idx 1408) (oGrid.dm 1408) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1408) oGrid.kl oGrid.kr 400 2000 ⟨false,
  336795319015784236890190807424554454741407811626086768600992020456892625438⟩ ⟨false, 0⟩ ⟨false,
  523528803821336123829094352758893417087303969925240220203973297683542173484⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1408_2400 : bothLoop evalE (oGrid.idx 1408) (oGrid.dm 1408) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1408) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  523528803821336123829094352758893417087303969925240220203973297683542173484⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1408 : oGrid.row evalE 1408 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1408_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1408_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1408_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1408_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1408_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1408_2000).1
    (bothLoop_sound b_1408_2400).1))))))

theorem n_row_1408 : nGrid.row evalE 1408 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1408_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1408_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1408_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1408_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1408_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1408_2000).2 (bothLoop_sound b_1408_2400).2))))))

theorem b_1409_0 : bothSeg evalE (oGrid.idx 1409) (oGrid.dm 1409) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1409) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  19319393493822186945004914526602117627882516173963979851686218902555886612⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1409_400 : bothSeg evalE (oGrid.idx 1409) (oGrid.dm 1409) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1409) oGrid.kl oGrid.kr 400 400 ⟨false,
  19319393493822186945004914526602117627882516173963979851686218902555886612⟩ ⟨false, 0⟩ ⟨false,
  61042025792238518328810443758787531914287752657008346404634661435175980220⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1409_800 : bothSeg evalE (oGrid.idx 1409) (oGrid.dm 1409) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1409) oGrid.kl oGrid.kr 400 800 ⟨false,
  61042025792238518328810443758787531914287752657008346404634661435175980220⟩ ⟨false, 0⟩ ⟨false,
  122715969230921850431391783961573293606901000052971780402527618623144261610⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1409_1200 : bothSeg evalE (oGrid.idx 1409) (oGrid.dm 1409) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1409) oGrid.kl oGrid.kr 400 1200 ⟨false,
  122715969230921850431391783961573293606901000052971780402527618623144261610⟩ ⟨false, 0⟩ ⟨false,
  203235417631315195687982599074386228908973902828012063589898854801247890632⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1409_1600 : bothSeg evalE (oGrid.idx 1409) (oGrid.dm 1409) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1409) oGrid.kl oGrid.kr 400 1600 ⟨false,
  203235417631315195687982599074386228908973902828012063589898854801247890632⟩ ⟨false, 0⟩ ⟨false,
  338235515652951856164893159214935818989681180511353795918121378446161467662⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1409_2000 : bothSeg evalE (oGrid.idx 1409) (oGrid.dm 1409) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1409) oGrid.kl oGrid.kr 400 2000 ⟨false,
  338235515652951856164893159214935818989681180511353795918121378446161467662⟩ ⟨false, 0⟩ ⟨false,
  525203373815600975074408494816914859419293703200451080841010998969263024126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1409_2400 : bothLoop evalE (oGrid.idx 1409) (oGrid.dm 1409) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1409) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  525203373815600975074408494816914859419293703200451080841010998969263024126⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1409 : oGrid.row evalE 1409 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1409_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1409_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1409_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1409_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1409_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1409_2000).1
    (bothLoop_sound b_1409_2400).1))))))

theorem n_row_1409 : nGrid.row evalE 1409 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1409_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1409_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1409_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1409_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1409_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1409_2000).2 (bothLoop_sound b_1409_2400).2))))))

theorem b_1410_0 : bothSeg evalE (oGrid.idx 1410) (oGrid.dm 1410) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1410) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  19733245316693509488376399897721923173235560527341902424228407957108395488⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1410_400 : bothSeg evalE (oGrid.idx 1410) (oGrid.dm 1410) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1410) oGrid.kl oGrid.kr 400 400 ⟨false,
  19733245316693509488376399897721923173235560527341902424228407957108395488⟩ ⟨false, 0⟩ ⟨false,
  61912688942735237112770600321056175891949047671321326348819132762327149994⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1410_800 : bothSeg evalE (oGrid.idx 1410) (oGrid.dm 1410) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1410) oGrid.kl oGrid.kr 400 800 ⟨false,
  61912688942735237112770600321056175891949047671321326348819132762327149994⟩ ⟨false, 0⟩ ⟨false,
  123582013174403868928200686200133484365360693947631800843383092762733313304⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1410_1200 : bothSeg evalE (oGrid.idx 1410) (oGrid.dm 1410) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1410) oGrid.kl oGrid.kr 400 1200 ⟨false,
  123582013174403868928200686200133484365360693947631800843383092762733313304⟩ ⟨false, 0⟩ ⟨false,
  204408467662804763029892868468541080906631526994380622533106413938093149056⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1410_1600 : bothSeg evalE (oGrid.idx 1410) (oGrid.dm 1410) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1410) oGrid.kl oGrid.kr 400 1600 ⟨false,
  204408467662804763029892868468541080906631526994380622533106413938093149056⟩ ⟨false, 0⟩ ⟨false,
  339675280225876349381492604555001326114083529321651744768855595815904315528⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1410_2000 : bothSeg evalE (oGrid.idx 1410) (oGrid.dm 1410) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1410) oGrid.kl oGrid.kr 400 2000 ⟨false,
  339675280225876349381492604555001326114083529321651744768855595815904315528⟩ ⟨false, 0⟩ ⟨false,
  526877549081090409665385951842701837152772282591747894478124404314493055440⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1410_2400 : bothLoop evalE (oGrid.idx 1410) (oGrid.dm 1410) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1410) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  526877549081090409665385951842701837152772282591747894478124404314493055440⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1410 : oGrid.row evalE 1410 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1410_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1410_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1410_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1410_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1410_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1410_2000).1
    (bothLoop_sound b_1410_2400).1))))))

theorem n_row_1410 : nGrid.row evalE 1410 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1410_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1410_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1410_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1410_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1410_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1410_2000).2 (bothLoop_sound b_1410_2400).2))))))

theorem b_1411_0 : bothSeg evalE (oGrid.idx 1411) (oGrid.dm 1411) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1411) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  20147650014179965325293577228899655518500958307401161990327744605837752506⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1411_400 : bothSeg evalE (oGrid.idx 1411) (oGrid.dm 1411) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1411) oGrid.kl oGrid.kr 400 400 ⟨false,
  20147650014179965325293577228899655518500958307401161990327744605837752506⟩ ⟨false, 0⟩ ⟨false,
  62785473369995792452431986791521044608920855928648323470491342020894116856⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1411_800 : bothSeg evalE (oGrid.idx 1411) (oGrid.dm 1411) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1411) oGrid.kl oGrid.kr 400 800 ⟨false,
  62785473369995792452431986791521044608920855928648323470491342020894116856⟩ ⟨false, 0⟩ ⟨false,
  124447556842570496305786297889817158603858579987893184494379460855707116600⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1411_1200 : bothSeg evalE (oGrid.idx 1411) (oGrid.dm 1411) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1411) oGrid.kl oGrid.kr 400 1200 ⟨false,
  124447556842570496305786297889817158603858579987893184494379460855707116600⟩ ⟨false, 0⟩ ⟨false,
  205581040779501735107670740050467885490899211105532224227979247441045371472⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1411_1600 : bothSeg evalE (oGrid.idx 1411) (oGrid.dm 1411) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1411) oGrid.kl oGrid.kr 400 1600 ⟨false,
  205581040779501735107670740050467885490899211105532224227979247441045371472⟩ ⟨false, 0⟩ ⟨false,
  341114586735750902079624253981502418707525311499949972405375990437287167702⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1411_2000 : bothSeg evalE (oGrid.idx 1411) (oGrid.dm 1411) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1411) oGrid.kl oGrid.kr 400 2000 ⟨false,
  341114586735750902079624253981502418707525311499949972405375990437287167702⟩ ⟨false, 0⟩ ⟨false,
  528551303551317421143802535967387422308456441553269833838063126964620766530⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1411_2400 : bothLoop evalE (oGrid.idx 1411) (oGrid.dm 1411) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1411) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  528551303551317421143802535967387422308456441553269833838063126964620766530⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1411 : oGrid.row evalE 1411 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1411_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1411_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1411_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1411_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1411_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1411_2000).1
    (bothLoop_sound b_1411_2400).1))))))

theorem n_row_1411 : nGrid.row evalE 1411 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1411_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1411_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1411_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1411_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1411_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1411_2000).2 (bothLoop_sound b_1411_2400).2))))))

theorem b_1412_0 : bothSeg evalE (oGrid.idx 1412) (oGrid.dm 1412) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1412) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  20562605407040528507922824730186223589200589430402357797816169192178464724⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1412_400 : bothSeg evalE (oGrid.idx 1412) (oGrid.dm 1412) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1412) oGrid.kl oGrid.kr 400 400 ⟨false,
  20562605407040528507922824730186223589200589430402357797816169192178464724⟩ ⟨false, 0⟩ ⟨false,
  63660319270890114629588262823638535306267613554310806205766930076299284170⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1412_800 : bothSeg evalE (oGrid.idx 1412) (oGrid.dm 1412) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1412) oGrid.kl oGrid.kr 400 800 ⟨false,
  63660319270890114629588262823638535306267613554310806205766930076299284170⟩ ⟨false, 0⟩ ⟨false,
  125312603481358470206807952447701802358302986767682393319955542530951447118⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1412_1200 : bothSeg evalE (oGrid.idx 1412) (oGrid.dm 1412) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1412) oGrid.kl oGrid.kr 400 1200 ⟨false,
  125312603481358470206807952447701802358302986767682393319955542530951447118⟩ ⟨false, 0⟩ ⟨false,
  206753139337820806380432563461508271582996185551728681156447311358410545818⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1412_1600 : bothSeg evalE (oGrid.idx 1412) (oGrid.dm 1412) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1412) oGrid.kl oGrid.kr 400 1600 ⟨false,
  206753139337820806380432563461508271582996185551728681156447311358410545818⟩ ⟨false, 0⟩ ⟨false,
  342553437470705467476429431065631695654346692999481282127718256261122870334⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1412_2000 : bothSeg evalE (oGrid.idx 1412) (oGrid.dm 1412) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1412) oGrid.kl oGrid.kr 400 2000 ⟨false,
  342553437470705467476429431065631695654346692999481282127718256261122870334⟩ ⟨false, 0⟩ ⟨false,
  530224639446818206642040415948550990874228636139557474903579992746150917546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1412_2400 : bothLoop evalE (oGrid.idx 1412) (oGrid.dm 1412) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1412) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  530224639446818206642040415948550990874228636139557474903579992746150917546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1412 : oGrid.row evalE 1412 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1412_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1412_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1412_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1412_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1412_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1412_2000).1
    (bothLoop_sound b_1412_2400).1))))))

theorem n_row_1412 : nGrid.row evalE 1412 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1412_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1412_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1412_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1412_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1412_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1412_2000).2 (bothLoop_sound b_1412_2400).2))))))

theorem b_1413_0 : bothSeg evalE (oGrid.idx 1413) (oGrid.dm 1413) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1413) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  20978107556945565029967471434121136729402751471093056712193839009244782288⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1413_400 : bothSeg evalE (oGrid.idx 1413) (oGrid.dm 1413) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1413) oGrid.kl oGrid.kr 400 400 ⟨false,
  20978107556945565029967471434121136729402751471093056712193839009244782288⟩ ⟨false, 0⟩ ⟨false,
  64537156068114566021806185190089820385353414213053828091801061500401038272⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1413_800 : bothSeg evalE (oGrid.idx 1413) (oGrid.dm 1413) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1413) oGrid.kl oGrid.kr 400 800 ⟨false,
  64537156068114566021806185190089820385353414213053828091801061500401038272⟩ ⟨false, 0⟩ ⟨false,
  126177111404006566891580977924753707889595479075766625136794013696306572868⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1413_1200 : bothSeg evalE (oGrid.idx 1413) (oGrid.dm 1413) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1413) oGrid.kl oGrid.kr 400 1200 ⟨false,
  126177111404006566891580977924753707889595479075766625136794013696306572868⟩ ⟨false, 0⟩ ⟨false,
  207924722514577821944358126015702227612877512741836637408283166124482080900⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1413_1600 : bothSeg evalE (oGrid.idx 1413) (oGrid.dm 1413) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1413) oGrid.kl oGrid.kr 400 1600 ⟨false,
  207924722514577821944358126015702227612877512741836637408283166124482080900⟩ ⟨false, 0⟩ ⟨false,
  343991791539395286760548203602742924816522105960434623379715305417303346290⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1413_2000 : bothSeg evalE (oGrid.idx 1413) (oGrid.dm 1413) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1413) oGrid.kl oGrid.kr 400 2000 ⟨false,
  343991791539395286760548203602742924816522105960434623379715305417303346290⟩ ⟨false, 0⟩ ⟨false,
  531897515808740607560293494606043390507322489698408381980081383423064192840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1413_2400 : bothLoop evalE (oGrid.idx 1413) (oGrid.dm 1413) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1413) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  531897515808740607560293494606043390507322489698408381980081383423064192840⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1413 : oGrid.row evalE 1413 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1413_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1413_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1413_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1413_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1413_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1413_2000).1
    (bothLoop_sound b_1413_2400).1))))))

theorem n_row_1413 : nGrid.row evalE 1413 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1413_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1413_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1413_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1413_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1413_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1413_2000).2 (bothLoop_sound b_1413_2400).2))))))

theorem b_1414_0 : bothSeg evalE (oGrid.idx 1414) (oGrid.dm 1414) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1414) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  21394151842101938676792705607762817070011637526290417219340066605126686222⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1414_400 : bothSeg evalE (oGrid.idx 1414) (oGrid.dm 1414) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1414) oGrid.kl oGrid.kr 400 400 ⟨false,
  21394151842101938676792705607762817070011637526290417219340066605126686222⟩ ⟨false, 0⟩ ⟨false,
  65415907952361368513376297241560702131484383555364598563242665063605399930⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1414_800 : bothSeg evalE (oGrid.idx 1414) (oGrid.dm 1414) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1414) oGrid.kl oGrid.kr 400 800 ⟨false,
  65415907952361368513376297241560702131484383555364598563242665063605399930⟩ ⟨false, 0⟩ ⟨false,
  127041074218474489423966332069549610214108209229695498575859457490850857142⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1414_1200 : bothSeg evalE (oGrid.idx 1414) (oGrid.dm 1414) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1414) oGrid.kl oGrid.kr 400 1200 ⟨false,
  127041074218474489423966332069549610214108209229695498575859457490850857142⟩ ⟨false, 0⟩ ⟨false,
  209095783823257699621132309526341647103196636311998647790767233583645220398⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1414_1600 : bothSeg evalE (oGrid.idx 1414) (oGrid.dm 1414) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1414) oGrid.kl oGrid.kr 400 1600 ⟨false,
  209095783823257699621132309526341647103196636311998647790767233583645220398⟩ ⟨false, 0⟩ ⟨false,
  345429642387268618600955325103660754292518596208348076774482705113776621110⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1414_2000 : bothSeg evalE (oGrid.idx 1414) (oGrid.dm 1414) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1414) oGrid.kl oGrid.kr 400 2000 ⟨false,
  345429642387268618600955325103660754292518596208348076774482705113776621110⟩ ⟨false, 0⟩ ⟨false,
  533569926015111759446363988496036608077192363761124484331951279581827443396⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1414_2400 : bothLoop evalE (oGrid.idx 1414) (oGrid.dm 1414) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1414) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  533569926015111759446363988496036608077192363761124484331951279581827443396⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1414 : oGrid.row evalE 1414 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1414_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1414_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1414_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1414_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1414_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1414_2000).1
    (bothLoop_sound b_1414_2400).1))))))

theorem n_row_1414 : nGrid.row evalE 1414 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1414_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1414_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1414_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1414_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1414_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1414_2000).2 (bothLoop_sound b_1414_2400).2))))))

theorem b_1415_0 : bothSeg evalE (oGrid.idx 1415) (oGrid.dm 1415) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1415) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  21810738519335565180343031486638668812156558751176221681670890943247873056⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1415_400 : bothSeg evalE (oGrid.idx 1415) (oGrid.dm 1415) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1415) oGrid.kl oGrid.kr 400 400 ⟨false,
  21810738519335565180343031486638668812156558751176221681670890943247873056⟩ ⟨false, 0⟩ ⟨false,
  66296500038303931327959207865336270198700811080663773434519557446554427432⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1415_800 : bothSeg evalE (oGrid.idx 1415) (oGrid.dm 1415) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1415) oGrid.kl oGrid.kr 400 800 ⟨false,
  66296500038303931327959207865336270198700811080663773434519557446554427432⟩ ⟨false, 0⟩ ⟨false,
  127904472053551785431003059191374018864372452910636078107776573389685331390⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1415_1200 : bothSeg evalE (oGrid.idx 1415) (oGrid.dm 1415) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1415) oGrid.kl oGrid.kr 400 1200 ⟨false,
  127904472053551785431003059191374018864372452910636078107776573389685331390⟩ ⟨false, 0⟩ ⟨false,
  210266307146807338615703551969929213150772444543464148356484273701211149348⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1415_1600 : bothSeg evalE (oGrid.idx 1415) (oGrid.dm 1415) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1415) oGrid.kl oGrid.kr 400 1600 ⟨false,
  210266307146807338615703551969929213150772444543464148356484273701211149348⟩ ⟨false, 0⟩ ⟨false,
  346866973829359455459914112803301356556259205855327141562492769745379782118⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1415_2000 : bothSeg evalE (oGrid.idx 1415) (oGrid.dm 1415) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1415) oGrid.kl oGrid.kr 400 2000 ⟨false,
  346866973829359455459914112803301356556259205855327141562492769745379782118⟩ ⟨false, 0⟩ ⟨false,
  535241853813630728667671348517679769310354654885041207814123017119543189972⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1415_2400 : bothLoop evalE (oGrid.idx 1415) (oGrid.dm 1415) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1415) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  535241853813630728667671348517679769310354654885041207814123017119543189972⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1415 : oGrid.row evalE 1415 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1415_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1415_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1415_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1415_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1415_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1415_2000).1
    (bothLoop_sound b_1415_2400).1))))))

theorem n_row_1415 : nGrid.row evalE 1415 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1415_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1415_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1415_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1415_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1415_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1415_2000).2 (bothLoop_sound b_1415_2400).2))))))

end SandierSerfaty.CertData.Box
