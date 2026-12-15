/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Consts
public import LeanPool.SandierSerfaty.CertData.Box.Split

/-!
# Outer and negative-part certificate rows 1392–1403

The two row bounds share the same fixed-point evaluations.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem b_1392_0 : bothSeg evalE (oGrid.idx 1392) (oGrid.dm 1392) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1392) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  12366156049527780672243581530906898715918334868270127742704306551578427398⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1392_400 : bothSeg evalE (oGrid.idx 1392) (oGrid.dm 1392) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1392) oGrid.kl oGrid.kr 400 400 ⟨false,
  12366156049527780672243581530906898715918334868270127742704306551578427398⟩ ⟨false, 0⟩ ⟨false,
  46598047309647158357686483123428505970531930340857682391093508183671322172⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1392_800 : bothSeg evalE (oGrid.idx 1392) (oGrid.dm 1392) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1392) oGrid.kl oGrid.kr 400 800 ⟨false,
  46598047309647158357686483123428505970531930340857682391093508183671322172⟩ ⟨false, 0⟩ ⟨false,
  107918875247579851835189773964059810104568504673401999700341279816435524022⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1392_1200 : bothSeg evalE (oGrid.idx 1392) (oGrid.dm 1392) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1392) oGrid.kl oGrid.kr 400 1200 ⟨false,
  107918875247579851835189773964059810104568504673401999700341279816435524022⟩ ⟨false, 0⟩ ⟨false,
  183231474448400289211734689258287082975465436416648737570019863991280754936⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1392_1600 : bothSeg evalE (oGrid.idx 1392) (oGrid.dm 1392) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1392) oGrid.kl oGrid.kr 400 1600 ⟨false,
  183231474448400289211734689258287082975465436416648737570019863991280754936⟩ ⟨false, 0⟩ ⟨false,
  313700376355565365752437655897064580617901461485211627527104100469074216876⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1392_2000 : bothSeg evalE (oGrid.idx 1392) (oGrid.dm 1392) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1392) oGrid.kl oGrid.kr 400 2000 ⟨false,
  313700376355565365752437655897064580617901461485211627527104100469074216876⟩ ⟨false, 0⟩ ⟨false,
  496689020634465943589315081400662064159839206503107418037439877260617624816⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1392_2400 : bothLoop evalE (oGrid.idx 1392) (oGrid.dm 1392) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1392) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  496689020634465943589315081400662064159839206503107418037439877260617624816⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1392 : oGrid.row evalE 1392 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1392_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1392_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1392_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1392_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1392_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1392_2000).1
    (bothLoop_sound b_1392_2400).1))))))

theorem n_row_1392 : nGrid.row evalE 1392 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1392_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1392_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1392_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1392_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1392_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1392_2000).2 (bothLoop_sound b_1392_2400).2))))))

theorem b_1393_0 : bothSeg evalE (oGrid.idx 1393) (oGrid.dm 1393) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1393) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  12771254826517162338646793380999258864527894995035106762347924983309750368⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1393_400 : bothSeg evalE (oGrid.idx 1393) (oGrid.dm 1393) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1393) oGrid.kl oGrid.kr 400 400 ⟨false,
  12771254826517162338646793380999258864527894995035106762347924983309750368⟩ ⟨false, 0⟩ ⟨false,
  47428642852991560947531514329024499748434980299101085427032420829805933982⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1393_800 : bothSeg evalE (oGrid.idx 1393) (oGrid.dm 1393) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1393) oGrid.kl oGrid.kr 400 800 ⟨false,
  47428642852991560947531514329024499748434980299101085427032420829805933982⟩ ⟨false, 0⟩ ⟨false,
  108793942529002041071035457440685106853522776721897437238868801773160867032⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1393_1200 : bothSeg evalE (oGrid.idx 1393) (oGrid.dm 1393) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1393) oGrid.kl oGrid.kr 400 1200 ⟨false,
  108793942529002041071035457440685106853522776721897437238868801773160867032⟩ ⟨false, 0⟩ ⟨false,
  184411315791684829924924124945932632810081090050629865008871808826737319518⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1393_1600 : bothSeg evalE (oGrid.idx 1393) (oGrid.dm 1393) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1393) oGrid.kl oGrid.kr 400 1600 ⟨false,
  184411315791684829924924124945932632810081090050629865008871808826737319518⟩ ⟨false, 0⟩ ⟨false,
  315146601191867385575214700322600290652820842360777649285536458243607966866⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1393_2000 : bothSeg evalE (oGrid.idx 1393) (oGrid.dm 1393) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1393) oGrid.kl oGrid.kr 400 2000 ⟨false,
  315146601191867385575214700322600290652820842360777649285536458243607966866⟩ ⟨false, 0⟩ ⟨false,
  498369012185035642437801328231045555339767924763564913478755514403914747864⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1393_2400 : bothLoop evalE (oGrid.idx 1393) (oGrid.dm 1393) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1393) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  498369012185035642437801328231045555339767924763564913478755514403914747864⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1393 : oGrid.row evalE 1393 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1393_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1393_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1393_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1393_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1393_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1393_2000).1
    (bothLoop_sound b_1393_2400).1))))))

theorem n_row_1393 : nGrid.row evalE 1393 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1393_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1393_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1393_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1393_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1393_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1393_2000).2 (bothLoop_sound b_1393_2400).2))))))

theorem b_1394_0 : bothSeg evalE (oGrid.idx 1394) (oGrid.dm 1394) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1394) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  13176768129296916535914198344189425593507975826402696081094340999006442164⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1394_400 : bothSeg evalE (oGrid.idx 1394) (oGrid.dm 1394) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1394) oGrid.kl oGrid.kr 400 400 ⟨false,
  13176768129296916535914198344189425593507975826402696081094340999006442164⟩ ⟨false, 0⟩ ⟨false,
  48261552172422700815830863197894521865919174459277665808161220489263374938⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1394_800 : bothSeg evalE (oGrid.idx 1394) (oGrid.dm 1394) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1394) oGrid.kl oGrid.kr 400 800 ⟨false,
  48261552172422700815830863197894521865919174459277665808161220489263374938⟩ ⟨false, 0⟩ ⟨false,
  109668257481750934970364924250929839036624456895064944400523386212248101012⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1394_1200 : bothSeg evalE (oGrid.idx 1394) (oGrid.dm 1394) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1394) oGrid.kl oGrid.kr 400 1200 ⟨false,
  109668257481750934970364924250929839036624456895064944400523386212248101012⟩ ⟨false, 0⟩ ⟨false,
  185590742182631213056403732905863563495885427571150216293553128107051322546⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1394_1600 : bothSeg evalE (oGrid.idx 1394) (oGrid.dm 1394) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1394) oGrid.kl oGrid.kr 400 1600 ⟨false,
  185590742182631213056403732905863563495885427571150216293553128107051322546⟩ ⟨false, 0⟩ ⟨false,
  316592431107595263858788976337729485731753733597419005307852978775798489454⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1394_2000 : bothSeg evalE (oGrid.idx 1394) (oGrid.dm 1394) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1394) oGrid.kl oGrid.kr 400 2000 ⟨false,
  316592431107595263858788976337729485731753733597419005307852978775798489454⟩ ⟨false, 0⟩ ⟨false,
  500048647245202179664920918761943764815828011475771034287861243646285489434⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1394_2400 : bothLoop evalE (oGrid.idx 1394) (oGrid.dm 1394) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1394) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  500048647245202179664920918761943764815828011475771034287861243646285489434⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1394 : oGrid.row evalE 1394 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1394_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1394_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1394_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1394_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1394_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1394_2000).1
    (bothLoop_sound b_1394_2400).1))))))

theorem n_row_1394 : nGrid.row evalE 1394 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1394_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1394_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1394_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1394_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1394_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1394_2000).2 (bothLoop_sound b_1394_2400).2))))))

theorem b_1395_0 : bothSeg evalE (oGrid.idx 1395) (oGrid.dm 1395) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1395) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  13582714635660365475489802975771307527900200186139486454785884602669145022⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1395_400 : bothSeg evalE (oGrid.idx 1395) (oGrid.dm 1395) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1395) oGrid.kl oGrid.kr 400 400 ⟨false,
  13582714635660365475489802975771307527900200186139486454785884602669145022⟩ ⟨false, 0⟩ ⟨false,
  49096802471929741442780836595132673032730478243316444565278648339100077554⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1395_800 : bothSeg evalE (oGrid.idx 1395) (oGrid.dm 1395) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1395) oGrid.kl oGrid.kr 400 800 ⟨false,
  49096802471929741442780836595132673032730478243316444565278648339100077554⟩ ⟨false, 0⟩ ⟨false,
  110541863003919097188189797909801292059027190479027007365886149525585842228⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1395_1200 : bothSeg evalE (oGrid.idx 1395) (oGrid.dm 1395) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1395) oGrid.kl oGrid.kr 400 1200 ⟨false,
  110541863003919097188189797909801292059027190479027007365886149525585842228⟩ ⟨false, 0⟩ ⟨false,
  186769755950373222371284211528592429594624458618330901916262015580800832020⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1395_1600 : bothSeg evalE (oGrid.idx 1395) (oGrid.dm 1395) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1395) oGrid.kl oGrid.kr 400 1600 ⟨false,
  186769755950373222371284211528592429594624458618330901916262015580800832020⟩ ⟨false, 0⟩ ⟨false,
  318037868361458016059914382981023526994620774048537771553206911950348610184⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1395_2000 : bothSeg evalE (oGrid.idx 1395) (oGrid.dm 1395) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1395) oGrid.kl oGrid.kr 400 2000 ⟨false,
  318037868361458016059914382981023526994620774048537771553206911950348610184⟩ ⟨false, 0⟩ ⟨false,
  501727928004600587597681151161264346644965637576094220214162750519312917084⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1395_2400 : bothLoop evalE (oGrid.idx 1395) (oGrid.dm 1395) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1395) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  501727928004600587597681151161264346644965637576094220214162750519312917084⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1395 : oGrid.row evalE 1395 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1395_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1395_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1395_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1395_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1395_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1395_2000).1
    (bothLoop_sound b_1395_2400).1))))))

theorem n_row_1395 : nGrid.row evalE 1395 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1395_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1395_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1395_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1395_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1395_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1395_2000).2 (bothLoop_sound b_1395_2400).2))))))

theorem b_1396_0 : bothSeg evalE (oGrid.idx 1396) (oGrid.dm 1396) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1396) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  13989117305688633789828531669135441971421281223070290360983469039921324462⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1396_400 : bothSeg evalE (oGrid.idx 1396) (oGrid.dm 1396) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1396) oGrid.kl oGrid.kr 400 400 ⟨false,
  13989117305688633789828531669135441971421281223070290360983469039921324462⟩ ⟨false, 0⟩ ⟨false,
  49934425989418513434104446058264758918339980576597881578332244469319047880⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1396_800 : bothSeg evalE (oGrid.idx 1396) (oGrid.dm 1396) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1396) oGrid.kl oGrid.kr 400 800 ⟨false,
  49934425989418513434104446058264758918339980576597881578332244469319047880⟩ ⟨false, 0⟩ ⟨false,
  111414831204800546757588019003133531922957516721810497545308780369246562562⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1396_1200 : bothSeg evalE (oGrid.idx 1396) (oGrid.dm 1396) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1396) oGrid.kl oGrid.kr 400 1200 ⟨false,
  111414831204800546757588019003133531922957516721810497545308780369246562562⟩ ⟨false, 0⟩ ⟨false,
  187948393567191613443673637078041378691134958945154975168861911931217953594⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1396_1600 : bothSeg evalE (oGrid.idx 1396) (oGrid.dm 1396) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1396) oGrid.kl oGrid.kr 400 1600 ⟨false,
  187948393567191613443673637078041378691134958945154975168861911931217953594⟩ ⟨false, 0⟩ ⟨false,
  319482949355439076591489279234154011433085749898150645556816613453550273036⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1396_2000 : bothSeg evalE (oGrid.idx 1396) (oGrid.dm 1396) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1396) oGrid.kl oGrid.kr 400 2000 ⟨false,
  319482949355439076591489279234154011433085749898150645556816613453550273036⟩ ⟨false, 0⟩ ⟨false,
  503406890796228025346912364287063276544428510002583108442132673857032554586⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1396_2400 : bothLoop evalE (oGrid.idx 1396) (oGrid.dm 1396) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1396) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  503406890796228025346912364287063276544428510002583108442132673857032554586⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1396 : oGrid.row evalE 1396 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1396_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1396_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1396_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1396_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1396_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1396_2000).1
    (bothLoop_sound b_1396_2400).1))))))

theorem n_row_1396 : nGrid.row evalE 1396 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1396_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1396_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1396_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1396_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1396_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1396_2000).2 (bothLoop_sound b_1396_2400).2))))))

theorem b_1397_0 : bothSeg evalE (oGrid.idx 1397) (oGrid.dm 1397) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1397) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  14395992946211574951213656626059735793084684823041001220237053016976366638⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1397_400 : bothSeg evalE (oGrid.idx 1397) (oGrid.dm 1397) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1397) oGrid.kl oGrid.kr 400 400 ⟨false,
  14395992946211574951213656626059735793084684823041001220237053016976366638⟩ ⟨false, 0⟩ ⟨false,
  50774442280280629995230859841796082339872472978788292773042196720834664640⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1397_800 : bothSeg evalE (oGrid.idx 1397) (oGrid.dm 1397) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1397) oGrid.kl oGrid.kr 400 800 ⟨false,
  50774442280280629995230859841796082339872472978788292773042196720834664640⟩ ⟨false, 0⟩ ⟨false,
  112287160050363563127635276010304210863325647181910004877210533956959242512⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1397_1200 : bothSeg evalE (oGrid.idx 1397) (oGrid.dm 1397) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1397) oGrid.kl oGrid.kr 400 1200 ⟨false,
  112287160050363563127635276010304210863325647181910004877210533956959242512⟩ ⟨false, 0⟩ ⟨false,
  189126619425775884189418581022842519995938307779312126317677432540406624978⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1397_1600 : bothSeg evalE (oGrid.idx 1397) (oGrid.dm 1397) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1397) oGrid.kl oGrid.kr 400 1600 ⟨false,
  189126619425775884189418581022842519995938307779312126317677432540406624978⟩ ⟨false, 0⟩ ⟨false,
  320927638412057872778825457867342151965203444701717072677868894862936780944⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1397_2000 : bothSeg evalE (oGrid.idx 1397) (oGrid.dm 1397) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1397) oGrid.kl oGrid.kr 400 2000 ⟨false,
  320927638412057872778825457867342151965203444701717072677868894862936780944⟩ ⟨false, 0⟩ ⟨false,
  505085499873705273390953606520860958912731842307347178549670177671120190694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1397_2400 : bothLoop evalE (oGrid.idx 1397) (oGrid.dm 1397) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1397) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  505085499873705273390953606520860958912731842307347178549670177671120190694⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1397 : oGrid.row evalE 1397 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1397_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1397_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1397_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1397_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1397_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1397_2000).1
    (bothLoop_sound b_1397_2400).1))))))

theorem n_row_1397 : nGrid.row evalE 1397 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1397_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1397_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1397_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1397_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1397_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1397_2000).2 (bothLoop_sound b_1397_2400).2))))))

theorem b_1398_0 : bothSeg evalE (oGrid.idx 1398) (oGrid.dm 1398) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1398) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  14803357473236073441613555398578188065347583666470775220080753641125644072⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1398_400 : bothSeg evalE (oGrid.idx 1398) (oGrid.dm 1398) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1398) oGrid.kl oGrid.kr 400 400 ⟨false,
  14803357473236073441613555398578188065347583666470775220080753641125644072⟩ ⟨false, 0⟩ ⟨false,
  51616870849675976096261432948017510285922284105564093716942621964204643146⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1398_800 : bothSeg evalE (oGrid.idx 1398) (oGrid.dm 1398) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1398) oGrid.kl oGrid.kr 400 800 ⟨false,
  51616870849675976096261432948017510285922284105564093716942621964204643146⟩ ⟨false, 0⟩ ⟨false,
  113158931948621344750058730652153341957245171451708267247031931639059119050⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1398_1200 : bothSeg evalE (oGrid.idx 1398) (oGrid.dm 1398) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1398) oGrid.kl oGrid.kr 400 1200 ⟨false,
  113158931948621344750058730652153341957245171451708267247031931639059119050⟩ ⟨false, 0⟩ ⟨false,
  190304484274561555743587484365130486189948520639547657842204709182872227340⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1398_1600 : bothSeg evalE (oGrid.idx 1398) (oGrid.dm 1398) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1398) oGrid.kl oGrid.kr 400 1600 ⟨false,
  190304484274561555743587484365130486189948520639547657842204709182872227340⟩ ⟨false, 0⟩ ⟨false,
  322371986209706909395986629999458692675889716667556932621656213569575491390⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1398_2000 : bothSeg evalE (oGrid.idx 1398) (oGrid.dm 1398) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1398) oGrid.kl oGrid.kr 400 2000 ⟨false,
  322371986209706909395986629999458692675889716667556932621656213569575491390⟩ ⟨false, 0⟩ ⟨false,
  506763805846613738721437751509908629656544962063609681933624098448925337680⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1398_2400 : bothLoop evalE (oGrid.idx 1398) (oGrid.dm 1398) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1398) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  506763805846613738721437751509908629656544962063609681933624098448925337680⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1398 : oGrid.row evalE 1398 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1398_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1398_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1398_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1398_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1398_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1398_2000).1
    (bothLoop_sound b_1398_2400).1))))))

theorem n_row_1398 : nGrid.row evalE 1398 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1398_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1398_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1398_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1398_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1398_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1398_2000).2 (bothLoop_sound b_1398_2400).2))))))

theorem b_1399_0 : bothSeg evalE (oGrid.idx 1399) (oGrid.dm 1399) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1399) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  15211223899484283006085209462948628630684707156200220452764121930548598842⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1399_400 : bothSeg evalE (oGrid.idx 1399) (oGrid.dm 1399) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1399) oGrid.kl oGrid.kr 400 400 ⟨false,
  15211223899484283006085209462948628630684707156200220452764121930548598842⟩ ⟨false, 0⟩ ⟨false,
  52461721073856761124437149772407105959739819247119680491236148431737952644⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1399_800 : bothSeg evalE (oGrid.idx 1399) (oGrid.dm 1399) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1399) oGrid.kl oGrid.kr 400 800 ⟨false,
  52461721073856761124437149772407105959739819247119680491236148431737952644⟩ ⟨false, 0⟩ ⟨false,
  114030139781175920851902476837665586790521191305054187267051300872008272342⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1399_1200 : bothSeg evalE (oGrid.idx 1399) (oGrid.dm 1399) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1399) oGrid.kl oGrid.kr 400 1200 ⟨false,
  114030139781175920851902476837665586790521191305054187267051300872008272342⟩ ⟨false, 0⟩ ⟨false,
  191481953606029193793735163631545523776652896052175487622362805965868937384⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1399_1600 : bothSeg evalE (oGrid.idx 1399) (oGrid.dm 1399) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1399) oGrid.kl oGrid.kr 400 1600 ⟨false,
  191481953606029193793735163631545523776652896052175487622362805965868937384⟩ ⟨false, 0⟩ ⟨false,
  323815958170950593893214515831775163610637339500837492149293011346627070266⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1399_2000 : bothSeg evalE (oGrid.idx 1399) (oGrid.dm 1399) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1399) oGrid.kl oGrid.kr 400 2000 ⟨false,
  323815958170950593893214515831775163610637339500837492149293011346627070266⟩ ⟨false, 0⟩ ⟨false,
  508441774068794200662561132982188114694495636290167342554406140231846236574⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1399_2400 : bothLoop evalE (oGrid.idx 1399) (oGrid.dm 1399) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1399) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  508441774068794200662561132982188114694495636290167342554406140231846236574⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1399 : oGrid.row evalE 1399 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1399_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1399_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1399_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1399_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1399_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1399_2000).1
    (bothLoop_sound b_1399_2400).1))))))

theorem n_row_1399 : nGrid.row evalE 1399 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1399_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1399_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1399_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1399_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1399_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1399_2000).2 (bothLoop_sound b_1399_2400).2))))))

theorem b_1400_0 : bothSeg evalE (oGrid.idx 1400) (oGrid.dm 1400) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1400) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  15619603954957616947820900489155320622354493766082157502666676307489296740⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1400_400 : bothSeg evalE (oGrid.idx 1400) (oGrid.dm 1400) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1400) oGrid.kl oGrid.kr 400 400 ⟨false,
  15619603954957616947820900489155320622354493766082157502666676307489296740⟩ ⟨false, 0⟩ ⟨false,
  53308995475220990878579401858675222800986622444295441739067873304734778384⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1400_800 : bothSeg evalE (oGrid.idx 1400) (oGrid.dm 1400) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1400) oGrid.kl oGrid.kr 400 800 ⟨false,
  53308995475220990878579401858675222800986622444295441739067873304734778384⟩ ⟨false, 0⟩ ⟨false,
  114900832571651263307712816878265726238506478356574199057334163163532785826⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1400_1200 : bothSeg evalE (oGrid.idx 1400) (oGrid.dm 1400) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1400) oGrid.kl oGrid.kr 400 1200 ⟨false,
  114900832571651263307712816878265726238506478356574199057334163163532785826⟩ ⟨false, 0⟩ ⟨false,
  192659050820064303186489726012833013180088084927338782156205806468904953260⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1400_1600 : bothSeg evalE (oGrid.idx 1400) (oGrid.dm 1400) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1400) oGrid.kl oGrid.kr 400 1600 ⟨false,
  192659050820064303186489726012833013180088084927338782156205806468904953260⟩ ⟨false, 0⟩ ⟨false,
  325259577625884935132961736415825075270735510327891645845890047276980615252⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1400_2000 : bothSeg evalE (oGrid.idx 1400) (oGrid.dm 1400) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1400) oGrid.kl oGrid.kr 400 2000 ⟨false,
  325259577625884935132961736415825075270735510327891645845890047276980615252⟩ ⟨false, 0⟩ ⟨false,
  510119427801706430181722574428735596772675463526448128084539834278948925170⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1400_2400 : bothLoop evalE (oGrid.idx 1400) (oGrid.dm 1400) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1400) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  510119427801706430181722574428735596772675463526448128084539834278948925170⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1400 : oGrid.row evalE 1400 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1400_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1400_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1400_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1400_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1400_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1400_2000).1
    (bothLoop_sound b_1400_2400).1))))))

theorem n_row_1400 : nGrid.row evalE 1400 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1400_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1400_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1400_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1400_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1400_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1400_2000).2 (bothLoop_sound b_1400_2400).2))))))

theorem b_1401_0 : bothSeg evalE (oGrid.idx 1401) (oGrid.dm 1401) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1401) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  16028509360186439557791812435307558562942037762028188393447875873189129666⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1401_400 : bothSeg evalE (oGrid.idx 1401) (oGrid.dm 1401) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1401) oGrid.kl oGrid.kr 400 400 ⟨false,
  16028509360186439557791812435307558562942037762028188393447875873189129666⟩ ⟨false, 0⟩ ⟨false,
  54158700928769232207001362420118778733980479513159620657856741442092279346⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1401_800 : bothSeg evalE (oGrid.idx 1401) (oGrid.dm 1401) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1401) oGrid.kl oGrid.kr 400 800 ⟨false,
  54158700928769232207001362420118778733980479513159620657856741442092279346⟩ ⟨false, 0⟩ ⟨false,
  115771032845738302016586089917970696860424499885149276009650679799314361768⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1401_1200 : bothSeg evalE (oGrid.idx 1401) (oGrid.dm 1401) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1401) oGrid.kl oGrid.kr 400 1200 ⟨false,
  115771032845738302016586089917970696860424499885149276009650679799314361768⟩ ⟨false, 0⟩ ⟨false,
  193835777784625732014121123642541828290396810839881217672557220880839465250⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1401_1600 : bothSeg evalE (oGrid.idx 1401) (oGrid.dm 1401) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1401) oGrid.kl oGrid.kr 400 1600 ⟨false,
  193835777784625732014121123642541828290396810839881217672557220880839465250⟩ ⟨false, 0⟩ ⟨false,
  326702846372805751841167356935573026963759494280990207357662780473153846932⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1401_2000 : bothSeg evalE (oGrid.idx 1401) (oGrid.dm 1401) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1401) oGrid.kl oGrid.kr 400 2000 ⟨false,
  326702846372805751841167356935573026963759494280990207357662780473153846932⟩ ⟨false, 0⟩ ⟨false,
  511796768775097318898532052382784642169598448407157832936024963268566305766⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1401_2400 : bothLoop evalE (oGrid.idx 1401) (oGrid.dm 1401) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1401) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  511796768775097318898532052382784642169598448407157832936024963268566305766⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1401 : oGrid.row evalE 1401 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1401_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1401_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1401_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1401_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1401_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1401_2000).1
    (bothLoop_sound b_1401_2400).1))))))

theorem n_row_1401 : nGrid.row evalE 1401 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1401_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1401_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1401_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1401_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1401_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1401_2000).2 (bothLoop_sound b_1401_2400).2))))))

theorem b_1402_0 : bothSeg evalE (oGrid.idx 1402) (oGrid.dm 1402) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1402) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  16437949335732980911891666469443563550229357285054881637581283558947969752⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1402_400 : bothSeg evalE (oGrid.idx 1402) (oGrid.dm 1402) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1402) oGrid.kl oGrid.kr 400 400 ⟨false,
  16437949335732980911891666469443563550229357285054881637581283558947969752⟩ ⟨false, 0⟩ ⟨false,
  55010832498608568875534655877181069173598755307342165310450713529121316980⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1402_800 : bothSeg evalE (oGrid.idx 1402) (oGrid.dm 1402) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1402) oGrid.kl oGrid.kr 400 800 ⟨false,
  55010832498608568875534655877181069173598755307342165310450713529121316980⟩ ⟨false, 0⟩ ⟨false,
  116640746340497561445846082096525174414090467010891040162905231902312765276⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1402_1200 : bothSeg evalE (oGrid.idx 1402) (oGrid.dm 1402) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1402) oGrid.kl oGrid.kr 400 1200 ⟨false,
  116640746340497561445846082096525174414090467010891040162905231902312765276⟩ ⟨false, 0⟩ ⟨false,
  195012118351648046869190907297344901817610067091372016334938294797730373752⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1402_1600 : bothSeg evalE (oGrid.idx 1402) (oGrid.dm 1402) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1402) oGrid.kl oGrid.kr 400 1600 ⟨false,
  195012118351648046869190907297344901817610067091372016334938294797730373752⟩ ⟨false, 0⟩ ⟨false,
  328145748194110852461849971904395603474325195077159118563079708773208721402⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1402_2000 : bothSeg evalE (oGrid.idx 1402) (oGrid.dm 1402) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1402) oGrid.kl oGrid.kr 400 2000 ⟨false,
  328145748194110852461849971904395603474325195077159118563079708773208721402⟩ ⟨false, 0⟩ ⟨false,
  513473780702902979480626982342628030169279323394386808451111252600440408054⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1402_2400 : bothLoop evalE (oGrid.idx 1402) (oGrid.dm 1402) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1402) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  513473780702902979480626982342628030169279323394386808451111252600440408054⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1402 : oGrid.row evalE 1402 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1402_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1402_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1402_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1402_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1402_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1402_2000).1
    (bothLoop_sound b_1402_2400).1))))))

theorem n_row_1402 : nGrid.row evalE 1402 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1402_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1402_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1402_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1402_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1402_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1402_2000).2 (bothLoop_sound b_1402_2400).2))))))

theorem b_1403_0 : bothSeg evalE (oGrid.idx 1403) (oGrid.dm 1403) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1403) oGrid.kl oGrid.kr 400 0 ⟨false, 0⟩ ⟨false, 0⟩ ⟨false,
  16847929808408763071337362309569387574295467951928137463627956719758033654⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1403_400 : bothSeg evalE (oGrid.idx 1403) (oGrid.dm 1403) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1403) oGrid.kl oGrid.kr 400 400 ⟨false,
  16847929808408763071337362309569387574295467951928137463627956719758033654⟩ ⟨false, 0⟩ ⟨false,
  55865377593969909137079525298325340137571708060649425229157952570614457986⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1403_800 : bothSeg evalE (oGrid.idx 1403) (oGrid.dm 1403) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1403) oGrid.kl oGrid.kr 400 800 ⟨false,
  55865377593969909137079525298325340137571708060649425229157952570614457986⟩ ⟨false, 0⟩ ⟨false,
  117510006492406327844214429598685786405245727195698711460181604175162561794⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1403_1200 : bothSeg evalE (oGrid.idx 1403) (oGrid.dm 1403) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1403) oGrid.kl oGrid.kr 400 1200 ⟨false,
  117510006492406327844214429598685786405245727195698711460181604175162561794⟩ ⟨false, 0⟩ ⟨false,
  196188089654188216933965384628376839835661086250447416596794832272465173630⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1403_1600 : bothSeg evalE (oGrid.idx 1403) (oGrid.dm 1403) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1403) oGrid.kl oGrid.kr 400 1600 ⟨false,
  196188089654188216933965384628376839835661086250447416596794832272465173630⟩ ⟨false, 0⟩ ⟨false,
  329588300153446524081674583622088770361929871501716062799375280948560839772⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1403_2000 : bothSeg evalE (oGrid.idx 1403) (oGrid.dm 1403) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1403) oGrid.kl oGrid.kr 400 2000 ⟨false,
  329588300153446524081674583622088770361929871501716062799375280948560839772⟩ ⟨false, 0⟩ ⟨false,
  515150480580395155093314190804947062301322973833411905872947327524567416580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem b_1403_2400 : bothLoop evalE (oGrid.idx 1403) (oGrid.dm 1403) oGrid.sm oGrid.thr (inRowB
  oGrid.jl oGrid.jr 1403) oGrid.kl oGrid.kr nGrid.thr 379 2400 ⟨false,
  515150480580395155093314190804947062301322973833411905872947327524567416580⟩ ⟨false, 0⟩ = true :=
  by
  decide +kernel

theorem o_row_1403 : oGrid.row evalE 1403 = true :=
  (outerLoop_of_seg (m := 2379) (bothSeg_sound b_1403_0).1 (outerLoop_of_seg (m := 1979)
    (bothSeg_sound b_1403_400).1 (outerLoop_of_seg (m := 1579) (bothSeg_sound b_1403_800).1
    (outerLoop_of_seg (m := 1179) (bothSeg_sound b_1403_1200).1 (outerLoop_of_seg (m := 779)
    (bothSeg_sound b_1403_1600).1 (outerLoop_of_seg (m := 379) (bothSeg_sound b_1403_2000).1
    (bothLoop_sound b_1403_2400).1))))))

theorem n_row_1403 : nGrid.row evalE 1403 = true :=
  (negLoop_of_seg (m := 2379) (bothSeg_sound b_1403_0).2 (negLoop_of_seg (m := 1979) (bothSeg_sound
    b_1403_400).2 (negLoop_of_seg (m := 1579) (bothSeg_sound b_1403_800).2 (negLoop_of_seg (m :=
    1179) (bothSeg_sound b_1403_1200).2 (negLoop_of_seg (m := 779) (bothSeg_sound b_1403_1600).2
    (negLoop_of_seg (m := 379) (bothSeg_sound b_1403_2000).2 (bothLoop_sound b_1403_2400).2))))))

end SandierSerfaty.CertData.Box
